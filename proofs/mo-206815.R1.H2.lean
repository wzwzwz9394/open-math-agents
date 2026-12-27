import OMAReductions.R_mo_206815_R1
import Mathlib

namespace H2Proof

open OMA.S_mo_206815 Turing

private inductive Stack
  | inp
  | sa
  | sb
  | out
  deriving DecidableEq

private def stackEquiv : Stack ≃ Fin 4 where
  toFun
    | .inp => 0
    | .sa => 1
    | .sb => 2
    | .out => 3
  invFun
    | ⟨0, _⟩ => .inp
    | ⟨1, _⟩ => .sa
    | ⟨2, _⟩ => .sb
    | ⟨3, _⟩ => .out
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype Stack := Fintype.ofEquiv (Fin 4) stackEquiv.symm

private abbrev Γ : Stack → Type
  | .inp => Fin 5
  | .sa => Bool
  | .sb => Bool
  | .out => Bool

private theorem finite_Γ (k : Stack) : Finite (Γ k) := by
  cases k <;> dsimp [Γ] <;> infer_instance

private inductive Label
  | readA
  | readSign
  | readB
  | cmp (o : Ordering)
  | clean
  deriving DecidableEq

private def labelEquiv : Label ≃ Fin 7 where
  toFun
    | .readA => 0
    | .readSign => 1
    | .readB => 2
    | .cmp .lt => 3
    | .cmp .eq => 4
    | .cmp .gt => 5
    | .clean => 6
  invFun
    | ⟨0, _⟩ => .readA
    | ⟨1, _⟩ => .readSign
    | ⟨2, _⟩ => .readB
    | ⟨3, _⟩ => .cmp .lt
    | ⟨4, _⟩ => .cmp .eq
    | ⟨5, _⟩ => .cmp .gt
    | ⟨6, _⟩ => .clean
  left_inv l := by
    cases l with
    | cmp o => cases o <;> rfl
    | _ => rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype Label := Fintype.ofEquiv (Fin 7) labelEquiv.symm

private abbrev Stmt := TM2.Stmt Γ Label (Option (Fin 5))

private abbrev jmp (l : Label) : Stmt :=
  .load (fun _ => none) (.goto (fun _ => l))

private abbrev stop : Stmt :=
  .load (fun _ => none) .halt

private def combineOrd (o : Ordering) (a b : Bool) : Ordering :=
  match o with
  | .eq => compare a b
  | _ => o

private def cmpBranchA (o : Ordering) (a : Bool) : Stmt :=
  .pop .sb (fun _ b => match b with | none => none | some false => some 0 | some true => some 1)
    (.branch (fun v => v.isNone)
      (.push .out (fun _ => false) (jmp .clean))
      (.branch (fun v => v == some 0)
        (jmp (.cmp (combineOrd o a false)))
        (jmp (.cmp (combineOrd o a true)))))

private def prog : Label → Stmt
  | .readA =>
      .pop .inp (fun _ x => x)
        (.branch (fun v => v == some 0)
          (.push .sa (fun _ => false) (jmp .readA))
          (.branch (fun v => v == some 1)
            (.push .sa (fun _ => true) (jmp .readA))
            (jmp .readSign)))
  | .readSign =>
      .pop .inp (fun _ x => x)
        (.branch (fun v => v == some 4)
          (.push .out (fun _ => false) (jmp .clean))
          (jmp .readB))
  | .readB =>
      .pop .inp (fun _ x => x)
        (.branch (fun v => v == some 0)
          (.push .sb (fun _ => false) (jmp .readB))
          (.branch (fun v => v == some 1)
            (.push .sb (fun _ => true) (jmp .readB))
            (jmp (.cmp .eq))))
  | .cmp o =>
      .pop .sa (fun _ a => match a with | none => none | some false => some 0 | some true => some 1)
        (.branch (fun v => v.isNone)
          (.pop .sb (fun _ b => match b with | none => none | some _ => some 0)
            (.branch (fun v => v.isNone)
              (.push .out (fun _ => o == .lt) stop)
              (.push .out (fun _ => true) (jmp .clean))))
          (.branch (fun v => v == some 0)
            (cmpBranchA o false)
            (cmpBranchA o true)))
  | .clean =>
      .pop .inp (fun _ x => x)
        (.branch (fun v => v.isSome)
          (jmp .clean)
          (.pop .sa (fun _ a => match a with | none => none | some _ => some 0)
            (.branch (fun v => v.isSome)
              (jmp .clean)
              (.pop .sb (fun _ b => match b with | none => none | some _ => some 0)
                (.branch (fun v => v.isSome)
                  (jmp .clean)
                  stop)))))

private abbrev tm : FinTM2 where
  K := Stack
  k₀ := .inp
  k₁ := .out
  Γ := Γ
  Γk₀Fin := inferInstanceAs (Fintype (Fin 5))
  Λ := Label
  main := .readA
  σ := Option (Fin 5)
  initialState := none
  m := prog

private def mkStk (li : List (Fin 5)) (la lb lo : List Bool) : ∀ k : Stack, List (Γ k)
  | .inp => li
  | .sa => la
  | .sb => lb
  | .out => lo

private def mkCfg (l : Option Label) (li : List (Fin 5)) (la lb lo : List Bool) : tm.Cfg :=
  ⟨l, none, mkStk li la lb lo⟩

private theorem initList_eq (l : List (Fin 5)) :
    initList tm l = mkCfg (some .readA) l [] [] [] := by
  dsimp [initList, mkCfg, tm]
  congr 1
  funext k; cases k <;> rfl

private theorem haltList_eq (o : List Bool) :
    haltList tm o = mkCfg none [] [] [] o := by
  dsimp [haltList, mkCfg, tm]
  congr 1
  funext k; cases k <;> rfl

private theorem eval_one {c₁ c₂ : tm.Cfg}
    (hstep : tm.step c₁ = some c₂) :
    (flip bind tm.step)^[1] (some c₁) = some c₂ :=
  hstep

private theorem eval_succ {c₁ c₂ : tm.Cfg} {res : Option tm.Cfg} {k : ℕ}
    (hstep : tm.step c₁ = some c₂)
    (hrest : (flip bind tm.step)^[k] (some c₂) = res) :
    (flip bind tm.step)^[k + 1] (some c₁) = res := by
  rw [Function.iterate_succ_apply]
  change (flip bind tm.step)^[k] (tm.step c₁) = res
  rw [hstep, hrest]

private theorem eval_trans {c₁ c₂ : tm.Cfg} {res : Option tm.Cfg} {k₁ k₂ : ℕ}
    (h₁ : (flip bind tm.step)^[k₁] (some c₁) = some c₂)
    (h₂ : (flip bind tm.step)^[k₂] (some c₂) = res) :
    (flip bind tm.step)^[k₁ + k₂] (some c₁) = res := by
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

private def encodeBits (bs : List Bool) : List (Fin 5) :=
  bs.map (fun b => if b then 1 else 0)

private def cmpLists (o : Ordering) : List Bool → List Bool → Bool
  | [], [] => o == .lt
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => cmpLists (combineOrd o a b) as bs

private theorem step_readA_bit (b : Bool) (li : List (Fin 5)) (la lb lo : List Bool) :
    tm.step (mkCfg (some .readA) ((if b then (1 : Fin 5) else 0) :: li) la lb lo) =
      some (mkCfg (some .readA) li (b :: la) lb lo) := by
  cases b <;> (simp [FinTM2.step, mkCfg, prog, TM2.step, TM2.stepAux, mkStk, Function.update]
               congr 2; funext k; cases k <;> rfl)

private theorem step_readA_sep (li : List (Fin 5)) (la lb lo : List Bool) :
    tm.step (mkCfg (some .readA) ((2 : Fin 5) :: li) la lb lo) =
      some (mkCfg (some .readSign) li la lb lo) := by
  simp [FinTM2.step, mkCfg, prog, TM2.step, TM2.stepAux, mkStk, Function.update]
  congr 2; funext k; cases k <;> rfl

private theorem step_readSign_neg (li : List (Fin 5)) (la lb lo : List Bool) :
    tm.step (mkCfg (some .readSign) ((4 : Fin 5) :: li) la lb lo) =
      some (mkCfg (some .clean) li la lb (false :: lo)) := by
  simp [FinTM2.step, mkCfg, prog, TM2.step, TM2.stepAux, mkStk, Function.update]
  congr 2; funext k; cases k <;> rfl

private theorem step_readSign_nonneg (li : List (Fin 5)) (la lb lo : List Bool) :
    tm.step (mkCfg (some .readSign) ((0 : Fin 5) :: li) la lb lo) =
      some (mkCfg (some .readB) li la lb lo) := by
  simp [FinTM2.step, mkCfg, prog, TM2.step, TM2.stepAux, mkStk, Function.update]
  congr 2; funext k; cases k <;> rfl

private theorem step_readB_bit (b : Bool) (li : List (Fin 5)) (la lb lo : List Bool) :
    tm.step (mkCfg (some .readB) ((if b then (1 : Fin 5) else 0) :: li) la lb lo) =
      some (mkCfg (some .readB) li la (b :: lb) lo) := by
  cases b <;> (simp [FinTM2.step, mkCfg, prog, TM2.step, TM2.stepAux, mkStk, Function.update]
               congr 2; funext k; cases k <;> rfl)

private theorem step_readB_sep (li : List (Fin 5)) (la lb lo : List Bool) :
    tm.step (mkCfg (some .readB) ((2 : Fin 5) :: li) la lb lo) =
      some (mkCfg (some (.cmp .eq)) li la lb lo) := by
  simp [FinTM2.step, mkCfg, prog, TM2.step, TM2.stepAux, mkStk, Function.update]
  congr 2; funext k; cases k <;> rfl

private theorem step_clean_inp (x : Fin 5) (li : List (Fin 5)) (la lb lo : List Bool) :
    tm.step (mkCfg (some .clean) (x :: li) la lb lo) =
      some (mkCfg (some .clean) li la lb lo) := by
  simp [FinTM2.step, mkCfg, prog, TM2.step, TM2.stepAux, mkStk, Function.update]
  congr 2; funext k; cases k <;> rfl

private theorem step_clean_sa (a : Bool) (la lb lo : List Bool) :
    tm.step (mkCfg (some .clean) [] (a :: la) lb lo) =
      some (mkCfg (some .clean) [] la lb lo) := by
  simp [FinTM2.step, mkCfg, prog, TM2.step, TM2.stepAux, mkStk, Function.update]
  congr 2; funext k; cases k <;> rfl

private theorem step_clean_sb (b : Bool) (lb lo : List Bool) :
    tm.step (mkCfg (some .clean) [] [] (b :: lb) lo) =
      some (mkCfg (some .clean) [] [] lb lo) := by
  simp [FinTM2.step, mkCfg, prog, TM2.step, TM2.stepAux, mkStk, Function.update]
  congr 2; funext k; cases k <;> rfl

private theorem step_clean_halt (lo : List Bool) :
    tm.step (mkCfg (some .clean) [] [] [] lo) =
      some (mkCfg none [] [] [] lo) := by
  simp [FinTM2.step, mkCfg, prog, TM2.step, TM2.stepAux, mkStk, Function.update]
  congr 2; funext k; cases k <;> rfl

private theorem step_cmp_nil_nil (o : Ordering) (lo : List Bool) :
    tm.step (mkCfg (some (.cmp o)) [] [] [] lo) =
      some (mkCfg none [] [] [] ((o == .lt) :: lo)) := by
  simp [FinTM2.step, mkCfg, prog, TM2.step, TM2.stepAux, mkStk, Function.update]
  congr 2; funext k; cases k <;> rfl

private theorem step_cmp_nil_cons (o : Ordering) (b : Bool) (lb lo : List Bool) :
    tm.step (mkCfg (some (.cmp o)) [] [] (b :: lb) lo) =
      some (mkCfg (some .clean) [] [] lb (true :: lo)) := by
  simp [FinTM2.step, mkCfg, prog, TM2.step, TM2.stepAux, mkStk, Function.update]
  congr 2; funext k; cases k <;> rfl

private theorem step_cmp_cons_nil (o : Ordering) (a : Bool) (la lo : List Bool) :
    tm.step (mkCfg (some (.cmp o)) [] (a :: la) [] lo) =
      some (mkCfg (some .clean) [] la [] (false :: lo)) := by
  cases a <;> (simp [FinTM2.step, mkCfg, prog, cmpBranchA, TM2.step, TM2.stepAux, mkStk, Function.update]
               congr 2; funext k; cases k <;> rfl)

private theorem step_cmp_cons_cons (o : Ordering) (a b : Bool) (la lb lo : List Bool) :
    tm.step (mkCfg (some (.cmp o)) [] (a :: la) (b :: lb) lo) =
      some (mkCfg (some (.cmp (combineOrd o a b))) [] la lb lo) := by
  cases a <;> cases b <;> (simp [FinTM2.step, mkCfg, prog, cmpBranchA, TM2.step, TM2.stepAux, mkStk, Function.update]
                           congr 2; funext k; cases k <;> rfl)

private theorem eval_clean_sb (lb lo : List Bool) :
    (flip bind tm.step)^[lb.length + 1] (some (mkCfg (some .clean) [] [] lb lo)) =
      some (mkCfg none [] [] [] lo) := by
  induction lb with
  | nil => exact eval_one (step_clean_halt lo)
  | cons b lb ih =>
    rw [List.length_cons, Nat.add_right_comm]
    exact eval_succ (step_clean_sb b lb lo) ih

private theorem eval_clean_sa (la lb lo : List Bool) :
    (flip bind tm.step)^[la.length + lb.length + 1] (some (mkCfg (some .clean) [] la lb lo)) =
      some (mkCfg none [] [] [] lo) := by
  induction la with
  | nil => simpa using eval_clean_sb lb lo
  | cons a la ih =>
    rw [List.length_cons, show la.length + 1 + lb.length + 1 = la.length + lb.length + 1 + 1 by omega]
    exact eval_succ (step_clean_sa a la lb lo) ih

private theorem eval_clean (li : List (Fin 5)) (la lb lo : List Bool) :
    (flip bind tm.step)^[li.length + la.length + lb.length + 1]
        (some (mkCfg (some .clean) li la lb lo)) =
      some (mkCfg none [] [] [] lo) := by
  induction li with
  | nil => simpa using eval_clean_sa la lb lo
  | cons x li ih =>
    rw [List.length_cons,
      show li.length + 1 + la.length + lb.length + 1 = li.length + la.length + lb.length + 1 + 1 by omega]
    exact eval_succ (step_clean_inp x li la lb lo) ih

private theorem eval_readA_bits (bs : List Bool) (rest : List (Fin 5)) (acc lb lo : List Bool) :
    (flip bind tm.step)^[bs.length]
        (some (mkCfg (some .readA) (encodeBits bs ++ rest) acc lb lo)) =
      some (mkCfg (some .readA) rest (bs.reverse ++ acc) lb lo) := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    have hstep := step_readA_bit b (encodeBits bs ++ rest) acc lb lo
    have hrest := ih (b :: acc)
    have h := eval_succ hstep hrest
    simpa [encodeBits, List.reverse_cons, List.append_assoc, Nat.add_comm] using h

private theorem eval_readA (bs : List Bool) (rest : List (Fin 5)) (lb lo : List Bool) :
    (flip bind tm.step)^[bs.length + 1]
        (some (mkCfg (some .readA) (encodeBits bs ++ [2] ++ rest) [] lb lo)) =
      some (mkCfg (some .readSign) rest bs.reverse lb lo) := by
  have h1 := eval_readA_bits bs ([2] ++ rest) [] lb lo
  rw [← List.append_assoc, List.append_nil] at h1
  exact eval_trans h1 (eval_one (step_readA_sep rest bs.reverse lb lo))

private theorem eval_readB_bits (bs : List Bool) (rest : List (Fin 5)) (la acc lo : List Bool) :
    (flip bind tm.step)^[bs.length]
        (some (mkCfg (some .readB) (encodeBits bs ++ rest) la acc lo)) =
      some (mkCfg (some .readB) rest la (bs.reverse ++ acc) lo) := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    have hstep := step_readB_bit b (encodeBits bs ++ rest) la acc lo
    have hrest := ih (b :: acc)
    have h := eval_succ hstep hrest
    simpa [encodeBits, List.reverse_cons, List.append_assoc, Nat.add_comm] using h

private theorem eval_readB (bs : List Bool) (rest : List (Fin 5)) (la lo : List Bool) :
    (flip bind tm.step)^[bs.length + 1]
        (some (mkCfg (some .readB) (encodeBits bs ++ [2] ++ rest) la [] lo)) =
      some (mkCfg (some (.cmp .eq)) rest la bs.reverse lo) := by
  have h1 := eval_readB_bits bs ([2] ++ rest) la [] lo
  rw [← List.append_assoc, List.append_nil] at h1
  exact eval_trans h1 (eval_one (step_readB_sep rest la bs.reverse lo))

private theorem eval_cmp (o : Ordering) (la lb : List Bool) :
    (flip bind tm.step)^[max la.length lb.length + 1]
        (some (mkCfg (some (.cmp o)) [] la lb [])) =
      some (mkCfg none [] [] [] [cmpLists o la lb]) := by
  induction la generalizing o lb with
  | nil =>
    cases lb with
    | nil => simpa [cmpLists] using eval_one (step_cmp_nil_nil o [])
    | cons b lb =>
      have h1 := step_cmp_nil_cons o b lb []
      have h2 := eval_clean_sb lb [true]
      simpa [cmpLists, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using eval_succ h1 h2
  | cons a la ih =>
    cases lb with
    | nil =>
      have h1 := step_cmp_cons_nil o a la []
      have h2 := eval_clean_sa la [] [false]
      simpa [cmpLists, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using eval_succ h1 h2
    | cons b lb =>
      have h1 := step_cmp_cons_cons o a b la lb []
      have h2 := ih (combineOrd o a b) lb
      have h := eval_succ h1 h2
      have hmax : max (la.length + 1) (lb.length + 1) + 1 = max la.length lb.length + 1 + 1 := by
        omega
      simpa [cmpLists, hmax] using h

private def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (ofBits bs)

private theorem ofBits_bits (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => simp [Nat.bits_append_bit _ _ h, ofBits, ih]

private theorem ofBits_append_singleton (l : List Bool) (b : Bool) :
    ofBits (l ++ [b]) = ofBits l + if b then 2 ^ l.length else 0 := by
  induction l with
  | nil => cases b <;> simp [ofBits, Nat.bit]
  | cons a l ih =>
    cases a <;> cases b <;> simp [ofBits, Nat.bit, ih, Nat.pow_succ] <;> omega

private theorem ofBits_lt_two_pow (l : List Bool) : ofBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [ofBits]
  | cons a l ih =>
    cases a <;> simp [ofBits, Nat.bit, Nat.pow_succ] <;> omega

private theorem cmpLists_lt_len (o : Ordering) (as bs : List Bool) (h : as.length < bs.length) :
    cmpLists o as bs = true := by
  induction as generalizing o bs with
  | nil =>
    cases bs with
    | nil => simp at h
    | cons b bs => rfl
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs => exact ih (combineOrd o a b) bs (by simpa using h)

private theorem cmpLists_gt_len (o : Ordering) (as bs : List Bool) (h : bs.length < as.length) :
    cmpLists o as bs = false := by
  induction as generalizing o bs with
  | nil => simp at h
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs => exact ih (combineOrd o a b) bs (by simpa using h)

private theorem cmpLists_eq_len_lt (as bs : List Bool) (h : as.length = bs.length) :
    cmpLists .lt as bs = true := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs => exact ih bs (by simpa using h)

private theorem cmpLists_eq_len_gt (as bs : List Bool) (h : as.length = bs.length) :
    cmpLists .gt as bs = false := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs => exact ih bs (by simpa using h)

private theorem cmpLists_eq_len_eq (as bs : List Bool) (h : as.length = bs.length) :
    cmpLists .eq as bs = decide (ofBits as.reverse < ofBits bs.reverse) := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have hlen : as.length = bs.length := by simpa using h
      have h1 : ofBits as.reverse < 2 ^ as.length := by
        simpa using ofBits_lt_two_pow as.reverse
      have h2 : ofBits bs.reverse < 2 ^ bs.length := by
        simpa using ofBits_lt_two_pow bs.reverse
      cases a <;> cases b
      · simpa [cmpLists, combineOrd, List.reverse_cons, ofBits_append_singleton] using ih bs hlen
      · have hlt : ofBits as.reverse < ofBits bs.reverse + 2 ^ bs.length := by
          rw [← hlen]; omega
        have hord : combineOrd .eq false true = .lt := rfl
        simp [cmpLists, hord, List.reverse_cons, ofBits_append_singleton,
          cmpLists_eq_len_lt _ _ hlen, hlt]
      · have hnot : ¬(ofBits as.reverse + 2 ^ as.length < ofBits bs.reverse) := by
          rw [hlen]; omega
        have hord : combineOrd .eq true false = .gt := rfl
        simp [cmpLists, hord, List.reverse_cons, ofBits_append_singleton,
          cmpLists_eq_len_gt _ _ hlen, hnot]
      · have hord : combineOrd .eq true true = .eq := rfl
        simp [cmpLists, hord, List.reverse_cons, ofBits_append_singleton, hlen, ih bs hlen]

private theorem cmpLists_bits_reverse (n m : ℕ) :
    cmpLists .eq n.bits.reverse m.bits.reverse = decide (n < m) := by
  rcases lt_trichotomy n.bits.length m.bits.length with hlt | heq | hgt
  · have hnm : n < m := by
      rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len] at hlt
      exact lt_of_lt_of_le (Nat.lt_size_self n) (Nat.lt_size.mp hlt)
    rw [cmpLists_lt_len .eq _ _ (by simpa using hlt)]
    simp [hnm]
  · rw [cmpLists_eq_len_eq _ _ (by simpa using heq)]
    simp [ofBits_bits]
  · have hmn : m < n := by
      rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len] at hgt
      exact lt_of_lt_of_le (Nat.lt_size_self m) (Nat.lt_size.mp hgt)
    rw [cmpLists_gt_len .eq _ _ (by simpa using hgt)]
    simp [show ¬(n < m) by omega]

private def enc (u : ℕ × ℤ) : List (Fin 5) :=
  number u.1 ++ [if u.2 < 0 then 4 else 0] ++ number u.2.natAbs

private theorem enc_length (u : ℕ × ℤ) :
    (enc u).length = u.1.bits.length + u.2.natAbs.bits.length + 3 := by
  simp [enc, number]
  omega

private noncomputable def run_tm (u : ℕ × ℤ) :
    TM2OutputsInTime tm (enc u) (some [decide ((u.1 : ℤ) < u.2)])
      ((Polynomial.C 2 * Polynomial.X : Polynomial ℕ).eval (enc u).length) := by
  unfold TM2OutputsInTime
  have hinit : initList tm (enc u) = mkCfg (some .readA) (enc u) [] [] [] := initList_eq (enc u)
  have hhalt : Option.map (haltList tm) (some ([decide ((u.1 : ℤ) < u.2)] : List Bool)) =
      some (mkCfg none [] [] [] [decide ((u.1 : ℤ) < u.2)]) := by
    rw [Option.map_some, haltList_eq]
  rw [hinit, hhalt]
  have hlen := enc_length u
  have heval : (Polynomial.C 2 * Polynomial.X : Polynomial ℕ).eval (enc u).length =
      2 * (enc u).length := by simp
  by_cases hneg : u.2 < 0
  · have hans : decide ((u.1 : ℤ) < u.2) = false := by
      simp [show ¬((u.1 : ℤ) < u.2) by omega]
    have henc : enc u = encodeBits u.1.bits ++ [2] ++ ([4] ++ number u.2.natAbs) := by
      simp [enc, number, encodeBits, hneg, List.append_assoc]
    have h1 := eval_readA u.1.bits ([4] ++ number u.2.natAbs) [] []
    have h2 := eval_one (step_readSign_neg (number u.2.natAbs) u.1.bits.reverse [] [])
    have h3 := eval_clean (number u.2.natAbs) u.1.bits.reverse [] [false]
    have hrun := eval_trans (eval_trans h1 h2) h3
    rw [← henc, ← hans] at hrun
    refine ⟨⟨_, hrun⟩, ?_⟩
    rw [heval, hlen]
    simp [number]
    omega
  · have hans : decide ((u.1 : ℤ) < u.2) = decide (u.1 < u.2.natAbs) := by
      simp [show ((u.1 : ℤ) < u.2 ↔ u.1 < u.2.natAbs) by omega]
    have henc : enc u = encodeBits u.1.bits ++ [2] ++ ([0] ++ (encodeBits u.2.natAbs.bits ++ [2] ++ [])) := by
      simp [enc, number, encodeBits, hneg, List.append_assoc]
    have h1 := eval_readA u.1.bits ([0] ++ (encodeBits u.2.natAbs.bits ++ [2] ++ [])) [] []
    have h2 := eval_one (step_readSign_nonneg (encodeBits u.2.natAbs.bits ++ [2] ++ []) u.1.bits.reverse [] [])
    have h3 := eval_readB u.2.natAbs.bits [] u.1.bits.reverse []
    have h4 := eval_cmp .eq u.1.bits.reverse u.2.natAbs.bits.reverse
    have hrun := eval_trans (eval_trans (eval_trans h1 h2) h3) h4
    rw [← henc, cmpLists_bits_reverse, ← hans] at hrun
    refine ⟨⟨_, hrun⟩, ?_⟩
    rw [heval, hlen]
    simp
    omega

private noncomputable def machine :
    TM2ComputableInPolyTime
      (fun u : ℕ × ℤ => number u.1 ++ [if u.2 < 0 then 4 else 0] ++ number u.2.natAbs)
      (fun b : Bool => [b]) (fun u => decide ((u.1 : ℤ) < u.2)) where
  tm := tm
  inputAlphabet := Equiv.refl (Fin 5)
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 * Polynomial.X
  outputsFun u := by
    have h1 : List.map (Equiv.refl (Fin 5)).invFun (enc u) = enc u := List.map_id _
    have h2 : List.map (Equiv.refl Bool).invFun [decide ((u.1 : ℤ) < u.2)] =
        [decide ((u.1 : ℤ) < u.2)] := rfl
    change TM2OutputsInTime tm (List.map (Equiv.refl (Fin 5)).invFun (enc u))
      (some (List.map (Equiv.refl Bool).invFun [decide ((u.1 : ℤ) < u.2)]))
      ((Polynomial.C 2 * Polynomial.X : Polynomial ℕ).eval (enc u).length)
    rw [h1, h2]
    exact run_tm u

end H2Proof

theorem OMA.solution : OMA.R_mo_206815_R1.H2 := by
  exact ⟨H2Proof.machine, H2Proof.finite_Γ⟩
