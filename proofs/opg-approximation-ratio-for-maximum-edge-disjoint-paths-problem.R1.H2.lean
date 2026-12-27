import OMAReductions.R_opg_approximation_ratio_for_maximum_edge_disjoint_paths_problem_R1
import Mathlib

namespace OpgEdpComp

open OMA.S_opg_approximation_ratio_for_maximum_edge_disjoint_paths_problem
open Turing

/-! ### Section 1: MSB-first binary comparison of `Computability.encodeNat` -/

def valMSB : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) * 2 ^ l.length + valMSB l

lemma valMSB_append_singleton (l : List Bool) (b : Bool) :
    valMSB (l ++ [b]) = 2 * valMSB l + (if b then 1 else 0) := by
  induction l with
  | nil => simp [valMSB]
  | cons a l ih =>
    simp only [List.cons_append, valMSB, List.length_append, List.length_singleton, ih]
    rw [pow_succ']
    ring

lemma valMSB_lt_two_pow (l : List Bool) : valMSB l < 2 ^ l.length := by
  induction l with
  | nil => simp [valMSB]
  | cons b l ih =>
    cases b <;> simp only [valMSB, List.length_cons, pow_succ', Bool.false_eq_true, ↓reduceIte,
      zero_mul, one_mul, zero_add] <;> omega

lemma valMSB_encodePosNum_reverse (p : PosNum) :
    valMSB (Computability.encodePosNum p).reverse = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    simp only [Computability.encodePosNum, List.reverse_cons, valMSB_append_singleton, ih,
      Bool.false_eq_true, ↓reduceIte, add_zero, PosNum.cast_bit0]
    omega
  | bit1 p ih =>
    simp only [Computability.encodePosNum, List.reverse_cons, valMSB_append_singleton, ih,
      ↓reduceIte, PosNum.cast_bit1]
    omega

lemma valMSB_encodeNat_reverse (n : ℕ) :
    valMSB (Computability.encodeNat n).reverse = n := by
  have hcast : (((n : Num) : ℕ)) = n := Num.to_of_nat n
  unfold Computability.encodeNat
  cases h : (n : Num) with
  | zero =>
    rw [h] at hcast
    simpa [Computability.encodeNum, valMSB] using hcast
  | pos p =>
    rw [h] at hcast
    simpa [Computability.encodeNum, valMSB_encodePosNum_reverse] using hcast

lemma two_pow_pred_le_encodePosNum (p : PosNum) :
    2 ^ ((Computability.encodePosNum p).length - 1) ≤ (p : ℕ) := by
  induction p with
  | one => simp [Computability.encodePosNum]
  | bit0 p ih =>
    have hpos : 0 < (Computability.encodePosNum p).length :=
      List.length_pos_of_ne_nil (Computability.encodePosNum_nonempty p)
    have hlen : (Computability.encodePosNum p.bit0).length - 1 =
        ((Computability.encodePosNum p).length - 1) + 1 := by
      simp only [Computability.encodePosNum, List.length_cons]; omega
    rw [hlen, pow_succ', PosNum.cast_bit0]; omega
  | bit1 p ih =>
    have hpos : 0 < (Computability.encodePosNum p).length :=
      List.length_pos_of_ne_nil (Computability.encodePosNum_nonempty p)
    have hlen : (Computability.encodePosNum p.bit1).length - 1 =
        ((Computability.encodePosNum p).length - 1) + 1 := by
      simp only [Computability.encodePosNum, List.length_cons]; omega
    rw [hlen, pow_succ', PosNum.cast_bit1]; omega

lemma two_pow_pred_le_of_encodeNat_ne_nil {n : ℕ} (hne : Computability.encodeNat n ≠ []) :
    2 ^ ((Computability.encodeNat n).length - 1) ≤ n := by
  have hcast : (((n : Num) : ℕ)) = n := Num.to_of_nat n
  unfold Computability.encodeNat at hne ⊢
  cases h : (n : Num) with
  | zero => rw [h] at hne; exact absurd rfl hne
  | pos p =>
    rw [h] at hcast
    simpa [Computability.encodeNum, ← hcast] using two_pow_pred_le_encodePosNum p

def cmpMSB : List Bool → List Bool → Option Bool → Bool
  | [], [], acc => acc.getD false
  | [], _ :: _, _ => true
  | _ :: _, [], _ => false
  | a :: as, b :: bs, acc =>
    let acc' := match acc with
      | some r => some r
      | none => if a = b then none else some b
    cmpMSB as bs acc'

lemma cmpMSB_of_lt_length :
    ∀ (u v : List Bool) (acc : Option Bool), u.length < v.length → cmpMSB u v acc = true
  | [], [], _, h => by simp at h
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, h => by simp at h
  | _ :: as, _ :: bs, _, h => cmpMSB_of_lt_length as bs _ (by simpa using h)

lemma cmpMSB_of_gt_length :
    ∀ (u v : List Bool) (acc : Option Bool), v.length < u.length → cmpMSB u v acc = false
  | [], [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, _ => rfl
  | _ :: as, _ :: bs, _, h => cmpMSB_of_gt_length as bs _ (by simpa using h)

lemma cmpMSB_some_of_eq_length :
    ∀ (u v : List Bool) (r : Bool), u.length = v.length → cmpMSB u v (some r) = r
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | _ :: as, _ :: bs, r, h => cmpMSB_some_of_eq_length as bs r (by simpa using h)

lemma cmpMSB_none_of_eq_length :
    ∀ (u v : List Bool), u.length = v.length → cmpMSB u v none = decide (valMSB u < valMSB v)
  | [], [], _ => by simp [cmpMSB, valMSB]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    have hlen : as.length = bs.length := by simpa using h
    have ha : valMSB as < 2 ^ bs.length := hlen ▸ valMSB_lt_two_pow as
    have hb : valMSB bs < 2 ^ bs.length := valMSB_lt_two_pow bs
    cases a <;> cases b
    · simp only [cmpMSB, ↓reduceIte, valMSB, Bool.false_eq_true, zero_mul, zero_add]
      exact cmpMSB_none_of_eq_length as bs hlen
    · simp only [cmpMSB, Bool.false_eq_true, ↓reduceIte, cmpMSB_some_of_eq_length as bs true hlen,
        valMSB, zero_mul, zero_add, one_mul, hlen]
      symm; rw [decide_eq_true_iff]; omega
    · simp only [cmpMSB, Bool.true_eq_false, ↓reduceIte, cmpMSB_some_of_eq_length as bs false hlen,
        valMSB, Bool.false_eq_true, zero_mul, zero_add, one_mul, hlen]
      symm; rw [decide_eq_false_iff_not]; omega
    · simp only [cmpMSB, ↓reduceIte, valMSB, one_mul, hlen]
      rw [cmpMSB_none_of_eq_length as bs hlen]
      simp

lemma cmpMSB_encodeNat_reverse (n m : ℕ) :
    cmpMSB (Computability.encodeNat n).reverse (Computability.encodeNat m).reverse none =
      decide (n < m) := by
  set u := (Computability.encodeNat n).reverse
  set v := (Computability.encodeNat m).reverse
  have hu_val : valMSB u = n := valMSB_encodeNat_reverse n
  have hv_val : valMSB v = m := valMSB_encodeNat_reverse m
  rcases lt_trichotomy u.length v.length with hlt | heq | hgt
  · rw [cmpMSB_of_lt_length u v none hlt]
    symm; rw [decide_eq_true_iff]
    have hv_ne : Computability.encodeNat m ≠ [] := by
      intro hm
      have hv0 : v.length = 0 := by simp [v, hm]
      omega
    have h1 : n < 2 ^ u.length := hu_val ▸ valMSB_lt_two_pow u
    have h2 : 2 ^ ((Computability.encodeNat m).length - 1) ≤ m :=
      two_pow_pred_le_of_encodeNat_ne_nil hv_ne
    have h3 : u.length ≤ (Computability.encodeNat m).length - 1 := by
      have : v.length = (Computability.encodeNat m).length := List.length_reverse
      omega
    have h4 : 2 ^ u.length ≤ 2 ^ ((Computability.encodeNat m).length - 1) :=
      Nat.pow_le_pow_right (by omega) h3
    omega
  · rw [cmpMSB_none_of_eq_length u v heq, hu_val, hv_val]
  · rw [cmpMSB_of_gt_length u v none hgt]
    symm; rw [decide_eq_false_iff_not]
    have hu_ne : Computability.encodeNat n ≠ [] := by
      intro hn
      have hu0 : u.length = 0 := by simp [u, hn]
      omega
    have h1 : m < 2 ^ v.length := hv_val ▸ valMSB_lt_two_pow v
    have h2 : 2 ^ ((Computability.encodeNat n).length - 1) ≤ n :=
      two_pow_pred_le_of_encodeNat_ne_nil hu_ne
    have h3 : v.length ≤ (Computability.encodeNat n).length - 1 := by
      have : u.length = (Computability.encodeNat n).length := List.length_reverse
      omega
    have h4 : 2 ^ v.length ≤ 2 ^ ((Computability.encodeNat n).length - 1) :=
      Nat.pow_le_pow_right (by omega) h3
    omega

/-! ### Section 2: General `TM2` stack growth bound and sub-machine embedding -/

lemma flip_bind_some {α : Type*} (f : α → Option α) (x : α) :
    flip bind f (some x) = f x := rfl

lemma flip_bind_none {α : Type*} (f : α → Option α) :
    flip bind f none = none := rfl

lemma iterate_bind_none {α : Type*} (f : α → Option α) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply, flip_bind_none]
    exact iterate_bind_none f n

lemma iterate_bind_succ_some {α : Type*} (f : α → Option α) (n : ℕ) (x : α) :
    (flip bind f)^[n + 1] (some x) = (flip bind f)^[n] (f x) := by
  rw [Function.iterate_succ_apply, flip_bind_some]

lemma initList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk tm.k₀ = s := by
  dsimp only [initList]
  rw [dif_pos rfl]
  rfl

lemma initList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₀)) {k : tm.K} (h : k ≠ tm.k₀) :
    (initList tm s).stk k = [] := by
  dsimp only [initList]
  rw [dif_neg h]

lemma haltList_stk_self (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk tm.k₁ = s := by
  dsimp only [haltList]
  rw [dif_pos rfl]
  rfl

lemma haltList_stk_ne (tm : FinTM2) (s : List (tm.Γ tm.k₁)) {k : tm.K} (h : k ≠ tm.k₁) :
    (haltList tm s).stk k = [] := by
  dsimp only [haltList]
  rw [dif_neg h]

def maxPushes {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + maxPushes q
  | .peek _ _ q => maxPushes q
  | .pop _ _ q => maxPushes q
  | .load _ q => maxPushes q
  | .branch _ q₁ q₂ => max (maxPushes q₁) (maxPushes q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} :
    ∀ (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K),
      ((TM2.stepAux q v S).stk k).length ≤ (S k).length + maxPushes q
  | .push k' f q, v, S, k => by
    have ih := stepAux_stk_length_le q v (Function.update S k' (f v :: S k')) k
    simp only [TM2.stepAux, maxPushes]
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at ih; omega
    · simp only [Function.update_of_ne hk] at ih; omega
  | .peek k' f q, v, S, k => stepAux_stk_length_le q (f v (S k').head?) S k
  | .pop k' f q, v, S, k => by
    have ih := stepAux_stk_length_le q (f v (S k').head?) (Function.update S k' (S k').tail) k
    simp only [TM2.stepAux, maxPushes]
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_tail] at ih; omega
    · simp only [Function.update_of_ne hk] at ih; exact ih
  | .load f q, v, S, k => stepAux_stk_length_le q (f v) S k
  | .branch f q₁ q₂, v, S, k => by
    simp only [TM2.stepAux, maxPushes]
    cases f v
    · exact (stepAux_stk_length_le q₂ v S k).trans (by omega)
    · exact (stepAux_stk_length_le q₁ v S k).trans (by omega)
  | .goto _, _, _, _ => by simp [TM2.stepAux, maxPushes]
  | .halt, _, _, _ => by simp [TM2.stepAux, maxPushes]

def maxStepPushes (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => maxPushes (tm.m l))

lemma step_stk_length_le (tm : FinTM2) (c c' : tm.Cfg) (h : tm.step c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + maxStepPushes tm := by
  let _ := tm.ΛFin
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    simp only [FinTM2.step, TM2.step] at h
    injection h with h
    subst h
    have h1 := stepAux_stk_length_le (tm.m l) v S k
    have h2 : maxPushes (tm.m l) ≤ maxStepPushes tm :=
      Finset.le_sup (f := fun l : tm.Λ => maxPushes (tm.m l)) (Finset.mem_univ l)
    dsimp only
    omega

lemma iterate_step_stk_length_le (tm : FinTM2) :
    ∀ (n : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[n] (some c) = some c' →
      ∀ k : tm.K, (c'.stk k).length ≤ (c.stk k).length + n * maxStepPushes tm
  | 0, c, c', h, k => by
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; simp
  | n + 1, c, c', h, k => by
    rw [iterate_bind_succ_some] at h
    cases hstep : tm.step c with
    | none =>
      rw [hstep, iterate_bind_none] at h
      exact absurd h (by simp)
    | some cm =>
      rw [hstep] at h
      have h1 := step_stk_length_le tm c cm hstep k
      have h2 := iterate_step_stk_length_le tm n cm c' h k
      have hmul : (n + 1) * maxStepPushes tm = n * maxStepPushes tm + maxStepPushes tm := by ring
      omega

lemma length_eq_mpr_list {α : Type} {F : α → Type} {a b : α} (h : a = b) (xs : List (F b)) :
    (Eq.mpr (congrArg (fun x => List (F x)) h) xs).length = xs.length := by
  subst h; rfl

lemma outputsInTime_length_le {tm : FinTM2} {l : List (tm.Γ tm.k₀)} {l' : List (tm.Γ tm.k₁)} {T : ℕ}
    (h : Turing.TM2OutputsInTime tm l (some l') T) :
    l'.length ≤ l.length + T * maxStepPushes tm := by
  have hlen := iterate_step_stk_length_le tm h.steps (initList tm l) (haltList tm l')
    h.evals_in_steps tm.k₁
  have hout : ((haltList tm l').stk tm.k₁).length = l'.length := by
    rw [haltList_stk_self]
  have hin : ((initList tm l).stk tm.k₁).length ≤ l.length := by
    simp only [initList]
    split_ifs with hk
    · rw [length_eq_mpr_list hk]
    · simp
  have hmul : h.steps * maxStepPushes tm ≤ T * maxStepPushes tm :=
    Nat.mul_le_mul_right _ h.steps_le_m
  omega

def liftStmt {K₁ K₂ : Type} {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type}
    (embK : K₁ → K₂) (embΛ : Λ₁ → Λ₂) (nextΛ : Λ₂)
    (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂) :
    TM2.Stmt (fun k => Γ₂ (embK k)) Λ₁ σ₁ → TM2.Stmt Γ₂ Λ₂ σ₂
  | .push k f q =>
      .push (embK k) (fun v => f (getσ v)) (liftStmt embK embΛ nextΛ getσ setσ q)
  | .peek k f q =>
      .peek (embK k) (fun v o => setσ v (f (getσ v) o)) (liftStmt embK embΛ nextΛ getσ setσ q)
  | .pop k f q =>
      .pop (embK k) (fun v o => setσ v (f (getσ v) o)) (liftStmt embK embΛ nextΛ getσ setσ q)
  | .load f q =>
      .load (fun v => setσ v (f (getσ v))) (liftStmt embK embΛ nextΛ getσ setσ q)
  | .branch f q₁ q₂ =>
      .branch (fun v => f (getσ v))
        (liftStmt embK embΛ nextΛ getσ setσ q₁)
        (liftStmt embK embΛ nextΛ getσ setσ q₂)
  | .goto f => .goto (fun v => embΛ (f (getσ v)))
  | .halt => .goto (fun _ => nextΛ)

lemma stepAux_liftStmt {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type}
    (embK : K₁ → K₂) (hK : Function.Injective embK)
    (embΛ : Λ₁ → Λ₂) (nextΛ : Λ₂)
    (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂)
    (h_get_set : ∀ v s, getσ (setσ v s) = s)
    (h_set_set : ∀ v s₁ s₂, setσ (setσ v s₁) s₂ = setσ v s₂)
    (h_set_get : ∀ v, setσ v (getσ v) = v) :
    ∀ (q : TM2.Stmt (fun k => Γ₂ (embK k)) Λ₁ σ₁) (v : σ₂) (S : ∀ k, List (Γ₂ k)),
      let c₁ := TM2.stepAux q (getσ v) (fun k => S (embK k))
      let c₂ := TM2.stepAux (liftStmt embK embΛ nextΛ getσ setσ q) v S
      c₂.l = (match c₁.l with | some l => some (embΛ l) | none => some nextΛ) ∧
      c₂.var = setσ v c₁.var ∧
      (∀ k : K₁, c₂.stk (embK k) = c₁.stk k) ∧
      (∀ k₂ : K₂, (∀ k₁, embK k₁ ≠ k₂) → c₂.stk k₂ = S k₂)
  | .push k f q, v, S => by
    let S' := Function.update S (embK k) (f (getσ v) :: S (embK k))
    have hcomp : (fun j => S' (embK j)) =
        Function.update (fun j => S (embK j)) k (f (getσ v) :: S (embK k)) := by
      funext j
      by_cases hj : j = k
      · subst hj; simp [S']
      · have hne : embK j ≠ embK k := fun h => hj (hK h)
        simp [S', hj, hne]
    have ih := stepAux_liftStmt embK hK embΛ nextΛ getσ setσ h_get_set h_set_set h_set_get q v S'
    simp only [liftStmt, TM2.stepAux]
    rw [hcomp] at ih
    refine ⟨ih.1, ih.2.1, ih.2.2.1, fun k₂ hk₂ => ?_⟩
    rw [ih.2.2.2 k₂ hk₂]
    exact Function.update_of_ne (Ne.symm (hk₂ k)) _ _
  | .peek k f q, v, S => by
    let v' := setσ v (f (getσ v) (S (embK k)).head?)
    have ih := stepAux_liftStmt embK hK embΛ nextΛ getσ setσ h_get_set h_set_set h_set_get q v' S
    simp only [liftStmt, TM2.stepAux]
    rw [h_get_set] at ih
    exact ⟨ih.1, by rw [ih.2.1, h_set_set], ih.2.2.1, ih.2.2.2⟩
  | .pop k f q, v, S => by
    let v' := setσ v (f (getσ v) (S (embK k)).head?)
    let S' := Function.update S (embK k) (S (embK k)).tail
    have hcomp : (fun j => S' (embK j)) =
        Function.update (fun j => S (embK j)) k (S (embK k)).tail := by
      funext j
      by_cases hj : j = k
      · subst hj; simp [S']
      · have hne : embK j ≠ embK k := fun h => hj (hK h)
        simp [S', hj, hne]
    have ih := stepAux_liftStmt embK hK embΛ nextΛ getσ setσ h_get_set h_set_set h_set_get q v' S'
    simp only [liftStmt, TM2.stepAux]
    rw [h_get_set, hcomp] at ih
    refine ⟨ih.1, by rw [ih.2.1, h_set_set], ih.2.2.1, fun k₂ hk₂ => ?_⟩
    rw [ih.2.2.2 k₂ hk₂]
    exact Function.update_of_ne (Ne.symm (hk₂ k)) _ _
  | .load f q, v, S => by
    let v' := setσ v (f (getσ v))
    have ih := stepAux_liftStmt embK hK embΛ nextΛ getσ setσ h_get_set h_set_set h_set_get q v' S
    simp only [liftStmt, TM2.stepAux]
    rw [h_get_set] at ih
    exact ⟨ih.1, by rw [ih.2.1, h_set_set], ih.2.2.1, ih.2.2.2⟩
  | .branch f q₁ q₂, v, S => by
    simp only [liftStmt, TM2.stepAux]
    cases f (getσ v)
    · exact stepAux_liftStmt embK hK embΛ nextΛ getσ setσ h_get_set h_set_set h_set_get q₂ v S
    · exact stepAux_liftStmt embK hK embΛ nextΛ getσ setσ h_get_set h_set_set h_set_get q₁ v S
  | .goto f, v, S => by simp [liftStmt, TM2.stepAux, h_set_get]
  | .halt, v, S => by simp [liftStmt, TM2.stepAux, h_set_get]

lemma sim_iterate_tm2
    {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type}
    (embK : K₁ → K₂) (hK : Function.Injective embK)
    (embΛ : Λ₁ → Λ₂) (nextΛ : Λ₂)
    (getσ : σ₂ → σ₁) (setσ : σ₂ → σ₁ → σ₂)
    (h_get_set : ∀ v s, getσ (setσ v s) = s)
    (h_set_set : ∀ v s₁ s₂, setσ (setσ v s₁) s₂ = setσ v s₂)
    (h_set_get : ∀ v, setσ v (getσ v) = v)
    (M₁ : Λ₁ → TM2.Stmt (fun k => Γ₂ (embK k)) Λ₁ σ₁)
    (M₂ : Λ₂ → TM2.Stmt Γ₂ Λ₂ σ₂)
    (hm : ∀ l : Λ₁, M₂ (embΛ l) = liftStmt embK embΛ nextΛ getσ setσ (M₁ l))
    (v₀ : σ₂) (S₀ : ∀ k, List (Γ₂ k)) :
    ∀ (n : ℕ) (c₁ c₁' : TM2.Cfg (fun k => Γ₂ (embK k)) Λ₁ σ₁) (c₂ : TM2.Cfg Γ₂ Λ₂ σ₂),
      (flip bind (TM2.step M₁))^[n] (some c₁) = some c₁' →
      c₂.l = (match c₁.l with | some l => some (embΛ l) | none => some nextΛ) →
      c₂.var = setσ v₀ c₁.var →
      (∀ k : K₁, c₂.stk (embK k) = c₁.stk k) →
      (∀ k₂ : K₂, (∀ k₁, embK k₁ ≠ k₂) → c₂.stk k₂ = S₀ k₂) →
      ∃ c₂' : TM2.Cfg Γ₂ Λ₂ σ₂,
        (flip bind (TM2.step M₂))^[n] (some c₂) = some c₂' ∧
        c₂'.l = (match c₁'.l with | some l => some (embΛ l) | none => some nextΛ) ∧
        c₂'.var = setσ v₀ c₁'.var ∧
        (∀ k : K₁, c₂'.stk (embK k) = c₁'.stk k) ∧
        (∀ k₂ : K₂, (∀ k₁, embK k₁ ≠ k₂) → c₂'.stk k₂ = S₀ k₂) := by
  intro n
  induction n with
  | zero =>
    intro c₁ c₁' c₂ h hl hv hk hrest
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    exact ⟨c₂, rfl, hl, hv, hk, hrest⟩
  | succ n ih =>
    intro c₁ c₁' c₂ h hl hv hk hrest
    rw [iterate_bind_succ_some] at h
    rcases c₁ with ⟨l₁, v₁, S₁⟩
    cases l₁ with
    | none =>
      have hnone : TM2.step M₁ ⟨none, v₁, S₁⟩ = none := rfl
      rw [hnone, iterate_bind_none] at h
      exact absurd h (by simp)
    | some l =>
      have hstep₁ : TM2.step M₁ ⟨some l, v₁, S₁⟩ = some (TM2.stepAux (M₁ l) v₁ S₁) := rfl
      rw [hstep₁] at h
      rcases c₂ with ⟨l₂, v₂, S₂⟩
      dsimp only at hl hv hk hrest
      subst hl
      have hstep₂ : TM2.step M₂ ⟨some (embΛ l), v₂, S₂⟩ =
          some (TM2.stepAux (liftStmt embK embΛ nextΛ getσ setσ (M₁ l)) v₂ S₂) := by
        simp [TM2.step, hm l]
      have haux := stepAux_liftStmt embK hK embΛ nextΛ getσ setσ h_get_set h_set_set h_set_get
        (M₁ l) v₂ S₂
      have hv_eq : getσ v₂ = v₁ := by rw [hv, h_get_set]
      have hS_eq : (fun k => S₂ (embK k)) = S₁ := funext hk
      rw [hv_eq, hS_eq] at haux
      let c₁_mid := TM2.stepAux (M₁ l) v₁ S₁
      let c₂_mid := TM2.stepAux (liftStmt embK embΛ nextΛ getσ setσ (M₁ l)) v₂ S₂
      obtain ⟨c₂', hiter, hl', hv', hk', hrest'⟩ :=
        ih c₁_mid c₁' c₂_mid h haux.1
          (by dsimp only [c₁_mid, c₂_mid]; rw [haux.2.1, hv, h_set_set])
          haux.2.2.1
          (fun k₂ hk₂ => by dsimp only [c₂_mid]; rw [haux.2.2.2 k₂ hk₂, hrest k₂ hk₂])
      refine ⟨c₂', ?_, hl', hv', hk', hrest'⟩
      rw [iterate_bind_succ_some, hstep₂]
      exact hiter

/-! ### Section 3: Composed `FinTM2` machine -/

inductive AuxK
  | sA
  | sB
  | revBuf
  | out
  deriving DecidableEq

instance : Fintype AuxK :=
  ⟨{.sA, .sB, .revBuf, .out}, fun x => by cases x <;> simp⟩

inductive CtrlΛ
  | splitS
  | copyToRev
  | copyToM2
  | readR
  | drainM2
  | cmpLoop
  | drainA
  | drainB
  deriving DecidableEq

instance : Fintype CtrlΛ :=
  ⟨{.splitS, .copyToRev, .copyToM2, .readR, .drainM2, .cmpLoop, .drainA, .drainB},
    fun x => by cases x <;> simp⟩

abbrev CompK (M₁ M₂ : FinTM2) : Type := M₁.K ⊕ (M₂.K ⊕ AuxK)

abbrev CompΓ (M₁ M₂ : FinTM2) : CompK M₁ M₂ → Type
  | .inl k => M₁.Γ k
  | .inr (.inl k) => M₂.Γ k
  | .inr (.inr .sA) => Bool
  | .inr (.inr .sB) => Bool
  | .inr (.inr .revBuf) => Alphabet
  | .inr (.inr .out) => Bool

abbrev CompΛ (M₁ M₂ : FinTM2) : Type := M₁.Λ ⊕ (M₂.Λ ⊕ CtrlΛ)
abbrev Ctrlσ : Type := Option Alphabet × Option Bool × Option Bool × Option Bool
abbrev ctrlInit : Ctrlσ := (none, none, none, none)
abbrev Compσ (M₁ M₂ : FinTM2) : Type := M₁.σ × M₂.σ × Ctrlσ

section ComposedMachine

variable (redM ansM : TM2ComputableAux Alphabet Alphabet)

abbrev k1Red : CompK redM.tm ansM.tm := .inl redM.tm.k₁
abbrev k0Ans : CompK redM.tm ansM.tm := .inr (.inl ansM.tm.k₀)
abbrev k1Ans : CompK redM.tm ansM.tm := .inr (.inl ansM.tm.k₁)
abbrev kSA : CompK redM.tm ansM.tm := .inr (.inr .sA)
abbrev kSB : CompK redM.tm ansM.tm := .inr (.inr .sB)
abbrev kRev : CompK redM.tm ansM.tm := .inr (.inr .revBuf)
abbrev kOut : CompK redM.tm ansM.tm := .inr (.inr .out)

abbrev hostInit : Compσ redM.tm ansM.tm :=
  (redM.tm.initialState, ansM.tm.initialState, ctrlInit)

abbrev getSym (v : Compσ redM.tm ansM.tm) : Option Alphabet := v.2.2.1
abbrev setSym (v : Compσ redM.tm ansM.tm) (x : Option Alphabet) : Compσ redM.tm ansM.tm :=
  (v.1, v.2.1, (x, v.2.2.2))

abbrev getA (v : Compσ redM.tm ansM.tm) : Option Bool := v.2.2.2.1
abbrev setA (v : Compσ redM.tm ansM.tm) (x : Option Bool) : Compσ redM.tm ansM.tm :=
  (v.1, v.2.1, (v.2.2.1, x, v.2.2.2.2))

abbrev getB (v : Compσ redM.tm ansM.tm) : Option Bool := v.2.2.2.2.1
abbrev setB (v : Compσ redM.tm ansM.tm) (x : Option Bool) : Compσ redM.tm ansM.tm :=
  (v.1, v.2.1, (v.2.2.1, v.2.2.2.1, x, v.2.2.2.2.2))

abbrev getCmp (v : Compσ redM.tm ansM.tm) : Option Bool := v.2.2.2.2.2
abbrev setCmp (v : Compσ redM.tm ansM.tm) (x : Option Bool) : Compσ redM.tm ansM.tm :=
  (v.1, v.2.1, (v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, x))

def isBitOpt : Option Alphabet → Bool
  | some (.bit _) => true
  | _ => false

def bitOfOpt : Option Alphabet → Bool
  | some (.bit b) => b
  | _ => false

def ctrlStmt : CtrlΛ → TM2.Stmt (CompΓ redM.tm ansM.tm) (CompΛ redM.tm ansM.tm) (Compσ redM.tm ansM.tm)
  | .splitS =>
      .pop (k1Red redM ansM) (fun v o => setSym redM ansM v (o.map redM.outputAlphabet)) <|
        .branch (fun v => isBitOpt (getSym redM ansM v))
          (.push (kSA redM ansM) (fun v => bitOfOpt (getSym redM ansM v)) <|
            .goto (fun _ => .inr (.inr .splitS)))
          (.goto (fun _ => .inr (.inr .copyToRev)))
  | .copyToRev =>
      .pop (k1Red redM ansM) (fun v o => setSym redM ansM v (o.map redM.outputAlphabet)) <|
        .branch (fun v => (getSym redM ansM v).isSome)
          (.push (kRev redM ansM) (fun v => (getSym redM ansM v).getD .blank) <|
            .goto (fun _ => .inr (.inr .copyToRev)))
          (.goto (fun _ => .inr (.inr .copyToM2)))
  | .copyToM2 =>
      .pop (kRev redM ansM) (fun v o => setSym redM ansM v o) <|
        .branch (fun v => (getSym redM ansM v).isSome)
          (.push (k0Ans redM ansM) (fun v => ansM.inputAlphabet.symm ((getSym redM ansM v).getD .blank)) <|
            .goto (fun _ => .inr (.inr .copyToM2)))
          (.load (fun v => (v.1, v.2.1, ctrlInit)) <|
            .goto (fun _ => .inr (.inl ansM.tm.main)))
  | .readR =>
      .pop (k1Ans redM ansM) (fun v o => setSym redM ansM v (o.map ansM.outputAlphabet)) <|
        .branch (fun v => isBitOpt (getSym redM ansM v))
          (.push (kSB redM ansM) (fun v => bitOfOpt (getSym redM ansM v)) <|
            .goto (fun _ => .inr (.inr .readR)))
          (.goto (fun _ => .inr (.inr .drainM2)))
  | .drainM2 =>
      .pop (k1Ans redM ansM) (fun v o => setSym redM ansM v (o.map ansM.outputAlphabet)) <|
        .branch (fun v => (getSym redM ansM v).isSome)
          (.goto (fun _ => .inr (.inr .drainM2)))
          (.load (fun v => (v.1, v.2.1, ctrlInit)) <|
            .goto (fun _ => .inr (.inr .cmpLoop)))
  | .cmpLoop =>
      .pop (kSA redM ansM) (setA redM ansM) <|
        .pop (kSB redM ansM) (setB redM ansM) <|
          .branch (fun v => (getA redM ansM v).isSome)
            (.branch (fun v => (getB redM ansM v).isSome)
              (.load (fun v =>
                  let a := (getA redM ansM v).getD false
                  let b := (getB redM ansM v).getD false
                  let c' := match getCmp redM ansM v with
                    | some r => some r
                    | none => if a = b then none else some b
                  setCmp redM ansM v c') <|
                .goto (fun _ => .inr (.inr .cmpLoop)))
              (.push (kOut redM ansM) (fun _ => false) <|
                .goto (fun _ => .inr (.inr .drainA))))
            (.branch (fun v => (getB redM ansM v).isSome)
              (.push (kOut redM ansM) (fun _ => true) <|
                .goto (fun _ => .inr (.inr .drainB)))
              (.push (kOut redM ansM) (fun v => (getCmp redM ansM v).getD false) <|
                .load (fun _ => hostInit redM ansM) <|
                .halt))
  | .drainA =>
      .pop (kSA redM ansM) (setA redM ansM) <|
        .branch (fun v => (getA redM ansM v).isSome)
          (.goto (fun _ => .inr (.inr .drainA)))
          (.load (fun _ => hostInit redM ansM) <| .halt)
  | .drainB =>
      .pop (kSB redM ansM) (setB redM ansM) <|
        .branch (fun v => (getB redM ansM v).isSome)
          (.goto (fun _ => .inr (.inr .drainB)))
          (.load (fun _ => hostInit redM ansM) <| .halt)

def compM :
    CompΛ redM.tm ansM.tm →
      TM2.Stmt (CompΓ redM.tm ansM.tm) (CompΛ redM.tm ansM.tm) (Compσ redM.tm ansM.tm)
  | .inl l =>
      liftStmt Sum.inl Sum.inl (.inr (.inr .splitS))
        (fun v : Compσ redM.tm ansM.tm => v.1)
        (fun v s => (s, v.2))
        (redM.tm.m l)
  | .inr (.inl l) =>
      liftStmt (fun k => .inr (.inl k)) (fun l => .inr (.inl l)) (.inr (.inr .readR))
        (fun v : Compσ redM.tm ansM.tm => v.2.1)
        (fun v s => (v.1, s, v.2.2))
        (ansM.tm.m l)
  | .inr (.inr c) => ctrlStmt redM ansM c

abbrev compTM : FinTM2 where
  K := CompK redM.tm ansM.tm
  kDecidableEq := inferInstance
  kFin :=
    letI := redM.tm.kFin
    letI := ansM.tm.kFin
    inferInstance
  k₀ := .inl redM.tm.k₀
  k₁ := kOut redM ansM
  Γ := CompΓ redM.tm ansM.tm
  Λ := CompΛ redM.tm ansM.tm
  main := .inl redM.tm.main
  ΛFin :=
    letI := redM.tm.ΛFin
    letI := ansM.tm.ΛFin
    inferInstance
  σ := Compσ redM.tm ansM.tm
  initialState := hostInit redM ansM
  σFin :=
    letI := redM.tm.σFin
    letI := ansM.tm.σFin
    inferInstance
  Γk₀Fin := redM.tm.Γk₀Fin
  m := compM redM ansM

abbrev compAux : TM2ComputableAux Alphabet Bool where
  tm := compTM redM ansM
  inputAlphabet := redM.inputAlphabet
  outputAlphabet := Equiv.refl Bool

abbrev CompCfg := TM2.Cfg (CompΓ redM.tm ansM.tm) (CompΛ redM.tm ansM.tm) (Compσ redM.tm ansM.tm)
abbrev CompStk := ∀ k : CompK redM.tm ansM.tm, List (CompΓ redM.tm ansM.tm k)

/-! ### Section 4: Control-phase step lemmas -/

lemma run_splitS (bits : List Bool) (rest : List (redM.tm.Γ redM.tm.k₁)) :
    ∀ (acc : List Bool) (v : Compσ redM.tm ansM.tm) (S : CompStk redM ansM),
      S (k1Red redM ansM) =
        (bits.map .bit).map redM.outputAlphabet.symm ++ (redM.outputAlphabet.symm .comma :: rest) →
      S (kSA redM ansM) = acc →
      ∃ v' : Compσ redM.tm ansM.tm,
        v'.1 = v.1 ∧ v'.2.1 = v.2.1 ∧
        (flip bind (TM2.step (compM redM ansM)))^[bits.length + 1]
            (some (⟨some (.inr (.inr .splitS)), v, S⟩ : CompCfg redM ansM)) =
          some ⟨some (.inr (.inr .copyToRev)), v',
            Function.update (Function.update S (k1Red redM ansM) rest) (kSA redM ansM)
              (bits.reverse ++ acc)⟩ := by
  induction bits with
  | nil =>
    intro acc v S h1 hA
    refine ⟨setSym redM ansM v (some .comma), rfl, rfl, ?_⟩
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    simp only [TM2.step, compM, ctrlStmt, TM2.stepAux, h1, List.map_nil, List.nil_append,
      List.head?_cons, Option.map_some, Equiv.apply_symm_apply, getSym, setSym, isBitOpt,
      cond_false, List.tail_cons, Option.some.injEq]
    congr 1; funext k
    by_cases hkA : k = kSA redM ansM
    · subst hkA; simp [hA]
    · by_cases hk1 : k = k1Red redM ansM
      · subst hk1; simp [hkA]
      · simp [hkA, hk1]
  | cons b bs ih =>
    intro acc v S h1 hA
    have hne : k1Red redM ansM ≠ kSA redM ansM := by simp
    let tail1 := (bs.map .bit).map redM.outputAlphabet.symm ++
      (redM.outputAlphabet.symm .comma :: rest)
    let S' : CompStk redM ansM :=
      Function.update (Function.update S (k1Red redM ansM) tail1) (kSA redM ansM) (b :: acc)
    have hstep : TM2.step (compM redM ansM) ⟨some (.inr (.inr .splitS)), v, S⟩ =
        some ⟨some (.inr (.inr .splitS)), setSym redM ansM v (some (.bit b)), S'⟩ := by
      simp only [TM2.step, compM, ctrlStmt, TM2.stepAux, h1, List.map_cons, List.cons_append,
        List.head?_cons, Option.map_some, Equiv.apply_symm_apply, getSym, setSym, isBitOpt,
        cond_true, bitOfOpt, List.tail_cons, Option.some.injEq, S', tail1]
      congr 1
      simp [hA]
    obtain ⟨v', hv1, hv2, hiter⟩ := ih (b :: acc) (setSym redM ansM v (some (.bit b))) S'
      (by simp [S', hne, tail1]) (by simp [S'])
    refine ⟨v', hv1, hv2, ?_⟩
    rw [List.length_cons, Nat.add_right_comm, iterate_bind_succ_some, hstep, hiter]
    congr 2; funext k
    by_cases hkA : k = kSA redM ansM
    · subst hkA; simp [S']
    · by_cases hk1 : k = k1Red redM ansM
      · subst hk1; simp [S', hkA]
      · simp [S', hkA, hk1]

lemma run_copyToRev (xs : List Alphabet) :
    ∀ (acc : List Alphabet) (v : Compσ redM.tm ansM.tm) (S : CompStk redM ansM),
      S (k1Red redM ansM) = xs.map redM.outputAlphabet.symm →
      S (kRev redM ansM) = acc →
      ∃ v' : Compσ redM.tm ansM.tm,
        v'.1 = v.1 ∧ v'.2.1 = v.2.1 ∧
        (flip bind (TM2.step (compM redM ansM)))^[xs.length + 1]
            (some (⟨some (.inr (.inr .copyToRev)), v, S⟩ : CompCfg redM ansM)) =
          some ⟨some (.inr (.inr .copyToM2)), v',
            Function.update (Function.update S (k1Red redM ansM) []) (kRev redM ansM)
              (xs.reverse ++ acc)⟩ := by
  induction xs with
  | nil =>
    intro acc v S h1 hR
    refine ⟨setSym redM ansM v none, rfl, rfl, ?_⟩
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    simp only [TM2.step, compM, ctrlStmt, TM2.stepAux, h1, List.map_nil, List.head?_nil,
      Option.map_none, getSym, setSym, Option.isSome_none, cond_false, List.tail_nil,
      Option.some.injEq]
    congr 1; funext k
    by_cases hkR : k = kRev redM ansM
    · subst hkR; simp [hR]
    · by_cases hk1 : k = k1Red redM ansM
      · subst hk1; simp [hkR]
      · simp [hkR, hk1]
  | cons x xs ih =>
    intro acc v S h1 hR
    have hne : k1Red redM ansM ≠ kRev redM ansM := by simp
    let S' : CompStk redM ansM := Function.update
      (Function.update S (k1Red redM ansM) (xs.map redM.outputAlphabet.symm))
      (kRev redM ansM) (x :: acc)
    have hstep : TM2.step (compM redM ansM) ⟨some (.inr (.inr .copyToRev)), v, S⟩ =
        some ⟨some (.inr (.inr .copyToRev)), setSym redM ansM v (some x), S'⟩ := by
      simp only [TM2.step, compM, ctrlStmt, TM2.stepAux, h1, List.map_cons, List.head?_cons,
        Option.map_some, Equiv.apply_symm_apply, getSym, setSym, Option.isSome_some, cond_true,
        Option.getD_some, List.tail_cons, Option.some.injEq, S']
      congr 1
      simp [hR]
    obtain ⟨v', hv1, hv2, hiter⟩ := ih (x :: acc) (setSym redM ansM v (some x)) S'
      (by simp [S', hne]) (by simp [S'])
    refine ⟨v', hv1, hv2, ?_⟩
    rw [List.length_cons, Nat.add_right_comm, iterate_bind_succ_some, hstep, hiter]
    congr 2; funext k
    by_cases hkR : k = kRev redM ansM
    · subst hkR; simp [S']
    · by_cases hk1 : k = k1Red redM ansM
      · subst hk1; simp [S', hkR]
      · simp [S', hkR, hk1]

lemma run_copyToM2 (ys : List Alphabet) :
    ∀ (acc : List (ansM.tm.Γ ansM.tm.k₀)) (v : Compσ redM.tm ansM.tm) (S : CompStk redM ansM),
      S (kRev redM ansM) = ys →
      S (k0Ans redM ansM) = acc →
      (flip bind (TM2.step (compM redM ansM)))^[ys.length + 1]
          (some (⟨some (.inr (.inr .copyToM2)), v, S⟩ : CompCfg redM ansM)) =
        some ⟨some (.inr (.inl ansM.tm.main)), (v.1, v.2.1, ctrlInit),
          Function.update (Function.update S (kRev redM ansM) []) (k0Ans redM ansM)
            (ys.reverse.map ansM.inputAlphabet.symm ++ acc)⟩ := by
  induction ys with
  | nil =>
    intro acc v S hR h0
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    simp only [TM2.step, compM, ctrlStmt, TM2.stepAux, hR, List.head?_nil, getSym, setSym,
      Option.isSome_none, cond_false, List.tail_nil, Option.some.injEq]
    congr 1; funext k
    by_cases hk0 : k = k0Ans redM ansM
    · subst hk0; simp [h0]
    · by_cases hkR : k = kRev redM ansM
      · subst hkR; simp [hk0]
      · simp [hk0, hkR]
  | cons y ys ih =>
    intro acc v S hR h0
    have hne : kRev redM ansM ≠ k0Ans redM ansM := by simp
    let S' : CompStk redM ansM :=
      Function.update (Function.update S (kRev redM ansM) ys) (k0Ans redM ansM)
        (ansM.inputAlphabet.symm y :: acc)
    have hstep : TM2.step (compM redM ansM) ⟨some (.inr (.inr .copyToM2)), v, S⟩ =
        some ⟨some (.inr (.inr .copyToM2)), setSym redM ansM v (some y), S'⟩ := by
      simp only [TM2.step, compM, ctrlStmt, TM2.stepAux, hR, List.head?_cons, getSym, setSym,
        Option.isSome_some, cond_true, Option.getD_some, List.tail_cons, Option.some.injEq, S']
      congr 1
      simp [h0]
    have hiter := ih (ansM.inputAlphabet.symm y :: acc) (setSym redM ansM v (some y)) S'
      (by simp [S', hne]) (by simp [S'])
    rw [List.length_cons, Nat.add_right_comm, iterate_bind_succ_some, hstep, hiter]
    congr 2; funext k
    by_cases hk0 : k = k0Ans redM ansM
    · subst hk0; simp [S']
    · by_cases hkR : k = kRev redM ansM
      · subst hkR; simp [S', hk0]
      · simp [S', hk0, hkR]

lemma run_readR (bits : List Bool) (rest : List (ansM.tm.Γ ansM.tm.k₁)) :
    ∀ (acc : List Bool) (v : Compσ redM.tm ansM.tm) (S : CompStk redM ansM),
      S (k1Ans redM ansM) =
        (bits.map .bit).map ansM.outputAlphabet.symm ++ (ansM.outputAlphabet.symm .comma :: rest) →
      S (kSB redM ansM) = acc →
      ∃ v' : Compσ redM.tm ansM.tm,
        v'.1 = v.1 ∧ v'.2.1 = v.2.1 ∧
        (flip bind (TM2.step (compM redM ansM)))^[bits.length + 1]
            (some (⟨some (.inr (.inr .readR)), v, S⟩ : CompCfg redM ansM)) =
          some ⟨some (.inr (.inr .drainM2)), v',
            Function.update (Function.update S (k1Ans redM ansM) rest) (kSB redM ansM)
              (bits.reverse ++ acc)⟩ := by
  induction bits with
  | nil =>
    intro acc v S h1 hB
    refine ⟨setSym redM ansM v (some .comma), rfl, rfl, ?_⟩
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    simp only [TM2.step, compM, ctrlStmt, TM2.stepAux, h1, List.map_nil, List.nil_append,
      List.head?_cons, Option.map_some, Equiv.apply_symm_apply, getSym, setSym, isBitOpt,
      cond_false, List.tail_cons, Option.some.injEq]
    congr 1; funext k
    by_cases hkB : k = kSB redM ansM
    · subst hkB; simp [hB]
    · by_cases hk1 : k = k1Ans redM ansM
      · subst hk1; simp [hkB]
      · simp [hkB, hk1]
  | cons b bs ih =>
    intro acc v S h1 hB
    have hne : k1Ans redM ansM ≠ kSB redM ansM := by simp
    let tail1 := (bs.map .bit).map ansM.outputAlphabet.symm ++
      (ansM.outputAlphabet.symm .comma :: rest)
    let S' : CompStk redM ansM :=
      Function.update (Function.update S (k1Ans redM ansM) tail1) (kSB redM ansM) (b :: acc)
    have hstep : TM2.step (compM redM ansM) ⟨some (.inr (.inr .readR)), v, S⟩ =
        some ⟨some (.inr (.inr .readR)), setSym redM ansM v (some (.bit b)), S'⟩ := by
      simp only [TM2.step, compM, ctrlStmt, TM2.stepAux, h1, List.map_cons, List.cons_append,
        List.head?_cons, Option.map_some, Equiv.apply_symm_apply, getSym, setSym, isBitOpt,
        cond_true, bitOfOpt, List.tail_cons, Option.some.injEq, S', tail1]
      congr 1
      simp [hB]
    obtain ⟨v', hv1, hv2, hiter⟩ := ih (b :: acc) (setSym redM ansM v (some (.bit b))) S'
      (by simp [S', hne, tail1]) (by simp [S'])
    refine ⟨v', hv1, hv2, ?_⟩
    rw [List.length_cons, Nat.add_right_comm, iterate_bind_succ_some, hstep, hiter]
    congr 2; funext k
    by_cases hkB : k = kSB redM ansM
    · subst hkB; simp [S']
    · by_cases hk1 : k = k1Ans redM ansM
      · subst hk1; simp [S', hkB]
      · simp [S', hkB, hk1]

lemma run_drainM2 (rest : List (ansM.tm.Γ ansM.tm.k₁)) :
    ∀ (v : Compσ redM.tm ansM.tm) (S : CompStk redM ansM),
      S (k1Ans redM ansM) = rest →
      (flip bind (TM2.step (compM redM ansM)))^[rest.length + 1]
          (some (⟨some (.inr (.inr .drainM2)), v, S⟩ : CompCfg redM ansM)) =
        some ⟨some (.inr (.inr .cmpLoop)), (v.1, v.2.1, ctrlInit),
          Function.update S (k1Ans redM ansM) []⟩ := by
  induction rest with
  | nil =>
    intro v S h1
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    simp [TM2.step, compM, ctrlStmt, TM2.stepAux, h1, getSym, setSym]
  | cons x xs ih =>
    intro v S h1
    have hstep : TM2.step (compM redM ansM) ⟨some (.inr (.inr .drainM2)), v, S⟩ =
        some ⟨some (.inr (.inr .drainM2)), setSym redM ansM v (some (ansM.outputAlphabet x)),
          Function.update S (k1Ans redM ansM) xs⟩ := by
      simp [TM2.step, compM, ctrlStmt, TM2.stepAux, h1, getSym, setSym]
    rw [List.length_cons, Nat.add_right_comm, iterate_bind_succ_some, hstep]
    rw [ih (setSym redM ansM v (some (ansM.outputAlphabet x)))
      (Function.update S (k1Ans redM ansM) xs) (by simp)]
    simp

lemma run_drainA (u : List Bool) :
    ∀ (v : Compσ redM.tm ansM.tm) (S : CompStk redM ansM),
      S (kSA redM ansM) = u →
      (flip bind (TM2.step (compM redM ansM)))^[u.length + 1]
          (some (⟨some (.inr (.inr .drainA)), v, S⟩ : CompCfg redM ansM)) =
        some ⟨none, hostInit redM ansM, Function.update S (kSA redM ansM) []⟩ := by
  induction u with
  | nil =>
    intro v S hA
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    simp [TM2.step, compM, ctrlStmt, TM2.stepAux, hA, getA, setA]
  | cons a as ih =>
    intro v S hA
    have hstep : TM2.step (compM redM ansM) ⟨some (.inr (.inr .drainA)), v, S⟩ =
        some ⟨some (.inr (.inr .drainA)), setA redM ansM v (some a),
          Function.update S (kSA redM ansM) as⟩ := by
      simp [TM2.step, compM, ctrlStmt, TM2.stepAux, hA, getA, setA]
    rw [List.length_cons, Nat.add_right_comm, iterate_bind_succ_some, hstep]
    rw [ih (setA redM ansM v (some a)) (Function.update S (kSA redM ansM) as) (by simp)]
    simp

lemma run_drainB (u : List Bool) :
    ∀ (v : Compσ redM.tm ansM.tm) (S : CompStk redM ansM),
      S (kSB redM ansM) = u →
      (flip bind (TM2.step (compM redM ansM)))^[u.length + 1]
          (some (⟨some (.inr (.inr .drainB)), v, S⟩ : CompCfg redM ansM)) =
        some ⟨none, hostInit redM ansM, Function.update S (kSB redM ansM) []⟩ := by
  induction u with
  | nil =>
    intro v S hB
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    simp [TM2.step, compM, ctrlStmt, TM2.stepAux, hB, getB, setB]
  | cons b bs ih =>
    intro v S hB
    have hstep : TM2.step (compM redM ansM) ⟨some (.inr (.inr .drainB)), v, S⟩ =
        some ⟨some (.inr (.inr .drainB)), setB redM ansM v (some b),
          Function.update S (kSB redM ansM) bs⟩ := by
      simp [TM2.step, compM, ctrlStmt, TM2.stepAux, hB, getB, setB]
    rw [List.length_cons, Nat.add_right_comm, iterate_bind_succ_some, hstep]
    rw [ih (setB redM ansM v (some b)) (Function.update S (kSB redM ansM) bs) (by simp)]
    simp

lemma run_cmpLoop :
    ∀ (u w : List Bool) (v : Compσ redM.tm ansM.tm) (S : CompStk redM ansM),
      S (kSA redM ansM) = u →
      S (kSB redM ansM) = w →
      (flip bind (TM2.step (compM redM ansM)))^[max u.length w.length + 1]
          (some (⟨some (.inr (.inr .cmpLoop)), v, S⟩ : CompCfg redM ansM)) =
        some ⟨none, hostInit redM ansM,
          Function.update
            (Function.update
              (Function.update S (kSA redM ansM) [])
              (kSB redM ansM) [])
            (kOut redM ansM) (cmpMSB u w (getCmp redM ansM v) :: S (kOut redM ansM))⟩ := by
  have hAB : kSA redM ansM ≠ kSB redM ansM := by simp
  have hAO : kSA redM ansM ≠ kOut redM ansM := by simp
  have hBO : kSB redM ansM ≠ kOut redM ansM := by simp
  intro u
  induction u with
  | nil =>
    intro w v S hA hB
    cases w with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      simp only [TM2.step, compM, ctrlStmt, TM2.stepAux, hA, List.head?_nil, List.tail_nil,
        Function.update_of_ne hAB.symm, hB, getA, getB, setB, getCmp, Option.isSome_none,
        cond_false, cmpMSB, Function.update_of_ne hBO.symm, Function.update_of_ne hAO.symm]
    | cons b bs =>
      let S₁ : CompStk redM ansM := Function.update
        (Function.update (Function.update S (kSA redM ansM) []) (kSB redM ansM) bs)
        (kOut redM ansM) (true :: S (kOut redM ansM))
      have hstep : TM2.step (compM redM ansM) ⟨some (.inr (.inr .cmpLoop)), v, S⟩ =
          some ⟨some (.inr (.inr .drainB)), setB redM ansM (setA redM ansM v none) (some b), S₁⟩ := by
        simp only [TM2.step, compM, ctrlStmt, TM2.stepAux, hA, List.head?_nil, List.tail_nil,
          Function.update_of_ne hAB.symm, hB, List.head?_cons, List.tail_cons, getA, getB,
          setB, Option.isSome_none, Option.isSome_some, cond_false, cond_true,
          Function.update_of_ne hBO.symm, Function.update_of_ne hAO.symm, S₁]
      have hlen : max ([] : List Bool).length (b :: bs).length + 1 = (bs.length + 1) + 1 := by simp
      rw [hlen, iterate_bind_succ_some, hstep]
      rw [run_drainB redM ansM bs _ S₁ (by simp [S₁, hBO])]
      congr 2; funext k
      by_cases hkO : k = kOut redM ansM
      · subst hkO; simp [S₁, cmpMSB, hBO.symm]
      · by_cases hkB : k = kSB redM ansM
        · subst hkB; simp [S₁, hkO]
        · by_cases hkA : k = kSA redM ansM
          · subst hkA; simp [S₁, hkO, hkB]
          · simp [S₁, hkO, hkB, hkA]
  | cons a as ih =>
    intro w v S hA hB
    cases w with
    | nil =>
      let S₁ : CompStk redM ansM := Function.update
        (Function.update (Function.update S (kSA redM ansM) as) (kSB redM ansM) [])
        (kOut redM ansM) (false :: S (kOut redM ansM))
      have hstep : TM2.step (compM redM ansM) ⟨some (.inr (.inr .cmpLoop)), v, S⟩ =
          some ⟨some (.inr (.inr .drainA)), setB redM ansM (setA redM ansM v (some a)) none, S₁⟩ := by
        simp only [TM2.step, compM, ctrlStmt, TM2.stepAux, hA, List.head?_cons, List.tail_cons,
          Function.update_of_ne hAB.symm, hB, List.head?_nil, List.tail_nil, getA, getB,
          setB, Option.isSome_none, Option.isSome_some, cond_false, cond_true,
          Function.update_of_ne hBO.symm, Function.update_of_ne hAO.symm, S₁]
      have hlen : max (a :: as).length ([] : List Bool).length + 1 = (as.length + 1) + 1 := by simp
      rw [hlen, iterate_bind_succ_some, hstep]
      rw [run_drainA redM ansM as _ S₁ (by simp [S₁, hAO, hAB])]
      congr 2; funext k
      by_cases hkO : k = kOut redM ansM
      · subst hkO; simp [S₁, cmpMSB, hAO.symm]
      · by_cases hkB : k = kSB redM ansM
        · subst hkB; simp [S₁, hkO, hAB.symm]
        · by_cases hkA : k = kSA redM ansM
          · subst hkA; simp [S₁, hkO, hkB]
          · simp [S₁, hkO, hkB, hkA]
    | cons b bs =>
      let c' := match getCmp redM ansM v with
        | some r => some r
        | none => if a = b then none else some b
      let v' := setCmp redM ansM (setB redM ansM (setA redM ansM v (some a)) (some b)) c'
      let S₁ : CompStk redM ansM :=
        Function.update (Function.update S (kSA redM ansM) as) (kSB redM ansM) bs
      have hstep : TM2.step (compM redM ansM) ⟨some (.inr (.inr .cmpLoop)), v, S⟩ =
          some ⟨some (.inr (.inr .cmpLoop)), v', S₁⟩ := by
        simp [TM2.step, compM, ctrlStmt, TM2.stepAux, hA, hB,
          getA, getB, setB, getCmp, setCmp, v', c', S₁]
      have hlen : max (a :: as).length (b :: bs).length + 1 = (max as.length bs.length + 1) + 1 := by
        simp only [List.length_cons]
        omega
      rw [hlen, iterate_bind_succ_some, hstep]
      rw [ih bs v' S₁ (by simp [S₁, hAB]) (by simp [S₁])]
      congr 2; funext k
      have hcmp' : getCmp redM ansM v' = c' := rfl
      have hout' : S₁ (kOut redM ansM) = S (kOut redM ansM) := by
        simp [S₁, hAO.symm, hBO.symm]
      by_cases hkO : k = kOut redM ansM
      · subst hkO; simp only [Function.update_self, hcmp', hout', cmpMSB, c']
      · by_cases hkB : k = kSB redM ansM
        · subst hkB; simp [S₁, hkO]
        · by_cases hkA : k = kSA redM ansM
          · subst hkA; simp [S₁, hkO, hkB]
          · simp [S₁, hkO, hkB, hkA]

end ComposedMachine

/-! ### Section 5: Polynomial and quasipolynomial time bounds -/

lemma poly_eval_le (p : Polynomial ℕ) (x : ℕ) :
    p.eval x ≤ (p.sum (fun _ c => c) + 1) * (x + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum]
  calc p.sum (fun e a => a * x ^ e)
      ≤ p.sum (fun _ a => a * (x + 1) ^ p.natDegree) := by
        apply Finset.sum_le_sum
        intro i hi
        have hdeg : i ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
        have hpow : x ^ i ≤ (x + 1) ^ p.natDegree :=
          (Nat.pow_le_pow_left (Nat.le_succ x) i).trans
            (Nat.pow_le_pow_right (Nat.succ_pos x) hdeg)
        exact Nat.mul_le_mul_left _ hpow
    _ = (p.sum (fun _ a => a)) * (x + 1) ^ p.natDegree := by
        simp only [Polynomial.sum, Finset.sum_mul]
    _ ≤ (p.sum (fun _ a => a) + 1) * (x + 1) ^ p.natDegree :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)

lemma const_mul_pow_le_quasipoly (size C₁ K D : ℕ) (hsize : 2 ≤ size) :
    K * (size ^ (C₁ * (Nat.log 2 size + 1))) ^ D ≤
      size ^ ((K + D * C₁) * (Nat.log 2 size + 1)) := by
  have hK1 : K ≤ 2 ^ K := le_of_lt Nat.lt_two_pow_self
  have hK2 : 2 ^ K ≤ size ^ K := Nat.pow_le_pow_left hsize K
  have hK3 : size ^ K ≤ size ^ (K * (Nat.log 2 size + 1)) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right K (Nat.succ_pos _))
  have hK : K ≤ size ^ (K * (Nat.log 2 size + 1)) := hK1.trans (hK2.trans hK3)
  have hpow : (size ^ (C₁ * (Nat.log 2 size + 1))) ^ D =
      size ^ (D * C₁ * (Nat.log 2 size + 1)) := by
    rw [← pow_mul]; congr 1; ring
  calc K * (size ^ (C₁ * (Nat.log 2 size + 1))) ^ D
      ≤ size ^ (K * (Nat.log 2 size + 1)) * size ^ (D * C₁ * (Nat.log 2 size + 1)) := by
        rw [hpow]; exact Nat.mul_le_mul_right _ hK
    _ = size ^ ((K + D * C₁) * (Nat.log 2 size + 1)) := by
        rw [← pow_add]; congr 1; ring

end OpgEdpComp

theorem OMA.solution : OMA.R_opg_approximation_ratio_for_maximum_edge_disjoint_paths_problem_R1.H2 := by
  open OMA.S_opg_approximation_ratio_for_maximum_edge_disjoint_paths_problem Turing OpgEdpComp in
  intro red S redMachine C₁ hC₁ hred answer hpoly
  obtain ⟨ansMachine⟩ := hpoly
  let redM : TM2ComputableAux Alphabet Alphabet := redMachine
  let ansM : TM2ComputableAux Alphabet Alphabet := ansMachine.toTM2ComputableAux
  let M : FinTM2 := compTM redM ansM
  let machine : TM2ComputableAux Alphabet Bool := compAux redM ansM
  let M₁ := maxStepPushes redM.tm
  let M₂ := maxStepPushes ansM.tm
  let p := ansMachine.time
  let A := p.sum (fun _ c => c) + 1
  let d := p.natDegree
  let D := max d 1
  let P := A * (2 + M₁) ^ d
  let K := 1 + 3 * (1 + M₁) + P + 2 * (1 + M₁ + P * M₂) + 4
  let C := K + D * C₁
  refine ⟨machine, C, by omega, fun φ => ?_⟩
  let word := encodeCNF φ
  let size := word.length + 2
  let T₁ := size ^ (C₁ * (Nat.log 2 size + 1))
  let outWord := encodeNat (S φ) ++ encodeInput (red φ)
  let bits₁ := Computability.encodeNat (S φ)
  let in₂ := encodeInput (red φ)
  let R := answer (red φ)
  let out₂ := encodeRouting R
  let bits₂ := Computability.encodeNat R.length
  let rest₂ := R.flatMap (fun r => encodeNat r.1 ++ encodeList encodeNat r.2)
  let b : Bool := decide (S φ < R.length)
  obtain ⟨hred_run⟩ := hred φ
  have hans_run := ansMachine.outputsFun (red φ)
  have hout1_len : outWord.length ≤ word.length + T₁ * M₁ := by
    have h := outputsInTime_length_le hred_run
    simp only [List.length_map] at h
    exact h
  have hout2_len : out₂.length ≤ in₂.length + p.eval in₂.length * M₂ := by
    have h := outputsInTime_length_le hans_run
    simp only [List.length_map] at h
    exact h
  obtain ⟨⟨s1, hs1_eval⟩, hs1_le⟩ := hred_run
  obtain ⟨⟨s2, hs2_eval⟩, hs2_le⟩ := hans_run
  -- Phase 1: simulate `redMachine`
  let c₀ : CompCfg redM ansM := initList M (word.map machine.inputAlphabet.symm)
  have h1_init_stk : ∀ k : redM.tm.K,
      c₀.stk (.inl k) = (initList redM.tm (word.map redM.inputAlphabet.symm)).stk k := by
    intro k
    by_cases hk : k = redM.tm.k₀
    · subst hk
      exact (initList_stk_self (compTM redM ansM) (word.map redM.inputAlphabet.symm)).trans
        (initList_stk_self redM.tm (word.map redM.inputAlphabet.symm)).symm
    · have hne : (Sum.inl k : CompK redM.tm ansM.tm) ≠ Sum.inl redM.tm.k₀ :=
        fun h => hk (Sum.inl.inj h)
      exact (initList_stk_ne (compTM redM ansM) (word.map redM.inputAlphabet.symm) hne).trans
        (initList_stk_ne redM.tm (word.map redM.inputAlphabet.symm) hk).symm
  have h1_other_stk : ∀ k₂ : CompK redM.tm ansM.tm, (∀ k₁, Sum.inl k₁ ≠ k₂) → c₀.stk k₂ = [] := by
    intro k₂ hk₂
    have hne : k₂ ≠ Sum.inl redM.tm.k₀ := Ne.symm (hk₂ redM.tm.k₀)
    exact initList_stk_ne (compTM redM ansM) (word.map redM.inputAlphabet.symm) hne
  obtain ⟨c₁_end, hphase1, hc1_l, hc1_var, hc1_stk, hc1_other⟩ :=
    sim_iterate_tm2
      (Γ₂ := CompΓ redM.tm ansM.tm)
      Sum.inl Sum.inl_injective
      Sum.inl (.inr (.inr .splitS))
      (fun v : Compσ redM.tm ansM.tm => v.1) (fun v s => (s, v.2))
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
      redM.tm.m (compM redM ansM) (fun _ => rfl)
      (hostInit redM ansM) (fun _ => [])
      s1
      (initList redM.tm (word.map redM.inputAlphabet.symm))
      (haltList redM.tm (outWord.map redM.outputAlphabet.symm))
      c₀
      hs1_eval rfl rfl h1_init_stk h1_other_stk
  -- Phase 2a: splitS
  have houtWord_eq : outWord.map redM.outputAlphabet.symm =
      (bits₁.map .bit).map redM.outputAlphabet.symm ++
        (redM.outputAlphabet.symm .comma :: in₂.map redM.outputAlphabet.symm) := by
    simp [outWord, encodeNat, bits₁, in₂]
  have hc1_k1 : c₁_end.stk (k1Red redM ansM) =
      (bits₁.map .bit).map redM.outputAlphabet.symm ++
        (redM.outputAlphabet.symm .comma :: in₂.map redM.outputAlphabet.symm) := by
    rw [hc1_stk redM.tm.k₁, haltList_stk_self, houtWord_eq]
  have hc1_sA : c₁_end.stk (kSA redM ansM) = [] :=
    hc1_other (kSA redM ansM) (fun _ h => by cases h)
  have hc1_cfg : c₁_end = ⟨some (.inr (.inr .splitS)), hostInit redM ansM, c₁_end.stk⟩ := by
    rcases c₁_end with ⟨l, v, stk⟩
    simp only [haltList] at hc1_l hc1_var
    subst hc1_l
    have hv : v = hostInit redM ansM := hc1_var
    subst hv; rfl
  obtain ⟨v2a, hv2a1, hv2a2, hphase2a⟩ :=
    run_splitS redM ansM bits₁ (in₂.map redM.outputAlphabet.symm) [] (hostInit redM ansM)
      c₁_end.stk hc1_k1 hc1_sA
  let S2a : CompStk redM ansM := Function.update (Function.update c₁_end.stk (k1Red redM ansM)
    (in₂.map redM.outputAlphabet.symm)) (kSA redM ansM) (bits₁.reverse ++ [])
  -- Phase 2b: copyToRev
  have hS2a_k1 : S2a (k1Red redM ansM) = in₂.map redM.outputAlphabet.symm := by simp [S2a]
  have hS2a_rev : S2a (kRev redM ansM) = [] := by
    simp [S2a, hc1_other (kRev redM ansM) (fun _ h => by cases h)]
  obtain ⟨v2b, hv2b1, hv2b2, hphase2b⟩ :=
    run_copyToRev redM ansM in₂ [] v2a S2a hS2a_k1 hS2a_rev
  let S2b : CompStk redM ansM := Function.update (Function.update S2a (k1Red redM ansM) [])
    (kRev redM ansM) (in₂.reverse ++ [])
  -- Phase 2c: copyToM2
  have hS2b_rev : S2b (kRev redM ansM) = in₂.reverse := by simp [S2b]
  have hS2b_k0 : S2b (k0Ans redM ansM) = [] := by
    simp [S2b, S2a, hc1_other (k0Ans redM ansM) (fun _ h => by cases h)]
  have hphase2c := run_copyToM2 redM ansM in₂.reverse [] v2b S2b hS2b_rev hS2b_k0
  let S2c : CompStk redM ansM := Function.update (Function.update S2b (kRev redM ansM) [])
    (k0Ans redM ansM) (in₂.reverse.reverse.map ansM.inputAlphabet.symm ++ [])
  have hv2c : (v2b.1, v2b.2.1, ctrlInit) = hostInit redM ansM := by
    rw [hv2b1, hv2b2, hv2a1, hv2a2]
  -- Phase 3: simulate `ansMachine`
  have hS2c_ans : ∀ k : ansM.tm.K,
      S2c (.inr (.inl k)) = (initList ansM.tm (in₂.map ansM.inputAlphabet.symm)).stk k := by
    intro k
    by_cases hk : k = ansM.tm.k₀
    · subst hk
      rw [initList_stk_self]
      simp [S2c]
    · rw [initList_stk_ne _ _ hk]
      have hne0 : (Sum.inr (Sum.inl k) : CompK redM.tm ansM.tm) ≠ k0Ans redM ansM := by
        intro h; exact hk (Sum.inl.inj (Sum.inr.inj h))
      simp [S2c, S2b, S2a, hne0, hc1_other (.inr (.inl k)) (fun _ h => by cases h)]
  obtain ⟨c3_end, hphase3, hc3_l, hc3_var, hc3_stk, hc3_other⟩ :=
    sim_iterate_tm2
      (Γ₂ := CompΓ redM.tm ansM.tm)
      (fun k => .inr (.inl k)) (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
      (fun l => .inr (.inl l)) (.inr (.inr .readR))
      (fun v : Compσ redM.tm ansM.tm => v.2.1) (fun v s => (v.1, s, v.2.2))
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
      ansM.tm.m (compM redM ansM) (fun _ => rfl)
      (hostInit redM ansM) S2c
      s2
      (initList ansM.tm (in₂.map ansM.inputAlphabet.symm))
      (haltList ansM.tm (out₂.map ansM.outputAlphabet.symm))
      ⟨some (.inr (.inl ansM.tm.main)), hostInit redM ansM, S2c⟩
      hs2_eval rfl rfl hS2c_ans (fun _ _ => rfl)
  -- Phase 4a: readR
  have hout2_eq : out₂.map ansM.outputAlphabet.symm =
      (bits₂.map .bit).map ansM.outputAlphabet.symm ++
        (ansM.outputAlphabet.symm .comma :: rest₂.map ansM.outputAlphabet.symm) := by
    simp [out₂, encodeRouting, encodeList, encodeNat, bits₂, rest₂]
  have hc3_k1 : c3_end.stk (k1Ans redM ansM) =
      (bits₂.map .bit).map ansM.outputAlphabet.symm ++
        (ansM.outputAlphabet.symm .comma :: rest₂.map ansM.outputAlphabet.symm) := by
    rw [hc3_stk ansM.tm.k₁, haltList_stk_self, hout2_eq]
  have hc3_sB : c3_end.stk (kSB redM ansM) = [] := by
    rw [hc3_other (kSB redM ansM) (fun _ h => by cases h)]
    simp [S2c, S2b, S2a, hc1_other (kSB redM ansM) (fun _ h => by cases h)]
  have hc3_cfg : c3_end = ⟨some (.inr (.inr .readR)), hostInit redM ansM, c3_end.stk⟩ := by
    rcases c3_end with ⟨l, v, stk⟩
    simp only [haltList] at hc3_l hc3_var
    subst hc3_l
    have hv : v = hostInit redM ansM := hc3_var
    subst hv; rfl
  obtain ⟨v4a, _, _, hphase4a⟩ :=
    run_readR redM ansM bits₂ (rest₂.map ansM.outputAlphabet.symm) [] (hostInit redM ansM)
      c3_end.stk hc3_k1 hc3_sB
  let S4a : CompStk redM ansM := Function.update (Function.update c3_end.stk (k1Ans redM ansM)
    (rest₂.map ansM.outputAlphabet.symm)) (kSB redM ansM) (bits₂.reverse ++ [])
  -- Phase 4b: drainM2
  have hS4a_k1 : S4a (k1Ans redM ansM) = rest₂.map ansM.outputAlphabet.symm := by simp [S4a]
  have hphase4b := run_drainM2 redM ansM (rest₂.map ansM.outputAlphabet.symm) v4a S4a hS4a_k1
  let S4b : CompStk redM ansM := Function.update S4a (k1Ans redM ansM) []
  -- Phase 4c: cmpLoop
  have hS4b_sA : S4b (kSA redM ansM) = bits₁.reverse := by
    simp [S4b, S4a, hc3_other (kSA redM ansM) (fun _ h => by cases h), S2c, S2b, S2a]
  have hS4b_sB : S4b (kSB redM ansM) = bits₂.reverse := by simp [S4b, S4a]
  have hphase4c := run_cmpLoop redM ansM bits₁.reverse bits₂.reverse (v4a.1, v4a.2.1, ctrlInit)
    S4b hS4b_sA hS4b_sB
  -- Final configuration equals `haltList M ([b].map machine.outputAlphabet.symm)`
  have hfinal_cfg :
      (⟨none, hostInit redM ansM,
        Function.update
          (Function.update
            (Function.update S4b (kSA redM ansM) [])
            (kSB redM ansM) [])
          (kOut redM ansM)
          (cmpMSB bits₁.reverse bits₂.reverse (getCmp redM ansM (v4a.1, v4a.2.1, ctrlInit)) ::
            S4b (kOut redM ansM))⟩ : CompCfg redM ansM) =
      haltList M ([b].map machine.outputAlphabet.symm) := by
    have hcmp_val : cmpMSB bits₁.reverse bits₂.reverse
        (getCmp redM ansM (v4a.1, v4a.2.1, ctrlInit)) = b := by
      simpa [bits₁, bits₂, b] using cmpMSB_encodeNat_reverse (S φ) R.length
    have hS4b_out : S4b (kOut redM ansM) = [] := by
      simp [S4b, S4a, hc3_other (kOut redM ansM) (fun _ h => by cases h),
        S2c, S2b, S2a, hc1_other (kOut redM ansM) (fun _ h => by cases h)]
    have h_out_list : [b].map machine.outputAlphabet.symm = [b] := rfl
    rw [hcmp_val, hS4b_out, h_out_list]
    change (⟨none, hostInit redM ansM, _⟩ : CompCfg redM ansM) =
      ⟨none, hostInit redM ansM, (haltList M [b]).stk⟩
    congr 1; funext k
    rcases k with k₁ | (k₂ | aux)
    · rw [haltList_stk_ne M [b] (by simp [M])]
      by_cases hk1 : k₁ = redM.tm.k₁
      · subst hk1
        simp [S4b, S4a, hc3_other (.inl redM.tm.k₁) (fun _ h => by cases h), S2c, S2b]
      · have hne1R : (Sum.inl k₁ : CompK redM.tm ansM.tm) ≠ k1Red redM ansM := by
          intro heq; exact hk1 (Sum.inl.inj heq)
        simp [S4b, S4a, hc3_other (.inl k₁) (fun _ h => by cases h), S2c, S2b, S2a, hne1R,
          hc1_stk k₁, haltList_stk_ne _ _ hk1]
    · rw [haltList_stk_ne M [b] (by simp [M])]
      by_cases hk2 : k₂ = ansM.tm.k₁
      · subst hk2; simp [S4b]
      · have hne1A : (Sum.inr (Sum.inl k₂) : CompK redM.tm ansM.tm) ≠ k1Ans redM ansM := by
          intro heq; exact hk2 (Sum.inl.inj (Sum.inr.inj heq))
        simp [S4b, S4a, hne1A, hc3_stk k₂, haltList_stk_ne _ _ hk2]
    · cases aux
      · rw [haltList_stk_ne M [b] (by simp [M])]; simp
      · rw [haltList_stk_ne M [b] (by simp [M])]; simp
      · rw [haltList_stk_ne M [b] (by simp [M])]
        simp [S4b, S4a, hc3_other (kRev redM ansM) (fun _ h => by cases h), S2c]
      · rw [haltList_stk_self M [b]]; simp
  -- Chain all phases together
  let totalSteps :=
    (max bits₁.reverse.length bits₂.reverse.length + 1) +
    ((rest₂.map ansM.outputAlphabet.symm).length + 1) +
    (bits₂.length + 1) +
    s2 +
    (in₂.reverse.length + 1) +
    (in₂.length + 1) +
    (bits₁.length + 1) +
    s1
  have heval_total :
      (flip bind (TM2.step (compM redM ansM)))^[totalSteps] (some c₀) =
        some (haltList M ([b].map machine.outputAlphabet.symm)) := by
    simp only [totalSteps]
    rw [Function.iterate_add_apply, hphase1, hc1_cfg]
    rw [Function.iterate_add_apply, hphase2a]
    rw [Function.iterate_add_apply, hphase2b]
    rw [Function.iterate_add_apply, hphase2c, hv2c]
    rw [Function.iterate_add_apply, hphase3, hc3_cfg]
    rw [Function.iterate_add_apply, hphase4a]
    rw [Function.iterate_add_apply, hphase4b]
    rw [hphase4c, hfinal_cfg]
    rfl
  -- Time bound
  have hsteps_le : totalSteps ≤ size ^ (C * (Nat.log 2 size + 1)) := by
    have hsize2 : 2 ≤ size := by simp [size]
    have hT1_ge_size : size ≤ T₁ := by
      have hexp : 1 ≤ C₁ * (Nat.log 2 size + 1) := Nat.mul_pos hC₁ (Nat.succ_pos _)
      calc size = size ^ 1 := (pow_one size).symm
        _ ≤ size ^ (C₁ * (Nat.log 2 size + 1)) := Nat.pow_le_pow_right (by omega) hexp
    have hT1_pos : 1 ≤ T₁ := by omega
    have hword_le : word.length ≤ T₁ := by omega
    have hout1_le : outWord.length ≤ (1 + M₁) * T₁ := by
      calc outWord.length ≤ word.length + T₁ * M₁ := hout1_len
        _ ≤ T₁ + T₁ * M₁ := Nat.add_le_add_right hword_le _
        _ = (1 + M₁) * T₁ := by ring
    have hbits1_in2 : bits₁.length + 1 + in₂.length = outWord.length := by
      simp [outWord, encodeNat, bits₁, in₂]; omega
    have hin2_le : in₂.length ≤ (1 + M₁) * T₁ := by omega
    have hin2_succ : in₂.length + 1 ≤ (2 + M₁) * T₁ := by
      calc in₂.length + 1 ≤ (1 + M₁) * T₁ + 1 := Nat.add_le_add_right hin2_le 1
        _ ≤ (1 + M₁) * T₁ + T₁ := Nat.add_le_add_left hT1_pos _
        _ = (2 + M₁) * T₁ := by ring
    have hpoly_le : p.eval in₂.length ≤ P * T₁ ^ D := by
      have h1 := poly_eval_le p in₂.length
      have h2 : (in₂.length + 1) ^ d ≤ ((2 + M₁) * T₁) ^ d := Nat.pow_le_pow_left hin2_succ d
      have h3 : T₁ ^ d ≤ T₁ ^ D := Nat.pow_le_pow_right hT1_pos (le_max_left d 1)
      calc p.eval in₂.length
          ≤ A * (in₂.length + 1) ^ d := h1
        _ ≤ A * ((2 + M₁) * T₁) ^ d := Nat.mul_le_mul_left A h2
        _ = P * T₁ ^ d := by rw [mul_pow]; ring
        _ ≤ P * T₁ ^ D := Nat.mul_le_mul_left P h3
    have hT1_le_pow : T₁ ≤ T₁ ^ D := by
      calc T₁ = T₁ ^ 1 := (pow_one T₁).symm
        _ ≤ T₁ ^ D := Nat.pow_le_pow_right hT1_pos (le_max_right d 1)
    have h1_le_pow : 1 ≤ T₁ ^ D := hT1_pos.trans hT1_le_pow
    have hout2_le : out₂.length ≤ (1 + M₁ + P * M₂) * T₁ ^ D := by
      calc out₂.length
          ≤ in₂.length + p.eval in₂.length * M₂ := hout2_len
        _ ≤ (1 + M₁) * T₁ + (P * T₁ ^ D) * M₂ :=
            Nat.add_le_add hin2_le (Nat.mul_le_mul_right M₂ hpoly_le)
        _ ≤ (1 + M₁) * T₁ ^ D + (P * T₁ ^ D) * M₂ :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hT1_le_pow) _
        _ = (1 + M₁ + P * M₂) * T₁ ^ D := by ring
    have hbits2_rest2 : bits₂.length + 1 + rest₂.length = out₂.length := by
      simp [out₂, encodeRouting, encodeList, encodeNat, bits₂, rest₂]; omega
    have hred_steps : s1 ≤ T₁ := hs1_le
    have hans_steps : s2 ≤ p.eval in₂.length := hs2_le
    have htotal_raw :
        totalSteps ≤ T₁ + 3 * outWord.length + p.eval in₂.length + 2 * out₂.length + 4 := by
      simp only [totalSteps, List.length_reverse, List.length_map]; omega
    have htotal_KT : totalSteps ≤ K * T₁ ^ D := by
      have h3out : 3 * outWord.length ≤ 3 * (1 + M₁) * T₁ ^ D := by
        calc 3 * outWord.length ≤ 3 * ((1 + M₁) * T₁) := Nat.mul_le_mul_left 3 hout1_le
          _ ≤ 3 * ((1 + M₁) * T₁ ^ D) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ hT1_le_pow)
          _ = 3 * (1 + M₁) * T₁ ^ D := by ring
      have h2out2 : 2 * out₂.length ≤ 2 * (1 + M₁ + P * M₂) * T₁ ^ D := by
        calc 2 * out₂.length ≤ 2 * ((1 + M₁ + P * M₂) * T₁ ^ D) :=
              Nat.mul_le_mul_left 2 hout2_le
          _ = 2 * (1 + M₁ + P * M₂) * T₁ ^ D := by ring
      have h4 : 4 ≤ 4 * T₁ ^ D := by omega
      calc totalSteps
          ≤ T₁ + 3 * outWord.length + p.eval in₂.length + 2 * out₂.length + 4 := htotal_raw
        _ ≤ T₁ ^ D + 3 * (1 + M₁) * T₁ ^ D + P * T₁ ^ D + 2 * (1 + M₁ + P * M₂) * T₁ ^ D +
              4 * T₁ ^ D := by omega
        _ = K * T₁ ^ D := by simp only [K]; ring
    exact htotal_KT.trans (const_mul_pow_le_quasipoly size C₁ K D hsize2)
  exact ⟨⟨⟨totalSteps, heval_total⟩, hsteps_le⟩⟩
