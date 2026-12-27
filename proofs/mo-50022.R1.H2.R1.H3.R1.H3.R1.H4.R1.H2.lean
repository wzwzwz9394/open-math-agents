import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H4_R1

-- Step mo-50022.R1.H2.R1.H3.R1.H3.R1.H4.R1.H2: hypothesis H2 of reduction mo-50022.R1.H2.R1.H3.R1.H3.R1.H4.R1

open OMA.S_mo_50022 Polynomial

namespace OMA.Proof_mo_50022_H4_H2

-- ============================================================================
-- Section 0: Mirror definitions matching the private predicates in H2
-- ============================================================================

private def unitSign (x : ℤ) : Prop := x = 1 ∨ x = -1

private def listLeading (a : List ℤ) : ℤ :=
  a.foldr (fun x lead => if lead = 0 then x else lead) 0

private def Eligible (a : List ℤ) : Prop :=
  (unitSign (a.getD 0 0) ∧ unitSign (listLeading a)) ∧
    a.sum ≠ 0 ∧ ¬ a.sum * listLeading a < 0

private def UnitRoot (p : Polynomial ℤ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0

private def AperiodicUnitRoot (p : Polynomial ℤ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0 ∧
    ∀ n : ℕ, 0 < n → z ^ n ≠ 1

private def OffCircleRoot (p : Polynomial ℤ) : Prop :=
  ∃ z : ℂ, ‖z‖ ≠ 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0

private def Annulus (p : Polynomial ℤ) : Prop :=
  ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → 1 / 2 < ‖z‖ ∧ ‖z‖ < 2

-- ============================================================================
-- Section 1: Primrec integer, list, bounded-quantifier, and REPred toolkit
-- ============================================================================

private lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) :=
  OMA.R_mo_50022_R1_H2_R1.primrec_int_add

private lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) :=
  OMA.R_mo_50022_R1_H2_R1.primrec_int_mul

private lemma primrec_int_neg : Primrec (fun x : ℤ => -x) := by
  have h : (fun x : ℤ => -x) = fun x => (-1 : ℤ) * x := by funext x; ring
  rw [h]
  exact primrec_int_mul.comp (Primrec.const (-1)) Primrec.id

private lemma primrec_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (primrec_int_add.comp Primrec.fst (primrec_int_neg.comp Primrec.snd)).of_eq fun p => by
    simp [sub_eq_add_neg]

private lemma primrec_int_lt_zero : PrimrecPred (fun x : ℤ => x < 0) := by
  have h : (fun x : ℤ => x < 0) = fun x => Encodable.encode x % 2 = 1 := by
    funext x
    cases x with
    | ofNat n =>
      change ((n : ℤ) < 0) = (2 * n % 2 = 1)
      apply propext
      constructor
      · intro hlt; exact absurd hlt (not_lt.mpr (Nat.cast_nonneg n))
      · intro hmod; omega
    | negSucc n =>
      change (Int.negSucc n < 0) = ((2 * n + 1) % 2 = 1)
      apply propext
      constructor
      · intro _; omega
      · intro _; exact Int.negSucc_lt_zero n
  rw [h]
  exact Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 1)

private lemma primrecRel_int_lt : PrimrecRel ((· < ·) : ℤ → ℤ → Prop) := by
  have h : (fun p : ℤ × ℤ => p.1 < p.2) = fun p => p.1 - p.2 < 0 := by
    funext p; exact propext sub_neg.symm
  show PrimrecPred (fun p : ℤ × ℤ => p.1 < p.2)
  rw [h]
  exact primrec_int_lt_zero.comp primrec_int_sub

private lemma primrec_int_abs : Primrec (fun x : ℤ => |x|) := by
  have h : (fun x : ℤ => |x|) = fun x => if x < 0 then -x else x := by
    funext x
    by_cases hx : x < 0
    · simp [hx, abs_of_neg hx]
    · simp [hx, abs_of_nonneg (not_lt.mp hx)]
  rw [h]
  exact Primrec.ite primrec_int_lt_zero primrec_int_neg Primrec.id

private lemma primrec_natCast_int : Primrec (fun n : ℕ => (n : ℤ)) := by
  have h : (fun n : ℕ => Encodable.encode (n : ℤ)) = fun n => 2 * n := by
    funext n; rfl
  refine Primrec.encode_iff.mp ?_
  rw [h]
  exact Primrec.nat_mul.comp (Primrec.const 2) Primrec.id

private lemma primrec_int_pow : Primrec₂ (fun (x : ℤ) (n : ℕ) => x ^ n) := by
  have hstep : Primrec₂ (fun (x : ℤ) (p : ℕ × ℤ) => p.2 * x) :=
    primrec_int_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  refine (Primrec.nat_rec (Primrec.const (1 : ℤ)) hstep).of_eq ?_
  intro x n
  change Nat.rec (1 : ℤ) (fun _ acc => acc * x) n = x ^ n
  induction n with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

private lemma primrec_list_getD_int : Primrec₂ (fun (l : List ℤ) (k : ℕ) => l.getD k 0) := by
  have hs : Primrec₂ (fun (_ : List ℤ × ℕ) (x : ℤ) => x) := Primrec.snd
  refine (Primrec.option_casesOn (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const (0 : ℤ)) hs).of_eq ?_
  rintro ⟨l, k⟩
  simp only [List.getD_eq_getElem?_getD]
  cases l[k]? <;> rfl

private lemma primrec_list_length {α : Type} [Primcodable α] : Primrec (@List.length α) := by
  have hstep : Primrec₂ (fun (_ : List α) (p : ℕ × α) => p.1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
  refine (Primrec.list_foldl Primrec.id (Primrec.const 0) hstep).of_eq ?_
  intro l
  have hgen : ∀ (l : List α) (n : ℕ), List.foldl (fun acc _ => acc + 1) n l = n + l.length := by
    intro l
    induction l with
    | nil => intro n; simp
    | cons _ t ih => intro n; simp [ih]; omega
  simpa using hgen l 0

private lemma primrec_list_reverse {α : Type} [Primcodable α] : Primrec (@List.reverse α) := by
  have hstep : Primrec₂ (fun (_ : List α) (p : List α × α) => p.2 :: p.1) :=
    Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  refine (Primrec.list_foldl Primrec.id (Primrec.const ([] : List α)) hstep).of_eq ?_
  intro l
  have hgen : ∀ (l acc : List α), List.foldl (fun s b => b :: s) acc l = l.reverse ++ acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x t ih => intro acc; simp [ih]
  simpa using hgen l []

private lemma primrecPred_forall_lt {α : Type} [Primcodable α]
    {f : α → ℕ} {P : α → ℕ → Prop} [DecidablePred (fun p : α × ℕ => P p.1 p.2)]
    (hf : Primrec f) (hP : PrimrecPred (fun p : α × ℕ => P p.1 p.2)) :
    PrimrecPred (fun a => ∀ k < f a, P a k) := by
  let decP : α × ℕ → Bool := fun p => decide (P p.1 p.2)
  have hdecP : Primrec decP := hP.decide
  let g : α → Bool := fun a =>
    (List.range (f a)).foldl (fun acc k => acc && decP (a, k)) true
  have hg : Primrec g := by
    have hstep : Primrec₂ (fun (a : α) (sb : Bool × ℕ) => sb.1 && decP (a, sb.2)) :=
      Primrec.and.comp (Primrec.fst.comp Primrec.snd)
        (hdecP.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))
    exact Primrec.list_foldl (Primrec.list_range.comp hf) (Primrec.const true) hstep
  have hiff : ∀ a, g a = true ↔ ∀ k < f a, P a k := by
    intro a
    have hfold : ∀ (l : List ℕ) (b : Bool),
        l.foldl (fun acc k => acc && decP (a, k)) b = true ↔
          b = true ∧ ∀ k ∈ l, P a k := by
      intro l
      induction l with
      | nil => intro b; simp
      | cons x t ih =>
        intro b
        rw [List.foldl_cons, ih]
        simp only [Bool.and_eq_true, decP, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
        tauto
    simpa [g, List.mem_range] using hfold (List.range (f a)) true
  exact (Primrec.eq.comp hg (Primrec.const true)).of_eq fun a => hiff a

private lemma rePred_exists_of_primrecPred {α W : Type} [Primcodable α] [Primcodable W]
    {P : α × W → Prop} [DecidablePred P] (hP : PrimrecPred P) :
    REPred (fun a => ∃ w : W, P (a, w)) := by
  let check : α → ℕ → Bool := fun a n =>
    Option.casesOn (Encodable.decode (α := W) n) false (fun w => decide (P (a, w)))
  have hcheck : Primrec₂ check := by
    have hsome : Primrec₂ (fun (p : α × ℕ) (w : W) => decide (P (p.1, w))) :=
      hP.decide.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
    exact Primrec.option_casesOn (Primrec.decode.comp Primrec.snd) (Primrec.const false) hsome
  have hpart : Partrec (fun a => Nat.rfind (↑(check a) : ℕ →. Bool)) :=
    Partrec.rfind hcheck.to_comp.partrec₂
  refine hpart.dom_re.of_eq fun a => ?_
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨n, hn, _⟩
    have htrue : check a n = true := by simpa [PFun.lift] using hn
    dsimp [check] at htrue
    cases hd : Encodable.decode (α := W) n with
    | none => simp [hd] at htrue
    | some w =>
      simp [hd] at htrue
      exact ⟨w, htrue⟩
  · rintro ⟨w, hw⟩
    exact ⟨Encodable.encode w, by simp [PFun.lift, check, Encodable.encodek, hw], fun {_} _ => trivial⟩

private lemma primrecPred_eligible : PrimrecPred Eligible := by
  have hlead : Primrec listLeading := by
    have hstep : Primrec₂ (fun (_ : List ℤ) (p : ℤ × ℤ) => if p.1 = 0 then p.2 else p.1) :=
      Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const (0 : ℤ)))
        (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
    refine (Primrec.list_foldl primrec_list_reverse (Primrec.const (0 : ℤ)) hstep).of_eq ?_
    intro l
    have hgen : ∀ (l : List ℤ) (acc : ℤ),
        l.reverse.foldl (fun lead x => if lead = 0 then x else lead) acc =
          l.foldr (fun x lead => if lead = 0 then x else lead) acc := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons x t ih => intro acc; simp [List.reverse_cons, ih]
    exact hgen l 0
  have hsum : Primrec (fun a : List ℤ => a.sum) :=
    OMA.R_mo_50022_R1_H2_R1.primrec_list_sum primrec_int_add
  have hus : PrimrecPred unitSign :=
    (Primrec.eq.comp Primrec.id (Primrec.const (1 : ℤ))).or
      (Primrec.eq.comp Primrec.id (Primrec.const (-1 : ℤ)))
  have h0 : Primrec (fun a : List ℤ => a.getD 0 0) :=
    primrec_list_getD_int.comp Primrec.id (Primrec.const 0)
  exact ((hus.comp h0).and (hus.comp hlead)).and
    ((Primrec.eq.comp hsum (Primrec.const (0 : ℤ))).not.and
      (primrec_int_lt_zero.comp (primrec_int_mul.comp hsum hlead)).not)

-- ============================================================================
-- Section 2: List ℤ polynomial operations and their specs
-- ============================================================================

private lemma coeff_list (a : List ℤ) (k : ℕ) :
    (polynomialOfCoefficients a).coeff k = a.getD k 0 :=
  OMA.R_mo_50022_R1_H2_R1.coeff_list a k

private lemma poly_eq_iff_list (a b : List ℤ) :
    polynomialOfCoefficients a = polynomialOfCoefficients b ↔
      ∀ k < a.length + b.length, a.getD k 0 = b.getD k 0 := by
  constructor
  · intro h k _
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff k) h
    simpa [coeff_list] using hc
  · intro h
    ext k
    rw [coeff_list, coeff_list]
    by_cases hk : k < a.length + b.length
    · exact h k hk
    · have ha : a.length ≤ k := by omega
      have hb : b.length ≤ k := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none ha, List.getElem?_eq_none hb]

private lemma primrecRel_poly_eq :
    PrimrecRel (fun a b : List ℤ => polynomialOfCoefficients a = polynomialOfCoefficients b) := by
  have h : (fun p : List ℤ × List ℤ => polynomialOfCoefficients p.1 = polynomialOfCoefficients p.2) =
      fun p => ∀ k < p.1.length + p.2.length, p.1.getD k 0 = p.2.getD k 0 := by
    funext p; exact propext (poly_eq_iff_list p.1 p.2)
  show PrimrecPred (fun p : List ℤ × List ℤ =>
    polynomialOfCoefficients p.1 = polynomialOfCoefficients p.2)
  rw [h]
  refine primrecPred_forall_lt
    (Primrec.nat_add.comp (primrec_list_length.comp Primrec.fst)
      (primrec_list_length.comp Primrec.snd)) ?_
  exact Primrec.eq.comp
    (primrec_list_getD_int.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (primrec_list_getD_int.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

private def polyMulCoeff (a b : List ℤ) (k : ℕ) : ℤ :=
  (List.range (k + 1)).foldl (fun acc i => acc + a.getD i 0 * b.getD (k - i) 0) 0

private def polyMul (a b : List ℤ) : List ℤ :=
  (List.range (a.length + b.length)).map (polyMulCoeff a b)

private lemma primrec_polyMul : Primrec₂ polyMul := by
  have hcoeff : Primrec₂ (fun (ab : List ℤ × List ℤ) (k : ℕ) => polyMulCoeff ab.1 ab.2 k) := by
    have hstep : Primrec₂ (fun (p : (List ℤ × List ℤ) × ℕ) (si : ℤ × ℕ) =>
        si.1 + p.1.1.getD si.2 0 * p.1.2.getD (p.2 - si.2) 0) := by
      have ha : Primrec (fun q : ((List ℤ × List ℤ) × ℕ) × (ℤ × ℕ) =>
          q.1.1.1.getD q.2.2 0) :=
        primrec_list_getD_int.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd)
      have hb : Primrec (fun q : ((List ℤ × List ℤ) × ℕ) × (ℤ × ℕ) =>
          q.1.1.2.getD (q.1.2 - q.2.2) 0) :=
        primrec_list_getD_int.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      exact primrec_int_add.comp (Primrec.fst.comp Primrec.snd) (primrec_int_mul.comp ha hb)
    exact Primrec.list_foldl
      (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
      (Primrec.const (0 : ℤ)) hstep
  unfold polyMul
  exact Primrec.list_map
    (Primrec.list_range.comp
      (Primrec.nat_add.comp (primrec_list_length.comp Primrec.fst)
        (primrec_list_length.comp Primrec.snd)))
    hcoeff

private lemma polyMulCoeff_eq_sum (a b : List ℤ) (k : ℕ) :
    polyMulCoeff a b k =
      ∑ i ∈ Finset.range (k + 1), a.getD i 0 * b.getD (k - i) 0 := by
  unfold polyMulCoeff
  have hgen : ∀ (n : ℕ) (acc : ℤ),
      (List.range n).foldl (fun s i => s + a.getD i 0 * b.getD (k - i) 0) acc =
        acc + ∑ i ∈ Finset.range n, a.getD i 0 * b.getD (k - i) 0 := by
    intro n
    induction n with
    | zero => intro acc; simp
    | succ m ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih, Finset.sum_range_succ]
      ring
  simpa using hgen (k + 1) 0

private lemma poly_polyMul (a b : List ℤ) :
    polynomialOfCoefficients (polyMul a b) =
      polynomialOfCoefficients a * polynomialOfCoefficients b := by
  ext k
  rw [coeff_list, Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    (polynomialOfCoefficients a).coeff i * (polynomialOfCoefficients b).coeff j)]
  simp only [coeff_list]
  by_cases hk : k < a.length + b.length
  · simp [polyMul, List.getD_eq_getElem?_getD, hk, polyMulCoeff_eq_sum]
  · have hlen : (polyMul a b).length ≤ k := by simp [polyMul]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hia : a.length ≤ i
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hia]
    · have hib : b.length ≤ k - i := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hib]

private def xPowSubOne (k : ℕ) : List ℤ :=
  (List.range (k + 1)).map (fun i => if i = k then (1 : ℤ) else if i = 0 then -1 else 0)

private def xPowSubOnePow (k m : ℕ) : List ℤ :=
  Nat.rec [(1 : ℤ)] (fun _ acc => polyMul acc (xPowSubOne k)) m

private lemma primrec_xPowSubOne : Primrec xPowSubOne := by
  unfold xPowSubOne
  have hf : Primrec₂ (fun (k i : ℕ) => if i = k then (1 : ℤ) else if i = 0 then -1 else 0) :=
    Primrec.ite (Primrec.eq.comp Primrec.snd Primrec.fst) (Primrec.const (1 : ℤ))
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
        (Primrec.const (-1 : ℤ)) (Primrec.const (0 : ℤ)))
  exact Primrec.list_map (Primrec.list_range.comp Primrec.succ) hf

private lemma primrec_xPowSubOnePow : Primrec₂ xPowSubOnePow := by
  unfold xPowSubOnePow
  have hstep : Primrec₂ (fun (k : ℕ) (p : ℕ × List ℤ) => polyMul p.2 (xPowSubOne k)) :=
    primrec_polyMul.comp (Primrec.snd.comp Primrec.snd) (primrec_xPowSubOne.comp Primrec.fst)
  exact Primrec.nat_rec (Primrec.const [(1 : ℤ)]) hstep

private lemma poly_xPowSubOne {k : ℕ} (hk : 0 < k) :
    polynomialOfCoefficients (xPowSubOne k) = (X : Polynomial ℤ) ^ k - 1 := by
  ext i
  rw [coeff_list, coeff_sub, coeff_X_pow, coeff_one]
  by_cases hi : i < k + 1
  · simp only [xPowSubOne, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some]
    by_cases hik : i = k
    · subst hik
      have h0 : i ≠ 0 := by omega
      simp [h0]
    · by_cases hi0 : i = 0
      · subst hi0; simp [hik]
      · simp [hik, hi0]
  · have hlen : (xPowSubOne k).length ≤ i := by simp [xPowSubOne]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
    have h1 : i ≠ k := by omega
    have h2 : i ≠ 0 := by omega
    simp [h1, h2]

private lemma poly_xPowSubOnePow {k : ℕ} (hk : 0 < k) (m : ℕ) :
    polynomialOfCoefficients (xPowSubOnePow k m) = ((X : Polynomial ℤ) ^ k - 1) ^ m := by
  induction m with
  | zero =>
    simp [xPowSubOnePow, polynomialOfCoefficients]
  | succ m ih =>
    change polynomialOfCoefficients (polyMul (xPowSubOnePow k m) (xPowSubOne k)) = _
    rw [poly_polyMul, ih, poly_xPowSubOne hk, pow_succ]

private lemma poly_of_list_exists (p : Polynomial ℤ) :
    ∃ a : List ℤ, polynomialOfCoefficients a = p := by
  refine ⟨(List.range (p.natDegree + 1)).map p.coeff, ?_⟩
  ext k
  rw [coeff_list]
  by_cases hk : k < p.natDegree + 1
  · simp [List.getD_eq_getElem?_getD, hk]
  · have hlen : ((List.range (p.natDegree + 1)).map p.coeff).length ≤ k := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by omega)).symm

private lemma poly_cons_eval (c : ℤ) (t : List ℤ) (z : ℂ) :
    (polynomialOfCoefficients (c :: t)).eval₂ (Int.castRingHom ℂ) z =
      (c : ℂ) + z * (polynomialOfCoefficients t).eval₂ (Int.castRingHom ℂ) z := by
  change (C c + X * polynomialOfCoefficients t).eval₂ (Int.castRingHom ℂ) z = _
  simp only [eval₂_add, eval₂_C, eval₂_mul, eval₂_X, Int.coe_castRingHom]

private lemma poly_reverse_eval {a : List ℤ} (ha : a ≠ []) {z : ℂ} (hz : z ≠ 0) :
    (polynomialOfCoefficients a.reverse).eval₂ (Int.castRingHom ℂ) z =
      z ^ (a.length - 1) * (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) z⁻¹ := by
  induction a with
  | nil => exact (ha rfl).elim
  | cons c t ih =>
    cases t with
    | nil =>
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.length_singleton,
        Nat.sub_self, pow_zero, one_mul, poly_cons_eval]
      simp [polynomialOfCoefficients]
    | cons d r =>
      have hne : d :: r ≠ [] := List.cons_ne_nil _ _
      have hih := ih hne
      have hrev : (c :: d :: r).reverse = (d :: r).reverse ++ [c] := by simp
      have happ : ∀ (l : List ℤ) (x : ℤ),
          (polynomialOfCoefficients (l ++ [x])).eval₂ (Int.castRingHom ℂ) z =
            (polynomialOfCoefficients l).eval₂ (Int.castRingHom ℂ) z +
              (x : ℂ) * z ^ l.length := by
        intro l x
        induction l with
        | nil =>
          simp only [List.nil_append, List.length_nil, pow_zero, mul_one, poly_cons_eval]
          simp [polynomialOfCoefficients]
        | cons u v ihv =>
          rw [List.cons_append, poly_cons_eval, poly_cons_eval, ihv, List.length_cons, pow_succ']
          ring
      rw [hrev, happ, hih, poly_cons_eval c (d :: r), poly_cons_eval d r]
      simp only [List.length_reverse, List.length_cons, Nat.add_sub_cancel]
      have hpow : z ^ (r.length + 1) * z⁻¹ = z ^ r.length := by
        rw [pow_succ, mul_assoc, mul_inv_cancel₀ hz, mul_one]
      rw [mul_add (z ^ (r.length + 1)), ← mul_assoc (z ^ (r.length + 1)) z⁻¹, hpow]
      ring

private def polyEvalHomStep (u v D : ℤ) (st : (ℤ × ℤ) × ℤ) (c : ℤ) : (ℤ × ℤ) × ℤ :=
  ((st.1.1 * u - st.1.2 * v + c * st.2, st.1.1 * v + st.1.2 * u), st.2 * D)

private def polyEvalHom (a : List ℤ) (u v D : ℤ) : ℤ × ℤ :=
  (a.reverse.foldl (polyEvalHomStep u v D) ((0, 0), 1)).1

private lemma primrec_polyEvalHom :
    Primrec (fun p : List ℤ × (ℤ × ℤ × ℤ) => polyEvalHom p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold polyEvalHom polyEvalHomStep
  refine Primrec.fst.comp ?_
  have hstep : Primrec₂ (fun (p : List ℤ × (ℤ × ℤ × ℤ)) (q : ((ℤ × ℤ) × ℤ) × ℤ) =>
      ((q.1.1.1 * p.2.1 - q.1.1.2 * p.2.2.1 + q.2 * q.1.2,
        q.1.1.1 * p.2.2.1 + q.1.1.2 * p.2.1), q.1.2 * p.2.2.2)) := by
    have hu : Primrec (fun x : (List ℤ × (ℤ × ℤ × ℤ)) × (((ℤ × ℤ) × ℤ) × ℤ) => x.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hv : Primrec (fun x : (List ℤ × (ℤ × ℤ × ℤ)) × (((ℤ × ℤ) × ℤ) × ℤ) => x.1.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hD : Primrec (fun x : (List ℤ × (ℤ × ℤ × ℤ)) × (((ℤ × ℤ) × ℤ) × ℤ) => x.1.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hre : Primrec (fun x : (List ℤ × (ℤ × ℤ × ℤ)) × (((ℤ × ℤ) × ℤ) × ℤ) => x.2.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    have him : Primrec (fun x : (List ℤ × (ℤ × ℤ × ℤ)) × (((ℤ × ℤ) × ℤ) × ℤ) => x.2.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    have hdp : Primrec (fun x : (List ℤ × (ℤ × ℤ × ℤ)) × (((ℤ × ℤ) × ℤ) × ℤ) => x.2.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hc : Primrec (fun x : (List ℤ × (ℤ × ℤ × ℤ)) × (((ℤ × ℤ) × ℤ) × ℤ) => x.2.2) :=
      Primrec.snd.comp Primrec.snd
    exact Primrec.pair
      (Primrec.pair
        (primrec_int_add.comp
          (primrec_int_sub.comp (primrec_int_mul.comp hre hu) (primrec_int_mul.comp him hv))
          (primrec_int_mul.comp hc hdp))
        (primrec_int_add.comp (primrec_int_mul.comp hre hv) (primrec_int_mul.comp him hu)))
      (primrec_int_mul.comp hdp hD)
  exact Primrec.list_foldl (primrec_list_reverse.comp Primrec.fst)
    (Primrec.const (((0 : ℤ), (0 : ℤ)), (1 : ℤ))) hstep

private lemma polyEvalHom_spec (a : List ℤ) (u v D : ℤ) (hD : D ≠ 0) :
    let res := polyEvalHom a u v D
    ((res.1 : ℂ) + (res.2 : ℂ) * Complex.I) =
      (D : ℂ) ^ (a.length - 1) *
        (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ)
          (((u : ℂ) + (v : ℂ) * Complex.I) / (D : ℂ)) := by
  let z : ℂ := ((u : ℂ) + (v : ℂ) * Complex.I) / (D : ℂ)
  have hDC : (D : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hD
  have hzD : (u : ℂ) + (v : ℂ) * Complex.I = z * (D : ℂ) := by
    dsimp [z]; field_simp [hDC]
  have hstep : ∀ l : List ℤ,
      let st := l.reverse.foldl (polyEvalHomStep u v D) ((0, 0), 1)
      st.2 = D ^ l.length ∧
      ((st.1.1 : ℂ) + (st.1.2 : ℂ) * Complex.I) =
        (D : ℂ) ^ (l.length - 1) * (polynomialOfCoefficients l).eval₂ (Int.castRingHom ℂ) z := by
    intro l
    induction l with
    | nil =>
      simp [polynomialOfCoefficients]
    | cons c t ih =>
      dsimp only
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := t.reverse.foldl (polyEvalHomStep u v D) ((0, 0), 1)
      rcases ih with ⟨hdp, hval⟩
      refine ⟨by simp [polyEvalHomStep, hdp, pow_succ], ?_⟩
      simp only [polyEvalHomStep, Int.cast_add, Int.cast_sub, Int.cast_mul, hdp, Int.cast_pow,
        poly_cons_eval, List.length_cons, Nat.add_sub_cancel]
      have halg :
          ((prev.1.1 : ℂ) * (u : ℂ) - (prev.1.2 : ℂ) * (v : ℂ) + (c : ℂ) * (D : ℂ) ^ t.length) +
          ((prev.1.1 : ℂ) * (v : ℂ) + (prev.1.2 : ℂ) * (u : ℂ)) * Complex.I =
          ((prev.1.1 : ℂ) + (prev.1.2 : ℂ) * Complex.I) * ((u : ℂ) + (v : ℂ) * Complex.I) +
            (c : ℂ) * (D : ℂ) ^ t.length := by
        ring_nf; simp [Complex.I_sq]; ring
      rw [halg, hval, hzD]
      cases t with
      | nil =>
        simp [polynomialOfCoefficients]
      | cons d r =>
        simp only [List.length_cons, Nat.add_sub_cancel]
        rw [show (D : ℂ) ^ (r.length + 1) = (D : ℂ) ^ r.length * (D : ℂ) by rw [pow_succ]]
        ring
  exact (hstep a).2

private lemma polyEvalHom_normSq (a : List ℤ) (u v D : ℤ) (hD : D ≠ 0) :
    let res := polyEvalHom a u v D
    ((res.1 ^ 2 + res.2 ^ 2 : ℤ) : ℝ) =
      ((D : ℝ) ^ (a.length - 1) *
        ‖(polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ)
          (((u : ℂ) + (v : ℂ) * Complex.I) / (D : ℂ))‖) ^ 2 := by
  have hspec := polyEvalHom_spec a u v D hD
  dsimp only at hspec ⊢
  have hn := congrArg (fun w : ℂ => ‖w‖ ^ 2) hspec
  have hlhs : ‖((polyEvalHom a u v D).1 : ℂ) + ((polyEvalHom a u v D).2 : ℂ) * Complex.I‖ ^ 2 =
      (((polyEvalHom a u v D).1 ^ 2 + (polyEvalHom a u v D).2 ^ 2 : ℤ) : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  rw [hlhs, norm_mul, norm_pow, Complex.norm_intCast, mul_pow, pow_right_comm, sq_abs] at hn
  rw [hn]
  ring

private def polyLip (a : List ℤ) : ℤ :=
  (List.range a.length).foldl (fun (acc : ℤ) (j : ℕ) => acc + (j : ℤ) * |a.getD j 0|) 0

private lemma primrec_polyLip : Primrec polyLip := by
  unfold polyLip
  have hstep : Primrec₂ (fun (a : List ℤ) (p : ℤ × ℕ) => p.1 + (p.2 : ℤ) * |a.getD p.2 0|) :=
    primrec_int_add.comp (Primrec.fst.comp Primrec.snd)
      (primrec_int_mul.comp (primrec_natCast_int.comp (Primrec.snd.comp Primrec.snd))
        (primrec_int_abs.comp (primrec_list_getD_int.comp Primrec.fst (Primrec.snd.comp Primrec.snd))))
  exact Primrec.list_foldl (Primrec.list_range.comp primrec_list_length) (Primrec.const (0 : ℤ)) hstep

private lemma polyLip_eq_sum (a : List ℤ) :
    polyLip a = ∑ j ∈ Finset.range a.length, (j : ℤ) * |a.getD j 0| := by
  unfold polyLip
  have hgen : ∀ (n : ℕ) (acc : ℤ),
      (List.range n).foldl (fun (s : ℤ) (j : ℕ) => s + (j : ℤ) * |a.getD j 0|) acc =
        acc + ∑ j ∈ Finset.range n, (j : ℤ) * |a.getD j 0| := by
    intro n
    induction n with
    | zero => intro acc; simp
    | succ m ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih, Finset.sum_range_succ]
      ring
  simpa using hgen a.length 0

private lemma polyLip_nonneg (a : List ℤ) : 0 ≤ polyLip a := by
  rw [polyLip_eq_sum]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg j) (abs_nonneg _)

private lemma norm_pow_sub_pow_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (j : ℕ) :
    ‖z ^ j - w ^ j‖ ≤ (j : ℝ) * ‖z - w‖ := by
  induction j with
  | zero => simp
  | succ k ih =>
    have heq : z ^ (k + 1) - w ^ (k + 1) = z ^ k * (z - w) + (z ^ k - w ^ k) * w := by ring
    rw [heq]
    calc ‖z ^ k * (z - w) + (z ^ k - w ^ k) * w‖
        ≤ ‖z ^ k * (z - w)‖ + ‖(z ^ k - w ^ k) * w‖ := norm_add_le _ _
      _ = ‖z‖ ^ k * ‖z - w‖ + ‖z ^ k - w ^ k‖ * ‖w‖ := by simp [norm_pow]
      _ ≤ 1 ^ k * ‖z - w‖ + ((k : ℝ) * ‖z - w‖) * 1 := by
          gcongr
      _ = ((k + 1 : ℕ) : ℝ) * ‖z - w‖ := by push_cast; ring

private lemma norm_eval_sub_le (a : List ℤ) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖(polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) z -
      (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) w‖ ≤
      (polyLip a : ℝ) * ‖z - w‖ := by
  have heval : ∀ x : ℂ,
      (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) x =
        ∑ j ∈ Finset.range a.length, (a.getD j 0 : ℂ) * x ^ j := by
    intro x
    by_cases h0 : polynomialOfCoefficients a = 0
    · rw [h0, Polynomial.eval₂_zero]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have hc := coeff_list a j
      rw [h0, Polynomial.coeff_zero] at hc
      rw [← hc]; simp
    · rw [Polynomial.eval₂_eq_sum_range' (n := a.length)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [coeff_list]; simp
      · by_contra hge
        have hc := coeff_list a (polynomialOfCoefficients a).natDegree
        have hnone : a.getD (polynomialOfCoefficients a).natDegree 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hge)]
        rw [hnone] at hc
        exact Polynomial.leadingCoeff_ne_zero.mpr h0 hc
  rw [heval z, heval w, ← Finset.sum_sub_distrib]
  calc ‖∑ j ∈ Finset.range a.length, ((a.getD j 0 : ℂ) * z ^ j - (a.getD j 0 : ℂ) * w ^ j)‖
      ≤ ∑ j ∈ Finset.range a.length, ‖(a.getD j 0 : ℂ) * (z ^ j - w ^ j)‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun j _ => by ring_nf
    _ ≤ ∑ j ∈ Finset.range a.length, |(a.getD j 0 : ℝ)| * ((j : ℝ) * ‖z - w‖) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_intCast]
        exact mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le hz hw j) (abs_nonneg _)
    _ = (polyLip a : ℝ) * ‖z - w‖ := by
        rw [polyLip_eq_sum]
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring

-- ============================================================================
-- Section 3: Rational stereographic circle approximation and CheckNoUnitRoot
-- ============================================================================

private noncomputable def stereoPt (t : ℝ) : ℂ :=
  (((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) / ((1 + t ^ 2 : ℝ) : ℂ)

private lemma stereoPt_eq_cayley (t : ℝ) :
    stereoPt t = ((1 : ℂ) + (t : ℂ) * Complex.I) / ((1 : ℂ) - (t : ℂ) * Complex.I) := by
  unfold stereoPt
  have h1 : ((1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 1 + t ^ 2 by positivity).ne'
  have ht0 : (1 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [div_eq_div_iff h1 ht0]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma stereoPt_lipschitz (t s : ℝ) :
    ‖stereoPt t - stereoPt s‖ ≤ 2 * |t - s| := by
  have ht0 : (1 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hs0 : (1 : ℂ) - (s : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hdiff : stereoPt t - stereoPt s =
      (2 * ((t - s : ℝ) : ℂ) * Complex.I) /
        (((1 : ℂ) - (t : ℂ) * Complex.I) * ((1 : ℂ) - (s : ℂ) * Complex.I)) := by
    rw [stereoPt_eq_cayley t, stereoPt_eq_cayley s, div_sub_div _ _ ht0 hs0]
    congr 1
    push_cast
    ring
  rw [hdiff, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have hge1 : ∀ x : ℝ, 1 ≤ ‖(1 : ℂ) - (x : ℂ) * Complex.I‖ := by
    intro x
    have hsq : 1 ≤ ‖(1 : ℂ) - (x : ℂ) * Complex.I‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      nlinarith [sq_nonneg x]
    nlinarith [norm_nonneg ((1 : ℂ) - (x : ℂ) * Complex.I)]
  have hden : 1 ≤ ‖(1 : ℂ) - (t : ℂ) * Complex.I‖ * ‖(1 : ℂ) - (s : ℂ) * Complex.I‖ := by
    nlinarith [hge1 t, hge1 s]
  exact div_le_self (by positivity) hden

private lemma norm_stereo_sample (sig : ℤ) (hsig : sig = 1 ∨ sig = -1) (M : ℕ) (hM : 1 ≤ M) (s : ℤ) :
    ‖(((sig * ((M : ℤ) ^ 2 - s ^ 2) : ℤ) : ℂ) +
      ((sig * (2 * (M : ℤ) * s) : ℤ) : ℂ) * Complex.I) /
      (((M : ℤ) ^ 2 + s ^ 2 : ℤ) : ℂ)‖ = 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hDpos : (0 : ℝ) < (((M : ℤ) ^ 2 + s ^ 2 : ℤ) : ℝ) := by push_cast; positivity
  have hsig2 : (sig : ℝ) ^ 2 = 1 := by rcases hsig with rfl | rfl <;> norm_num
  have hnum : ‖(((sig * ((M : ℤ) ^ 2 - s ^ 2) : ℤ) : ℂ) +
      ((sig * (2 * (M : ℤ) * s) : ℤ) : ℂ) * Complex.I)‖ ^ 2 =
      ((((M : ℤ) ^ 2 + s ^ 2 : ℤ) : ℝ)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.intCast_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.intCast_im, Complex.I_im, mul_one, sub_zero,
      add_zero, Complex.add_im, Complex.mul_im, zero_add]
    push_cast
    nlinarith [hsig2]
  have hnn : ‖(((sig * ((M : ℤ) ^ 2 - s ^ 2) : ℤ) : ℂ) +
      ((sig * (2 * (M : ℤ) * s) : ℤ) : ℂ) * Complex.I)‖ = (((M : ℤ) ^ 2 + s ^ 2 : ℤ) : ℝ) := by
    nlinarith [norm_nonneg (((sig * ((M : ℤ) ^ 2 - s ^ 2) : ℤ) : ℂ) +
      ((sig * (2 * (M : ℤ) * s) : ℤ) : ℂ) * Complex.I)]
  rw [norm_div, hnn, Complex.norm_intCast, abs_of_pos hDpos, div_self hDpos.ne']

private lemma exists_stereo_sample {z : ℂ} (hz : ‖z‖ = 1) {M : ℕ} (hM : 1 ≤ M) :
    ∃ (sgn : Bool) (k : ℕ), k < 2 * M + 1 ∧
      let s : ℤ := (k : ℤ) - (M : ℤ)
      let D : ℤ := (M : ℤ) ^ 2 + s ^ 2
      let sig : ℤ := if sgn then 1 else -1
      let u : ℤ := sig * ((M : ℤ) ^ 2 - s ^ 2)
      let v : ℤ := sig * (2 * (M : ℤ) * s)
      ‖z - ((u : ℂ) + (v : ℂ) * Complex.I) / (D : ℂ)‖ ≤ 2 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hcore : ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ w.re →
      ∃ k : ℕ, k < 2 * M + 1 ∧
        let s : ℤ := (k : ℤ) - (M : ℤ)
        let D : ℤ := (M : ℤ) ^ 2 + s ^ 2
        ‖w - ((((M : ℤ) ^ 2 - s ^ 2 : ℤ) : ℂ) + ((2 * (M : ℤ) * s : ℤ) : ℂ) * Complex.I) / (D : ℂ)‖ ≤
          2 / (M : ℝ) := by
    intro w hw hre
    have hnormSq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq w
      rw [hw, one_pow, Complex.normSq_apply] at this
      linarith
    have h1re : 0 < 1 + w.re := by linarith
    set t : ℝ := w.im / (1 + w.re)
    have ht_le : |t| ≤ 1 := by
      dsimp [t]
      rw [abs_div, abs_of_pos h1re, div_le_one h1re, abs_le]
      constructor <;> nlinarith
    have hw_eq : w = stereoPt t := by
      unfold stereoPt
      have ht2 : 1 + t ^ 2 = 2 / (1 + w.re) := by
        dsimp [t]; field_simp [h1re.ne']; nlinarith
      have hre_eq : (1 - t ^ 2) / (1 + t ^ 2) = w.re := by
        rw [ht2]; dsimp [t]; field_simp [h1re.ne']; nlinarith
      have him_eq : (2 * t) / (1 + t ^ 2) = w.im := by
        rw [ht2]; dsimp [t]; field_simp [h1re.ne']
      have hdiv_re : ((((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) / ((1 + t ^ 2 : ℝ) : ℂ)).re =
          (1 - t ^ 2) / (1 + t ^ 2) := by
        rw [Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have hdiv_im : ((((1 - t ^ 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) / ((1 + t ^ 2 : ℝ) : ℂ)).im =
          (2 * t) / (1 + t ^ 2) := by
        rw [Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      apply Complex.ext
      · rw [hdiv_re, hre_eq]
      · rw [hdiv_im, him_eq]
    let k : ℕ := min (2 * M) (Nat.floor ((t + 1) * (M : ℝ)))
    have hk_lt : k < 2 * M + 1 := Nat.lt_succ_of_le (min_le_left _ _)
    have hts : |t - (((k : ℤ) - (M : ℤ) : ℤ) : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
      have ht0 : 0 ≤ (t + 1) * (M : ℝ) := by
        have := (abs_le.mp ht_le).1
        nlinarith
      have ht2M : (t + 1) * (M : ℝ) ≤ (2 * M : ℕ) := by
        have := (abs_le.mp ht_le).2
        push_cast; nlinarith
      by_cases hfl : Nat.floor ((t + 1) * (M : ℝ)) ≤ 2 * M
      · have hk_eq : k = Nat.floor ((t + 1) * (M : ℝ)) := min_eq_right hfl
        have hlo : (k : ℝ) ≤ (t + 1) * (M : ℝ) := hk_eq ▸ Nat.floor_le ht0
        have hhi : (t + 1) * (M : ℝ) < (k : ℝ) + 1 := hk_eq ▸ Nat.lt_floor_add_one _
        rw [abs_le]
        have hsub : t - (((k : ℤ) - (M : ℤ) : ℤ) : ℝ) / (M : ℝ) =
            ((t + 1) * (M : ℝ) - (k : ℝ)) / (M : ℝ) := by
          push_cast; field_simp [hMpos.ne']; ring
        rw [hsub]
        constructor
        · rw [← neg_div, div_le_div_iff_of_pos_right hMpos]; linarith
        · rw [div_le_div_iff_of_pos_right hMpos]; linarith
      · have hgt : (2 * M : ℕ) < Nat.floor ((t + 1) * (M : ℝ)) := not_le.mp hfl
        have hge : ((2 * M : ℕ) : ℝ) + 1 ≤ (t + 1) * (M : ℝ) := by
          have := Nat.floor_le ht0
          have : ((2 * M : ℕ) : ℝ) + 1 ≤ (Nat.floor ((t + 1) * (M : ℝ)) : ℝ) := by
            exact_mod_cast hgt
          linarith
        linarith
    refine ⟨k, hk_lt, ?_⟩
    dsimp only
    set s : ℤ := (k : ℤ) - (M : ℤ)
    have hstereo_eq : stereoPt ((s : ℝ) / (M : ℝ)) =
        ((((M : ℤ) ^ 2 - s ^ 2 : ℤ) : ℂ) + ((2 * (M : ℤ) * s : ℤ) : ℂ) * Complex.I) /
          (((M : ℤ) ^ 2 + s ^ 2 : ℤ) : ℂ) := by
      unfold stereoPt
      have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
      have hD1 : (1 : ℂ) + ((s : ℝ) / (M : ℝ) : ℂ) ^ 2 ≠ 0 := by
        have : (0 : ℝ) < 1 + ((s : ℝ) / (M : ℝ)) ^ 2 := by positivity
        exact_mod_cast this.ne'
      have hD2 : (((M : ℤ) ^ 2 + s ^ 2 : ℤ) : ℂ) ≠ 0 := by
        have : (0 : ℝ) < ((M : ℤ) ^ 2 + s ^ 2 : ℤ) := by push_cast; positivity
        exact_mod_cast this.ne'
      push_cast
      field_simp [hMC, hD1, hD2]
    rw [hw_eq, ← hstereo_eq]
    calc ‖stereoPt t - stereoPt ((s : ℝ) / (M : ℝ))‖
        ≤ 2 * |t - (s : ℝ) / (M : ℝ)| := stereoPt_lipschitz _ _
      _ ≤ 2 * (1 / (M : ℝ)) := by gcongr
      _ = 2 / (M : ℝ) := by ring
  by_cases hre : 0 ≤ z.re
  · obtain ⟨k, hk, hle⟩ := hcore z hz hre
    exact ⟨true, k, hk, by simpa using hle⟩
  · obtain ⟨k, hk, hle⟩ := hcore (-z) (by simpa using hz) (by simp; linarith)
    refine ⟨false, k, hk, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hneg : z - (((-1 : ℤ) * ((M : ℤ) ^ 2 - ((k : ℤ) - (M : ℤ)) ^ 2) : ℤ) +
        ((-1 : ℤ) * (2 * (M : ℤ) * ((k : ℤ) - (M : ℤ))) : ℤ) * Complex.I) /
        (((M : ℤ) ^ 2 + ((k : ℤ) - (M : ℤ)) ^ 2 : ℤ) : ℂ) =
      -((-z) - ((((M : ℤ) ^ 2 - ((k : ℤ) - (M : ℤ)) ^ 2 : ℤ) : ℂ) +
        ((2 * (M : ℤ) * ((k : ℤ) - (M : ℤ)) : ℤ) : ℂ) * Complex.I) /
        (((M : ℤ) ^ 2 + ((k : ℤ) - (M : ℤ)) ^ 2 : ℤ) : ℂ)) := by
      push_cast; ring
    rw [hneg, norm_neg]
    exact hle

private def CheckNoUnitRoot (q : List ℤ) (M : ℕ) : Prop :=
  1 ≤ M ∧
  ∀ k < 2 * M + 1,
    let s : ℤ := (k : ℤ) - (M : ℤ)
    let D : ℤ := (M : ℤ) ^ 2 + s ^ 2
    let rhs : ℤ := (2 * polyLip q * D ^ (q.length - 1)) ^ 2
    let rPos := polyEvalHom q ((M : ℤ) ^ 2 - s ^ 2) (2 * (M : ℤ) * s) D
    let rNeg := polyEvalHom q (-((M : ℤ) ^ 2 - s ^ 2)) (-(2 * (M : ℤ) * s)) D
    rhs < (M : ℤ) ^ 2 * (rPos.1 ^ 2 + rPos.2 ^ 2) ∧
    rhs < (M : ℤ) ^ 2 * (rNeg.1 ^ 2 + rNeg.2 ^ 2)

private lemma primrecPred_checkNoUnitRoot :
    PrimrecPred (fun p : List ℤ × ℕ => CheckNoUnitRoot p.1 p.2) := by
  unfold CheckNoUnitRoot
  refine (Primrec.nat_le.comp (Primrec.const 1) Primrec.snd).and ?_
  refine primrecPred_forall_lt
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)) ?_
  have hq : Primrec (fun x : (List ℤ × ℕ) × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
  have hM : Primrec (fun x : (List ℤ × ℕ) × ℕ => (x.1.2 : ℤ)) :=
    primrec_natCast_int.comp (Primrec.snd.comp Primrec.fst)
  have hs : Primrec (fun x : (List ℤ × ℕ) × ℕ => (x.2 : ℤ) - (x.1.2 : ℤ)) :=
    primrec_int_sub.comp (primrec_natCast_int.comp Primrec.snd) hM
  have hM2 : Primrec (fun x : (List ℤ × ℕ) × ℕ => (x.1.2 : ℤ) ^ 2) :=
    primrec_int_pow.comp hM (Primrec.const 2)
  have hs2 : Primrec (fun x : (List ℤ × ℕ) × ℕ => ((x.2 : ℤ) - (x.1.2 : ℤ)) ^ 2) :=
    primrec_int_pow.comp hs (Primrec.const 2)
  have hD : Primrec (fun x : (List ℤ × ℕ) × ℕ => (x.1.2 : ℤ) ^ 2 + ((x.2 : ℤ) - (x.1.2 : ℤ)) ^ 2) :=
    primrec_int_add.comp hM2 hs2
  have hu : Primrec (fun x : (List ℤ × ℕ) × ℕ => (x.1.2 : ℤ) ^ 2 - ((x.2 : ℤ) - (x.1.2 : ℤ)) ^ 2) :=
    primrec_int_sub.comp hM2 hs2
  have hv : Primrec (fun x : (List ℤ × ℕ) × ℕ => 2 * (x.1.2 : ℤ) * ((x.2 : ℤ) - (x.1.2 : ℤ))) :=
    primrec_int_mul.comp (primrec_int_mul.comp (Primrec.const (2 : ℤ)) hM) hs
  have hrhs := primrec_int_pow.comp
    (primrec_int_mul.comp
      (primrec_int_mul.comp (Primrec.const (2 : ℤ)) (primrec_polyLip.comp hq))
      (primrec_int_pow.comp hD (Primrec.nat_sub.comp (primrec_list_length.comp hq) (Primrec.const 1))))
    (Primrec.const 2)
  have hrPos := primrec_polyEvalHom.comp (Primrec.pair hq (Primrec.pair hu (Primrec.pair hv hD)))
  have hrNeg := primrec_polyEvalHom.comp
    (Primrec.pair hq (Primrec.pair (primrec_int_neg.comp hu) (Primrec.pair (primrec_int_neg.comp hv) hD)))
  have hnormPos := primrec_int_mul.comp hM2
    (primrec_int_add.comp
      (primrec_int_pow.comp (Primrec.fst.comp hrPos) (Primrec.const 2))
      (primrec_int_pow.comp (Primrec.snd.comp hrPos) (Primrec.const 2)))
  have hnormNeg := primrec_int_mul.comp hM2
    (primrec_int_add.comp
      (primrec_int_pow.comp (Primrec.fst.comp hrNeg) (Primrec.const 2))
      (primrec_int_pow.comp (Primrec.snd.comp hrNeg) (Primrec.const 2)))
  exact (primrecRel_int_lt.comp hrhs hnormPos).and (primrecRel_int_lt.comp hrhs hnormNeg)

private lemma noUnitRoot_iff_exists_check (q : List ℤ) :
    (¬ UnitRoot (polynomialOfCoefficients q)) ↔ ∃ M : ℕ, CheckNoUnitRoot q M := by
  constructor
  · intro hno
    have hcont : Continuous (fun z : ℂ => ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) z‖) := by
      have hfn : (fun z : ℂ => ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) z‖) =
          fun z => ‖((polynomialOfCoefficients q).map (Int.castRingHom ℂ)).eval z‖ := by
        funext z; rw [Polynomial.eval_map]
      rw [hfn]
      exact (Polynomial.continuous _).norm
    have hcomp : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hε_pos : 0 < ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) z₀‖ := by
      rw [norm_pos_iff]
      intro h0
      exact hno ⟨z₀, by simpa using hz₀, h0⟩
    set ε := ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) z₀‖
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * (polyLip q : ℝ) / ε)
    let M : ℕ := max 1 M₀
    have hM1 : 1 ≤ M := le_max_left 1 M₀
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hMgt : 2 * (polyLip q : ℝ) < (M : ℝ) * ε := by
      have h1 : 2 * (polyLip q : ℝ) / ε < (M : ℝ) :=
        hM₀.trans_le (by exact_mod_cast le_max_right 1 M₀)
      exact (div_lt_iff₀ hε_pos).mp h1
    refine ⟨M, hM1, fun k _ => ?_⟩
    set s : ℤ := (k : ℤ) - (M : ℤ)
    set D : ℤ := (M : ℤ) ^ 2 + s ^ 2
    have hDpos : (0 : ℝ) < (D : ℝ) := by dsimp [D]; push_cast; positivity
    have hDne : D ≠ 0 := by intro h0; rw [h0] at hDpos; simp at hDpos
    have hpt_bound : ∀ (sig : ℤ), sig = 1 ∨ sig = -1 →
        (2 * polyLip q * D ^ (q.length - 1)) ^ 2 <
          (M : ℤ) ^ 2 *
            ((polyEvalHom q (sig * ((M : ℤ) ^ 2 - s ^ 2)) (sig * (2 * (M : ℤ) * s)) D).1 ^ 2 +
             (polyEvalHom q (sig * ((M : ℤ) ^ 2 - s ^ 2)) (sig * (2 * (M : ℤ) * s)) D).2 ^ 2) := by
      intro sig hsig
      let z : ℂ :=
        (((sig * ((M : ℤ) ^ 2 - s ^ 2) : ℤ) : ℂ) +
         ((sig * (2 * (M : ℤ) * s) : ℤ) : ℂ) * Complex.I) / (D : ℂ)
      have hz_norm : ‖z‖ = 1 := norm_stereo_sample sig hsig M hM1 s
      have hge : ε ≤ ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) z‖ :=
        hmin (by simpa using hz_norm)
      have hnsq := polyEvalHom_normSq q (sig * ((M : ℤ) ^ 2 - s ^ 2)) (sig * (2 * (M : ℤ) * s)) D hDne
      dsimp only at hnsq
      have hDpow_pos : (0 : ℝ) < (D : ℝ) ^ (q.length - 1) := pow_pos hDpos _
      have hlip_nn : (0 : ℝ) ≤ (polyLip q : ℝ) := by exact_mod_cast polyLip_nonneg q
      have h1 : 2 * (polyLip q : ℝ) * (D : ℝ) ^ (q.length - 1) <
          (M : ℝ) * ((D : ℝ) ^ (q.length - 1) *
            ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) z‖) := by
        have h2 : 2 * (polyLip q : ℝ) < (M : ℝ) * ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) z‖ :=
          hMgt.trans_le (mul_le_mul_of_nonneg_left hge hMpos.le)
        nlinarith
      have hlt_real :
          (2 * (polyLip q : ℝ) * (D : ℝ) ^ (q.length - 1)) ^ 2 <
            ((M : ℝ) * ((D : ℝ) ^ (q.length - 1) *
              ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) z‖)) ^ 2 :=
        pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
      have hcast :
          (((2 * polyLip q * D ^ (q.length - 1)) ^ 2 : ℤ) : ℝ) <
            (((M : ℤ) ^ 2 *
              ((polyEvalHom q (sig * ((M : ℤ) ^ 2 - s ^ 2)) (sig * (2 * (M : ℤ) * s)) D).1 ^ 2 +
               (polyEvalHom q (sig * ((M : ℤ) ^ 2 - s ^ 2)) (sig * (2 * (M : ℤ) * s)) D).2 ^ 2) : ℤ) : ℝ) := by
        rw [Int.cast_mul, hnsq]
        change (((2 * polyLip q * D ^ (q.length - 1)) ^ 2 : ℤ) : ℝ) <
          (((M : ℤ) ^ 2 : ℤ) : ℝ) * ((D : ℝ) ^ (q.length - 1) *
            ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) z‖) ^ 2
        push_cast
        linarith [show ((M : ℝ) * ((D : ℝ) ^ (q.length - 1) *
            ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) z‖)) ^ 2 =
          (M : ℝ) ^ 2 * ((D : ℝ) ^ (q.length - 1) *
            ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) z‖) ^ 2 by ring]
      exact_mod_cast hcast
    exact ⟨by simpa using hpt_bound 1 (Or.inl rfl), by simpa using hpt_bound (-1) (Or.inr rfl)⟩
  · rintro ⟨M, hM1, hcheck⟩ ⟨z, hz1, hzroot⟩
    obtain ⟨sgn, k, hk, hdist⟩ := exists_stereo_sample hz1 hM1
    set s : ℤ := (k : ℤ) - (M : ℤ)
    set D : ℤ := (M : ℤ) ^ 2 + s ^ 2
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hDpos : (0 : ℝ) < (D : ℝ) := by dsimp [D]; push_cast; positivity
    have hDne : D ≠ 0 := by intro h0; rw [h0] at hDpos; simp at hDpos
    set sig : ℤ := if sgn then 1 else -1
    have hsig : sig = 1 ∨ sig = -1 := by cases sgn <;> simp [sig]
    let w : ℂ :=
      (((sig * ((M : ℤ) ^ 2 - s ^ 2) : ℤ) : ℂ) +
       ((sig * (2 * (M : ℤ) * s) : ℤ) : ℂ) * Complex.I) / (D : ℂ)
    have hw1 : ‖w‖ = 1 := norm_stereo_sample sig hsig M hM1 s
    have hstrict :
        (2 * polyLip q * D ^ (q.length - 1)) ^ 2 <
          (M : ℤ) ^ 2 *
            ((polyEvalHom q (sig * ((M : ℤ) ^ 2 - s ^ 2)) (sig * (2 * (M : ℤ) * s)) D).1 ^ 2 +
             (polyEvalHom q (sig * ((M : ℤ) ^ 2 - s ^ 2)) (sig * (2 * (M : ℤ) * s)) D).2 ^ 2) := by
      have hc := hcheck k hk
      cases sgn
      · simpa [sig, s, D] using hc.2
      · simpa [sig, s, D] using hc.1
    have hnsq := polyEvalHom_normSq q (sig * ((M : ℤ) ^ 2 - s ^ 2)) (sig * (2 * (M : ℤ) * s)) D hDne
    dsimp only at hnsq
    have hstrict_r :
        (2 * (polyLip q : ℝ) * (D : ℝ) ^ (q.length - 1)) ^ 2 <
          ((M : ℝ) * ((D : ℝ) ^ (q.length - 1) *
            ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) w‖)) ^ 2 := by
      have h1 : (((2 * polyLip q * D ^ (q.length - 1)) ^ 2 : ℤ) : ℝ) <
          (((M : ℤ) ^ 2 *
            ((polyEvalHom q (sig * ((M : ℤ) ^ 2 - s ^ 2)) (sig * (2 * (M : ℤ) * s)) D).1 ^ 2 +
             (polyEvalHom q (sig * ((M : ℤ) ^ 2 - s ^ 2)) (sig * (2 * (M : ℤ) * s)) D).2 ^ 2) : ℤ) : ℝ) := by
        exact_mod_cast hstrict
      rw [Int.cast_mul, hnsq] at h1
      change (((2 * polyLip q * D ^ (q.length - 1)) ^ 2 : ℤ) : ℝ) <
        (((M : ℤ) ^ 2 : ℤ) : ℝ) * ((D : ℝ) ^ (q.length - 1) *
          ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) w‖) ^ 2 at h1
      push_cast at h1
      linarith [show ((M : ℝ) * ((D : ℝ) ^ (q.length - 1) *
          ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) w‖)) ^ 2 =
        (M : ℝ) ^ 2 * ((D : ℝ) ^ (q.length - 1) *
          ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) w‖) ^ 2 by ring]
    have hDpow_pos : (0 : ℝ) < (D : ℝ) ^ (q.length - 1) := pow_pos hDpos _
    have hlip_nn : (0 : ℝ) ≤ (polyLip q : ℝ) := by exact_mod_cast polyLip_nonneg q
    have h1 : 2 * (polyLip q : ℝ) * (D : ℝ) ^ (q.length - 1) <
        (M : ℝ) * ((D : ℝ) ^ (q.length - 1) *
          ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) w‖) :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hstrict_r
    have hgt : 2 * (polyLip q : ℝ) < (M : ℝ) * ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) w‖ := by
      nlinarith
    have hsub := norm_eval_sub_le q (le_of_eq hz1) (le_of_eq hw1)
    rw [hzroot, zero_sub, norm_neg] at hsub
    have hle : ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) w‖ ≤
        (polyLip q : ℝ) * (2 / (M : ℝ)) :=
      hsub.trans (mul_le_mul_of_nonneg_left hdist hlip_nn)
    have hle2 : (M : ℝ) * ‖(polynomialOfCoefficients q).eval₂ (Int.castRingHom ℂ) w‖ ≤
        2 * (polyLip q : ℝ) := by
      have := mul_le_mul_of_nonneg_left hle hMpos.le
      have hrw : (M : ℝ) * ((polyLip q : ℝ) * (2 / (M : ℝ))) = 2 * (polyLip q : ℝ) := by
        field_simp [hMpos.ne']
      linarith
    linarith

-- ============================================================================
-- Section 4: Algebraic unit lemma and CheckSmallRoot via Maximum Modulus
-- ============================================================================

private lemma not_isIntegral_inv_four : ¬ IsIntegral ℤ ((1 / 4 : ℚ) : ℂ) := by
  intro hint
  have hintQ : IsIntegral ℤ (1 / 4 : ℚ) :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ) Rat.cast_injective).mp hint
  obtain ⟨m, hm⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hintQ
  have h4 : (m : ℚ) * 4 = 1 := by
    have : (m : ℚ) = 1 / 4 := by simpa using hm
    linarith
  have h4z : m * 4 = 1 := by exact_mod_cast h4
  omega

private lemma isIntegral_of_eligible_root {a : List ℤ} (hel : Eligible a)
    {z : ℂ} (hroot : (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) z = 0) :
    IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹ := by
  set p := polynomialOfCoefficients a
  have hlead : p.leadingCoeff = 1 ∨ p.leadingCoeff = -1 := by
    rw [OMA.R_mo_50022_R1_H2_R1.leading_coeff_list a]
    exact hel.1.2
  have hconst : p.coeff 0 = 1 ∨ p.coeff 0 = -1 := by
    rw [coeff_list]
    exact hel.1.1
  have hz_ne : z ≠ 0 := by
    intro h0
    subst h0
    have he0 : p.eval₂ (Int.castRingHom ℂ) 0 = (p.coeff 0 : ℂ) := by
      simp [Polynomial.eval₂_at_zero]
    rw [he0] at hroot
    have hc0 : p.coeff 0 = 0 := by exact_mod_cast hroot
    rcases hconst with h | h <;> omega
  have hint_z : IsIntegral ℤ z := by
    rcases hlead with h1 | hm1
    · refine ⟨p, h1, ?_⟩
      simpa using hroot
    · refine ⟨-p, ?_, ?_⟩
      · rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hm1]; norm_num
      · simp [hroot]
  have hint_inv : IsIntegral ℤ z⁻¹ := by
    have hne : a ≠ [] := by
      intro hnil
      subst hnil
      rcases hel.1.1 with h | h <;> simp at h
    let r := polynomialOfCoefficients a.reverse
    have hr_root : r.eval₂ (Int.castRingHom ℂ) z⁻¹ = 0 := by
      have hrev := poly_reverse_eval hne (inv_ne_zero hz_ne)
      rw [inv_inv, hroot, mul_zero] at hrev
      exact hrev
    have hr_lead : r.leadingCoeff = 1 ∨ r.leadingCoeff = -1 := by
      have hr_deg : r.natDegree = a.length - 1 := by
        have htop : r.coeff (a.length - 1) = a.getD 0 0 := by
          rw [coeff_list]
          cases a with
          | nil => exact (hne rfl).elim
          | cons c t =>
            simp [List.getD_eq_getElem?_getD]
        have htop_ne : r.coeff (a.length - 1) ≠ 0 := by
          rw [htop]; rcases hel.1.1 with h | h <;> omega
        have hle : r.natDegree ≤ a.length - 1 := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro k hk
          rw [coeff_list, List.getD_eq_getElem?_getD, List.getElem?_eq_none]
          · rfl
          · simp only [List.length_reverse]; omega
        have hge : a.length - 1 ≤ r.natDegree := Polynomial.le_natDegree_of_ne_zero htop_ne
        omega
      rw [Polynomial.leadingCoeff, hr_deg, coeff_list]
      cases a with
      | nil => exact (hne rfl).elim
      | cons c t =>
        have : (c :: t).reverse.getD ((c :: t).length - 1) 0 = c := by
          simp [List.getD_eq_getElem?_getD]
        rw [this]
        exact hel.1.1
    rcases hr_lead with h1 | hm1
    · refine ⟨r, h1, ?_⟩
      simpa using hr_root
    · refine ⟨-r, ?_, ?_⟩
      · rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hm1]; norm_num
      · simp [hr_root]
  exact ⟨hint_z, hint_inv⟩

private def polyRevTrimStep (st : Bool × List ℤ) (x : ℤ) : Bool × List ℤ :=
  if st.1 && decide (x = 0) then (true, st.2) else (false, x :: st.2)

private def polyRevTrim (a : List ℤ) : List ℤ :=
  (a.reverse.foldl polyRevTrimStep (true, [])).2.reverse

private lemma primrec_polyRevTrim : Primrec polyRevTrim := by
  unfold polyRevTrim polyRevTrimStep
  refine primrec_list_reverse.comp (Primrec.snd.comp ?_)
  have hstep : Primrec₂ (fun (_ : List ℤ) (q : (Bool × List ℤ) × ℤ) =>
      if q.1.1 && decide (q.2 = 0) then (true, q.1.2) else (false, q.2 :: q.1.2)) := by
    have hcond : PrimrecPred (fun x : List ℤ × ((Bool × List ℤ) × ℤ) =>
        x.2.1.1 = true ∧ x.2.2 = 0) :=
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const true)).and
        (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const (0 : ℤ)))
    refine (Primrec.ite hcond
      (Primrec.pair (Primrec.const true) (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.pair (Primrec.const false)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))).of_eq ?_
    rintro ⟨_, ⟨⟨b, acc⟩, x⟩⟩
    cases b <;> by_cases hx : x = 0 <;> simp [hx]
  exact Primrec.list_foldl primrec_list_reverse (Primrec.const (true, ([] : List ℤ))) hstep

private lemma polyRevTrim_eq_dropWhile (a : List ℤ) :
    polyRevTrim a = a.reverse.dropWhile (fun x => decide (x = 0)) := by
  unfold polyRevTrim
  have hgen : ∀ (l : List ℤ) (b : Bool) (acc : List ℤ),
      (l.foldl polyRevTrimStep (b, acc)).2.reverse =
      acc.reverse ++ (if b then l.dropWhile (fun x => decide (x = 0)) else l) := by
    intro l
    induction l with
    | nil => intro b acc; cases b <;> simp
    | cons x t ih =>
      intro b acc
      rw [List.foldl_cons]
      cases b
      · change (t.foldl polyRevTrimStep (false, x :: acc)).2.reverse = _
        rw [ih false (x :: acc)]
        simp
      · by_cases hx : x = 0
        · subst hx
          change (t.foldl polyRevTrimStep (true, acc)).2.reverse = _
          rw [ih true acc]
          simp
        · simp only [polyRevTrimStep, Bool.true_and, decide_eq_true_eq, hx, ↓reduceIte]
          rw [ih false (x :: acc)]
          simp [hx]
  simpa using hgen a.reverse true []

private lemma mem_takeWhile_eq_zero {l : List ℤ} {x : ℤ}
    (hx : x ∈ l.takeWhile (fun y => decide (y = 0))) : x = 0 := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha
      simp only [List.takeWhile_cons, decide_true, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | ht
      · rfl
      · exact ih ht
    · simp [ha] at hx

private lemma polyRevTrim_spec {a : List ℤ} (hel : Eligible a) :
    (polynomialOfCoefficients (polyRevTrim a)).coeff 0 = listLeading a ∧
    (∀ z : ℂ, z ≠ 0 →
      (polynomialOfCoefficients (polyRevTrim a)).eval₂ (Int.castRingHom ℂ) z =
        z ^ ((polyRevTrim a).length - 1) *
          (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) z⁻¹) := by
  rw [polyRevTrim_eq_dropWhile]
  set r := a.reverse.dropWhile (fun x => decide (x = 0))
  have hlead_rev : ∀ l : List ℤ,
      l.foldr (fun x lead => if lead = 0 then x else lead) 0 =
        (l.reverse.dropWhile (fun x => decide (x = 0))).headD 0 := by
    intro l
    have h1 : l.foldr (fun x lead => if lead = 0 then x else lead) 0 =
        l.reverse.foldl (fun lead x => if lead = 0 then x else lead) 0 := by
      have hgen : ∀ (u : List ℤ) (acc : ℤ),
          u.reverse.foldl (fun lead x => if lead = 0 then x else lead) acc =
            u.foldr (fun x lead => if lead = 0 then x else lead) acc := by
        intro u
        induction u with
        | nil => intro acc; simp
        | cons x t ih => intro acc; simp [List.reverse_cons, ih]
      exact (hgen l 0).symm
    rw [h1]
    have h2 : ∀ u : List ℤ,
        u.foldl (fun lead x => if lead = 0 then x else lead) 0 =
          (u.dropWhile (fun x => decide (x = 0))).headD 0 := by
      intro u
      induction u with
      | nil => simp
      | cons x t ih =>
        by_cases hx : x = 0
        · subst hx; simp [ih]
        · have hconst : ∀ (v : List ℤ) (c : ℤ), c ≠ 0 →
              v.foldl (fun lead y => if lead = 0 then y else lead) c = c := by
            intro v
            induction v with
            | nil => intro c _; simp
            | cons y w ihw => intro c hc; simp [hc, ihw c hc]
          simp [hx, hconst t x hx]
    exact h2 l.reverse
  have hr_head : r.headD 0 = listLeading a := (hlead_rev a).symm
  have hr_ne : r ≠ [] := by
    intro hnil
    rw [hnil] at hr_head
    simp only [List.headD_nil] at hr_head
    rcases hel.1.2 with h | h <;> omega
  have hr_coeff0 : (polynomialOfCoefficients r).coeff 0 = listLeading a := by
    rw [coeff_list, ← hr_head]
    cases hr_eq : r with
    | nil => exact (hr_ne hr_eq).elim
    | cons x t => simp
  refine ⟨hr_coeff0, fun z hz => ?_⟩
  have hpoly_eq : polynomialOfCoefficients r.reverse = polynomialOfCoefficients a := by
    have hsplit : a.reverse = a.reverse.takeWhile (fun x => decide (x = 0)) ++ r :=
      (List.takeWhile_append_dropWhile (p := fun x : ℤ => decide (x = 0)) (l := a.reverse)).symm
    have hrev_eq : a = r.reverse ++ (a.reverse.takeWhile (fun x => decide (x = 0))).reverse := by
      have := congrArg List.reverse hsplit
      simpa using this
    have hall0 : ∀ x ∈ (a.reverse.takeWhile (fun x => decide (x = 0))).reverse, x = 0 := by
      intro x hx
      rw [List.mem_reverse] at hx
      exact mem_takeWhile_eq_zero hx
    have happ0 : ∀ (u v : List ℤ), (∀ x ∈ v, x = 0) →
        polynomialOfCoefficients (u ++ v) = polynomialOfCoefficients u := by
      intro u v hv
      ext k
      rw [coeff_list, coeff_list]
      by_cases hk : k < u.length
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hk), Option.getD_none]
        rw [List.getElem?_append_right (not_lt.mp hk)]
        cases h : v[k - u.length]? with
        | none => rfl
        | some y => exact hv y (List.mem_of_getElem? h)
    rw [hrev_eq, happ0 _ _ hall0]
  have hr_rev_ne : r.reverse ≠ [] := by simpa using hr_ne
  have hev := poly_reverse_eval hr_rev_ne hz
  rw [List.reverse_reverse, List.length_reverse, hpoly_eq] at hev
  exact hev

private lemma not_annulus_iff_strict {a : List ℤ} (hel : Eligible a) :
    (OffCircleRoot (polynomialOfCoefficients a) ∧ ¬ Annulus (polynomialOfCoefficients a)) ↔
      ∃ z : ℂ, ‖z‖ < 1 / 2 ∧
        ((polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) z = 0 ∨
         (polynomialOfCoefficients (polyRevTrim a)).eval₂ (Int.castRingHom ℂ) z = 0) := by
  set p := polynomialOfCoefficients a
  have ⟨hr_c0, hr_ev⟩ := polyRevTrim_spec hel
  have hconj : ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 →
      p.eval₂ (Int.castRingHom ℂ) (starRingEnd ℂ z) = 0 := by
    intro z hz
    have h1 := congrArg (starRingEnd ℂ) hz
    rw [map_zero] at h1
    have hmap : starRingEnd ℂ (p.eval₂ (Int.castRingHom ℂ) z) =
        p.eval₂ (Int.castRingHom ℂ) (starRingEnd ℂ z) := by
      have hring : (starRingEnd ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ := by
        ext; simp
      have hev2 := Polynomial.hom_eval₂ p (Int.castRingHom ℂ) (starRingEnd ℂ) z
      rw [hring] at hev2
      exact hev2
    rw [← hmap]
    exact h1
  have hnot_half : ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → ‖z‖ ≠ 1 / 2 := by
    intro z hz hnorm
    have h1 := (isIntegral_of_eligible_root hel hz).1
    have h2 := (isIntegral_of_eligible_root hel (hconj z hz)).1
    have hmul : z * starRingEnd ℂ z = ((1 / 4 : ℚ) : ℂ) := by
      rw [Complex.mul_conj', hnorm]
      push_cast; norm_num
    exact not_isIntegral_inv_four (hmul ▸ h1.mul h2)
  have hnot_two : ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → ‖z‖ ≠ 2 := by
    intro z hz hnorm
    have h1 := (isIntegral_of_eligible_root hel hz).2
    have h2 := (isIntegral_of_eligible_root hel (hconj z hz)).2
    have hmul : z⁻¹ * (starRingEnd ℂ z)⁻¹ = ((1 / 4 : ℚ) : ℂ) := by
      rw [← mul_inv, Complex.mul_conj', hnorm]
      push_cast; norm_num
    exact not_isIntegral_inv_four (hmul ▸ h1.mul h2)
  constructor
  · rintro ⟨_, hnotA⟩
    unfold Annulus at hnotA
    push Not at hnotA
    obtain ⟨z, hzroot, hzout⟩ := hnotA
    by_cases hlt : ‖z‖ < 1 / 2
    · exact ⟨z, hlt, Or.inl hzroot⟩
    · have hge2 : 2 ≤ ‖z‖ := hzout (lt_of_le_of_ne (not_lt.mp hlt) (hnot_half z hzroot).symm)
      have hgt2 : 2 < ‖z‖ := lt_of_le_of_ne hge2 (hnot_two z hzroot).symm
      have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt2; linarith
      refine ⟨z⁻¹, ?_, Or.inr ?_⟩
      · rw [norm_inv]
        have hpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz0
        rw [inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      · have hrev := hr_ev z⁻¹ (inv_ne_zero hz0)
        rw [inv_inv, hzroot, mul_zero] at hrev
        exact hrev
  · rintro ⟨z, hzlt, hroot | hrev⟩
    · refine ⟨⟨z, by linarith, hroot⟩, fun hA => by linarith [(hA z hroot).1]⟩
    · have hz0 : z ≠ 0 := by
        intro h0
        subst h0
        have he0 : (polynomialOfCoefficients (polyRevTrim a)).eval₂ (Int.castRingHom ℂ) 0 =
            (((polynomialOfCoefficients (polyRevTrim a)).coeff 0 : ℤ) : ℂ) := by
          simp [Polynomial.eval₂_at_zero]
        rw [he0, hr_c0] at hrev
        have hl0 : listLeading a = 0 := by exact_mod_cast hrev
        rcases hel.1.2 with h | h <;> omega
      have hpr : p.eval₂ (Int.castRingHom ℂ) z⁻¹ = 0 := by
        have h1 := hr_ev z hz0
        rw [hrev] at h1
        have hpow : z ^ ((polyRevTrim a).length - 1) ≠ 0 := pow_ne_zero _ hz0
        exact (mul_eq_zero.mp h1.symm).resolve_left hpow
      have hgt2 : 2 < ‖z⁻¹‖ := by
        rw [norm_inv]
        have hpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz0
        rw [lt_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hpos]
        linarith
      exact ⟨⟨z⁻¹, by linarith, hpr⟩, fun hA => by linarith [(hA z⁻¹ hpr).2]⟩

private def CheckSmallRoot (f : List ℤ) (u v : ℤ) (d rNum tNum M : ℕ) : Prop :=
  1 ≤ d ∧ 1 ≤ rNum ∧ 1 ≤ tNum ∧ 1 ≤ M ∧ 2 * rNum < d ∧
  4 * (u ^ 2 + v ^ 2) < ((d : ℤ) - 2 * (rNum : ℤ)) ^ 2 ∧
  let wRes := polyEvalHom f u v (d : ℤ)
  (M : ℤ) ^ 2 * (d : ℤ) ^ 2 * (wRes.1 ^ 2 + wRes.2 ^ 2) <
    (tNum : ℤ) ^ 2 * (d : ℤ) ^ (2 * (f.length - 1)) ∧
  ∀ k < 2 * M + 1,
    let s : ℤ := (k : ℤ) - (M : ℤ)
    let D : ℤ := (M : ℤ) ^ 2 + s ^ 2
    let Den : ℤ := (d : ℤ) * D
    let dx : ℤ := (rNum : ℤ) * ((M : ℤ) ^ 2 - s ^ 2)
    let dy : ℤ := (rNum : ℤ) * (2 * (M : ℤ) * s)
    let rhs : ℤ := (((tNum : ℤ) + 2 * polyLip f * (rNum : ℤ)) * Den ^ (f.length - 1)) ^ 2
    let rPos := polyEvalHom f (u * D + dx) (v * D + dy) Den
    let rNeg := polyEvalHom f (u * D - dx) (v * D - dy) Den
    rhs < (M : ℤ) ^ 2 * (d : ℤ) ^ 2 * (rPos.1 ^ 2 + rPos.2 ^ 2) ∧
    rhs < (M : ℤ) ^ 2 * (d : ℤ) ^ 2 * (rNeg.1 ^ 2 + rNeg.2 ^ 2)

private abbrev SmallWitness := ℤ × ℤ × ℕ × ℕ × ℕ × ℕ

private lemma primrecPred_checkSmallRoot :
    PrimrecPred (fun p : List ℤ × SmallWitness =>
      CheckSmallRoot p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2) := by
  unfold CheckSmallRoot
  have hf : Primrec (fun p : List ℤ × SmallWitness => p.1) := Primrec.fst
  have hu : Primrec (fun p : List ℤ × SmallWitness => p.2.1) := Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun p : List ℤ × SmallWitness => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hdN : Primrec (fun p : List ℤ × SmallWitness => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hrN : Primrec (fun p : List ℤ × SmallWitness => p.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have htN : Primrec (fun p : List ℤ × SmallWitness => p.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hMN : Primrec (fun p : List ℤ × SmallWitness => p.2.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hd : Primrec (fun p : List ℤ × SmallWitness => (p.2.2.2.1 : ℤ)) := primrec_natCast_int.comp hdN
  have hr : Primrec (fun p : List ℤ × SmallWitness => (p.2.2.2.2.1 : ℤ)) := primrec_natCast_int.comp hrN
  have ht : Primrec (fun p : List ℤ × SmallWitness => (p.2.2.2.2.2.1 : ℤ)) := primrec_natCast_int.comp htN
  have hM : Primrec (fun p : List ℤ × SmallWitness => (p.2.2.2.2.2.2 : ℤ)) := primrec_natCast_int.comp hMN
  have hc1 := Primrec.nat_le.comp (Primrec.const 1) hdN
  have hc2 := Primrec.nat_le.comp (Primrec.const 1) hrN
  have hc3 := Primrec.nat_le.comp (Primrec.const 1) htN
  have hc4 := Primrec.nat_le.comp (Primrec.const 1) hMN
  have hc5 := Primrec.nat_lt.comp (Primrec.nat_mul.comp (Primrec.const 2) hrN) hdN
  have hc6 := primrecRel_int_lt.comp
    (primrec_int_mul.comp (Primrec.const (4 : ℤ))
      (primrec_int_add.comp (primrec_int_pow.comp hu (Primrec.const 2))
        (primrec_int_pow.comp hv (Primrec.const 2))))
    (primrec_int_pow.comp (primrec_int_sub.comp hd (primrec_int_mul.comp (Primrec.const (2 : ℤ)) hr))
      (Primrec.const 2))
  have hwRes := primrec_polyEvalHom.comp (Primrec.pair hf (Primrec.pair hu (Primrec.pair hv hd)))
  have hc7 := primrecRel_int_lt.comp
    (primrec_int_mul.comp
      (primrec_int_mul.comp (primrec_int_pow.comp hM (Primrec.const 2))
        (primrec_int_pow.comp hd (Primrec.const 2)))
      (primrec_int_add.comp (primrec_int_pow.comp (Primrec.fst.comp hwRes) (Primrec.const 2))
        (primrec_int_pow.comp (Primrec.snd.comp hwRes) (Primrec.const 2))))
    (primrec_int_mul.comp (primrec_int_pow.comp ht (Primrec.const 2))
      (primrec_int_pow.comp hd
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_sub.comp (primrec_list_length.comp hf) (Primrec.const 1)))))
  refine hc1.and (hc2.and (hc3.and (hc4.and (hc5.and (hc6.and (hc7.and ?_))))))
  refine primrecPred_forall_lt
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hMN)) ?_
  have qf : Primrec (fun x : (List ℤ × SmallWitness) × ℕ => x.1.1) := hf.comp Primrec.fst
  have qu : Primrec (fun x : (List ℤ × SmallWitness) × ℕ => x.1.2.1) := hu.comp Primrec.fst
  have qv : Primrec (fun x : (List ℤ × SmallWitness) × ℕ => x.1.2.2.1) := hv.comp Primrec.fst
  have qd : Primrec (fun x : (List ℤ × SmallWitness) × ℕ => (x.1.2.2.2.1 : ℤ)) := hd.comp Primrec.fst
  have qr : Primrec (fun x : (List ℤ × SmallWitness) × ℕ => (x.1.2.2.2.2.1 : ℤ)) := hr.comp Primrec.fst
  have qt : Primrec (fun x : (List ℤ × SmallWitness) × ℕ => (x.1.2.2.2.2.2.1 : ℤ)) := ht.comp Primrec.fst
  have qM : Primrec (fun x : (List ℤ × SmallWitness) × ℕ => (x.1.2.2.2.2.2.2 : ℤ)) := hM.comp Primrec.fst
  have qk : Primrec (fun x : (List ℤ × SmallWitness) × ℕ => (x.2 : ℤ)) := primrec_natCast_int.comp Primrec.snd
  have qs := primrec_int_sub.comp qk qM
  have qM2 := primrec_int_pow.comp qM (Primrec.const 2)
  have qs2 := primrec_int_pow.comp qs (Primrec.const 2)
  have qD := primrec_int_add.comp qM2 qs2
  have qDen := primrec_int_mul.comp qd qD
  have qdx := primrec_int_mul.comp qr (primrec_int_sub.comp qM2 qs2)
  have qdy := primrec_int_mul.comp qr
    (primrec_int_mul.comp (primrec_int_mul.comp (Primrec.const (2 : ℤ)) qM) qs)
  have qrhs := primrec_int_pow.comp
    (primrec_int_mul.comp
      (primrec_int_add.comp qt
        (primrec_int_mul.comp (primrec_int_mul.comp (Primrec.const (2 : ℤ)) (primrec_polyLip.comp qf)) qr))
      (primrec_int_pow.comp qDen (Primrec.nat_sub.comp (primrec_list_length.comp qf) (Primrec.const 1))))
    (Primrec.const 2)
  have qrPos := primrec_polyEvalHom.comp
    (Primrec.pair qf
      (Primrec.pair (primrec_int_add.comp (primrec_int_mul.comp qu qD) qdx)
        (Primrec.pair (primrec_int_add.comp (primrec_int_mul.comp qv qD) qdy) qDen)))
  have qrNeg := primrec_polyEvalHom.comp
    (Primrec.pair qf
      (Primrec.pair (primrec_int_sub.comp (primrec_int_mul.comp qu qD) qdx)
        (Primrec.pair (primrec_int_sub.comp (primrec_int_mul.comp qv qD) qdy) qDen)))
  have qMd2 := primrec_int_mul.comp qM2 (primrec_int_pow.comp qd (Primrec.const 2))
  have qnormPos := primrec_int_mul.comp qMd2
    (primrec_int_add.comp (primrec_int_pow.comp (Primrec.fst.comp qrPos) (Primrec.const 2))
      (primrec_int_pow.comp (Primrec.snd.comp qrPos) (Primrec.const 2)))
  have qnormNeg := primrec_int_mul.comp qMd2
    (primrec_int_add.comp (primrec_int_pow.comp (Primrec.fst.comp qrNeg) (Primrec.const 2))
      (primrec_int_pow.comp (Primrec.snd.comp qrNeg) (Primrec.const 2)))
  exact (primrecRel_int_lt.comp qrhs qnormPos).and (primrecRel_int_lt.comp qrhs qnormNeg)

private lemma norm_rat_pt_sq (u v : ℤ) (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) ^ 2 * ‖((u : ℂ) + (v : ℂ) * Complex.I) / (d : ℂ)‖ ^ 2 = (u : ℝ) ^ 2 + (v : ℝ) ^ 2 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [norm_div, div_pow, Complex.norm_natCast, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.intCast_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.intCast_im, Complex.I_im, mul_one, sub_zero,
    add_zero, Complex.add_im, Complex.mul_im, zero_add]
  field_simp [hdpos.ne']

private lemma smallRoot_circle_pt (f : List ℤ) (u v : ℤ) (d rNum tNum M : ℕ)
    (hd1 : 1 ≤ d) (hM1 : 1 ≤ M) (s sig : ℤ)
    (hval : (tNum : ℝ) + 2 * (polyLip f : ℝ) * (rNum : ℝ) <
      (M : ℝ) * (d : ℝ) *
        ‖(polynomialOfCoefficients f).eval₂ (Int.castRingHom ℂ)
          ((((u : ℂ) + (v : ℂ) * Complex.I) / (d : ℂ)) +
            (((rNum : ℝ) / (d : ℝ) : ℝ) : ℂ) *
              ((((sig * ((M : ℤ) ^ 2 - s ^ 2) : ℤ) : ℂ) +
                ((sig * (2 * (M : ℤ) * s) : ℤ) : ℂ) * Complex.I) /
                (((M : ℤ) ^ 2 + s ^ 2 : ℤ) : ℂ)))‖) :
    (((tNum : ℤ) + 2 * polyLip f * (rNum : ℤ)) * ((d : ℤ) * ((M : ℤ) ^ 2 + s ^ 2)) ^ (f.length - 1)) ^ 2 <
      (M : ℤ) ^ 2 * (d : ℤ) ^ 2 *
        ((polyEvalHom f (u * ((M : ℤ) ^ 2 + s ^ 2) + sig * ((rNum : ℤ) * ((M : ℤ) ^ 2 - s ^ 2)))
          (v * ((M : ℤ) ^ 2 + s ^ 2) + sig * ((rNum : ℤ) * (2 * (M : ℤ) * s)))
          ((d : ℤ) * ((M : ℤ) ^ 2 + s ^ 2))).1 ^ 2 +
         (polyEvalHom f (u * ((M : ℤ) ^ 2 + s ^ 2) + sig * ((rNum : ℤ) * ((M : ℤ) ^ 2 - s ^ 2)))
          (v * ((M : ℤ) ^ 2 + s ^ 2) + sig * ((rNum : ℤ) * (2 * (M : ℤ) * s)))
          ((d : ℤ) * ((M : ℤ) ^ 2 + s ^ 2))).2 ^ 2) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  set D : ℤ := (M : ℤ) ^ 2 + s ^ 2
  set Den : ℤ := (d : ℤ) * D
  have hDpos : (0 : ℝ) < (D : ℝ) := by dsimp [D]; push_cast; positivity
  have hDenpos : (0 : ℝ) < (Den : ℝ) := by dsimp [Den]; push_cast; positivity
  have hDenne : Den ≠ 0 := by intro h0; rw [h0] at hDenpos; simp at hDenpos
  let z : ℂ :=
    (((u : ℂ) + (v : ℂ) * Complex.I) / (d : ℂ)) +
      (((rNum : ℝ) / (d : ℝ) : ℝ) : ℂ) *
        ((((sig * ((M : ℤ) ^ 2 - s ^ 2) : ℤ) : ℂ) +
          ((sig * (2 * (M : ℤ) * s) : ℤ) : ℂ) * Complex.I) / (D : ℂ))
  have hz_eq : z =
      ((((u * D + sig * ((rNum : ℤ) * ((M : ℤ) ^ 2 - s ^ 2)) : ℤ) : ℂ) +
        ((v * D + sig * ((rNum : ℤ) * (2 * (M : ℤ) * s)) : ℤ) : ℂ) * Complex.I)) /
        (Den : ℂ) := by
    have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
    dsimp [z, Den]
    push_cast
    field_simp [hDC, hdC]
    ring
  have hnsq := polyEvalHom_normSq f
    (u * D + sig * ((rNum : ℤ) * ((M : ℤ) ^ 2 - s ^ 2)))
    (v * D + sig * ((rNum : ℤ) * (2 * (M : ℤ) * s))) Den hDenne
  dsimp only at hnsq
  have hDenpow : (0 : ℝ) < (Den : ℝ) ^ (f.length - 1) := pow_pos hDenpos _
  have hlip_nn : (0 : ℝ) ≤ (polyLip f : ℝ) := by exact_mod_cast polyLip_nonneg f
  have hlt : ((tNum : ℝ) + 2 * (polyLip f : ℝ) * (rNum : ℝ)) * (Den : ℝ) ^ (f.length - 1) <
      (M : ℝ) * (d : ℝ) * ((Den : ℝ) ^ (f.length - 1) *
        ‖(polynomialOfCoefficients f).eval₂ (Int.castRingHom ℂ) z‖) := by
    nlinarith
  have h2 : (((tNum : ℝ) + 2 * (polyLip f : ℝ) * (rNum : ℝ)) * (Den : ℝ) ^ (f.length - 1)) ^ 2 <
      ((M : ℝ) * (d : ℝ) * ((Den : ℝ) ^ (f.length - 1) *
        ‖(polynomialOfCoefficients f).eval₂ (Int.castRingHom ℂ) z‖)) ^ 2 :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  have hcast :
      (((((tNum : ℤ) + 2 * polyLip f * (rNum : ℤ)) * Den ^ (f.length - 1)) ^ 2 : ℤ) : ℝ) <
      (((M : ℤ) ^ 2 * (d : ℤ) ^ 2 *
        ((polyEvalHom f (u * D + sig * ((rNum : ℤ) * ((M : ℤ) ^ 2 - s ^ 2)))
          (v * D + sig * ((rNum : ℤ) * (2 * (M : ℤ) * s))) Den).1 ^ 2 +
         (polyEvalHom f (u * D + sig * ((rNum : ℤ) * ((M : ℤ) ^ 2 - s ^ 2)))
          (v * D + sig * ((rNum : ℤ) * (2 * (M : ℤ) * s))) Den).2 ^ 2) : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_mul, hnsq, ← hz_eq]
    push_cast
    linarith [show ((M : ℝ) * (d : ℝ) * ((Den : ℝ) ^ (f.length - 1) *
        ‖(polynomialOfCoefficients f).eval₂ (Int.castRingHom ℂ) z‖)) ^ 2 =
      (M : ℝ) ^ 2 * (d : ℝ) ^ 2 * ((Den : ℝ) ^ (f.length - 1) *
        ‖(polynomialOfCoefficients f).eval₂ (Int.castRingHom ℂ) z‖) ^ 2 by ring]
  exact_mod_cast hcast

private lemma smallRoot_complete {f : List ℤ} (hf0 : polynomialOfCoefficients f ≠ 0) :
    (∃ z : ℂ, ‖z‖ < 1 / 2 ∧ (polynomialOfCoefficients f).eval₂ (Int.castRingHom ℂ) z = 0) →
      ∃ w : SmallWitness, CheckSmallRoot f w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 := by
  let P : Polynomial ℂ := (polynomialOfCoefficients f).map (Int.castRingHom ℂ)
  have hP0 : P ≠ 0 := by
    intro h0
    exact hf0 (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa [P] using h0))
  have hPeval : ∀ z : ℂ, P.eval z = (polynomialOfCoefficients f).eval₂ (Int.castRingHom ℂ) z :=
    fun z => Polynomial.eval_map (Int.castRingHom ℂ) z
  rintro ⟨z₀, hz₀_lt, hz₀_root⟩
  have hfin : {z : ℂ | P.eval z = 0 ∧ z ≠ z₀}.Finite := by
    refine (P.roots.toFinset.finite_toSet).subset fun z ⟨hz, _⟩ => ?_
    simp [Polynomial.mem_roots hP0, Polynomial.IsRoot.def, hz]
  have hsep : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : ℂ, P.eval z = 0 → z ≠ z₀ → ρ ≤ ‖z - z₀‖ := by
    by_cases hne : {z : ℂ | P.eval z = 0 ∧ z ≠ z₀}.Nonempty
    · obtain ⟨z₁, ⟨_, hz₁_ne⟩, hz₁_min⟩ :=
        hfin.isCompact.exists_isMinOn hne (continuous_id.sub continuous_const).norm.continuousOn
      refine ⟨‖z₁ - z₀‖, norm_pos_iff.mpr (sub_ne_zero.mpr hz₁_ne), fun z hz hne' => ?_⟩
      exact hz₁_min ⟨hz, hne'⟩
    · refine ⟨1, zero_lt_one, fun z hz hne' => (hne ⟨z, hz, hne'⟩).elim⟩
  obtain ⟨ρ, hρ_pos, hρ⟩ := hsep
  set r₀ : ℝ := min ((1 / 2 - ‖z₀‖) / 4) (ρ / 4)
  have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by linarith)
  have hr₀_bd : ‖z₀‖ + 2 * r₀ < 1 / 2 := by
    have : r₀ ≤ (1 / 2 - ‖z₀‖) / 4 := min_le_left _ _
    linarith
  have hr₀_ρ : 2 * r₀ < ρ := by
    have : r₀ ≤ ρ / 4 := min_le_right _ _
    linarith
  let A : Set ℂ := {z : ℂ | r₀ / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * r₀ / 2}
  have hA_comp : IsCompact A := by
    have hclosed : IsClosed A :=
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
    refine IsCompact.of_isClosed_subset (isCompact_closedBall z₀ (3 * r₀ / 2)) hclosed fun z hz => ?_
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2
  have hA_ne : A.Nonempty := ⟨z₀ + (r₀ : ℂ), by
    simp [A, abs_of_pos hr₀_pos]; constructor <;> linarith⟩
  obtain ⟨zₐ, hzₐ, hm_min⟩ := hA_comp.exists_isMinOn hA_ne (Polynomial.continuous P).norm.continuousOn
  have hm_pos : 0 < ‖P.eval zₐ‖ := by
    rw [norm_pos_iff]
    intro h0
    have hne' : zₐ ≠ z₀ := by
      intro heq
      have h1 : r₀ / 2 ≤ ‖zₐ - z₀‖ := hzₐ.1
      rw [heq, sub_self, norm_zero] at h1
      linarith
    have := hρ zₐ h0 hne'
    linarith [hzₐ.2]
  set m : ℝ := ‖P.eval zₐ‖
  have hcont0 : ContinuousAt (fun z => P.eval z) z₀ := (Polynomial.continuous P).continuousAt
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont0 (m / 4) (by positivity)
  set η : ℝ := min (r₀ / 8) (δ / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt (max (4 / η) (16 / r₀))
  let d : ℕ := max 4 d₀
  have hd1 : 1 ≤ d := le_trans (by norm_num) (le_max_left 4 d₀)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hd_η : 4 / (d : ℝ) < η := by
    have h1 : 4 / η < (d : ℝ) := (le_max_left _ _).trans_lt (hd₀.trans_le (by exact_mod_cast le_max_right 4 d₀))
    exact (div_lt_iff₀ hdpos).mpr (by have := (div_lt_iff₀ hη_pos).mp h1; linarith)
  have hd_r0 : 16 / (d : ℝ) < r₀ := by
    have h1 : 16 / r₀ < (d : ℝ) := (le_max_right _ _).trans_lt (hd₀.trans_le (by exact_mod_cast le_max_right 4 d₀))
    exact (div_lt_iff₀ hdpos).mpr (by have := (div_lt_iff₀ hr₀_pos).mp h1; linarith)
  let u : ℤ := Int.floor (z₀.re * (d : ℝ))
  let v : ℤ := Int.floor (z₀.im * (d : ℝ))
  let rNum : ℕ := Nat.floor (r₀ * (d : ℝ))
  have hrNum_ge1 : 1 ≤ rNum := by
    have h1 : ((1 : ℕ) : ℝ) ≤ r₀ * (d : ℝ) := by
      have := (div_lt_iff₀ hdpos).mp hd_r0
      push_cast; linarith
    exact Nat.le_floor h1
  have hr_lo : 3 * r₀ / 4 < (rNum : ℝ) / (d : ℝ) := by
    have h1 : r₀ * (d : ℝ) - 1 < (rNum : ℝ) := by linarith [Nat.lt_floor_add_one (r₀ * (d : ℝ))]
    have h2 : 16 < r₀ * (d : ℝ) := (div_lt_iff₀ hdpos).mp hd_r0
    rw [lt_div_iff₀ hdpos]; linarith
  have hr_hi : (rNum : ℝ) / (d : ℝ) ≤ r₀ := by
    rw [div_le_iff₀ hdpos]; exact Nat.floor_le (by positivity)
  let w : ℂ := ((u : ℂ) + (v : ℂ) * Complex.I) / (d : ℂ)
  have hw_close : ‖w - z₀‖ < η := by
    have hre : |w.re - z₀.re| ≤ 1 / (d : ℝ) := by
      have h1 : (u : ℝ) ≤ z₀.re * (d : ℝ) := Int.floor_le _
      have h2 : z₀.re * (d : ℝ) < (u : ℝ) + 1 := Int.lt_floor_add_one _
      have hwr : w.re = (u : ℝ) / (d : ℝ) := by simp [w]
      have hsub : w.re - z₀.re = ((u : ℝ) - z₀.re * (d : ℝ)) / (d : ℝ) := by
        rw [hwr]; field_simp [hdpos.ne']
      rw [hsub, abs_le]
      constructor
      · rw [← neg_div, div_le_div_iff_of_pos_right hdpos]; linarith
      · rw [div_le_div_iff_of_pos_right hdpos]; linarith
    have him : |w.im - z₀.im| ≤ 1 / (d : ℝ) := by
      have h1 : (v : ℝ) ≤ z₀.im * (d : ℝ) := Int.floor_le _
      have h2 : z₀.im * (d : ℝ) < (v : ℝ) + 1 := Int.lt_floor_add_one _
      have hwi : w.im = (v : ℝ) / (d : ℝ) := by simp [w]
      have hsub : w.im - z₀.im = ((v : ℝ) - z₀.im * (d : ℝ)) / (d : ℝ) := by
        rw [hwi]; field_simp [hdpos.ne']
      rw [hsub, abs_le]
      constructor
      · rw [← neg_div, div_le_div_iff_of_pos_right hdpos]; linarith
      · rw [div_le_div_iff_of_pos_right hdpos]; linarith
    have hsq : ‖w - z₀‖ ≤ |w.re - z₀.re| + |w.im - z₀.im| := by
      simpa using Complex.norm_le_abs_re_add_abs_im (w - z₀)
    have h24 : 1 / (d : ℝ) + 1 / (d : ℝ) < 4 / (d : ℝ) := by
      have hadd : (1 : ℝ) / (d : ℝ) + 1 / (d : ℝ) = 2 / (d : ℝ) := by ring
      rw [hadd]
      exact div_lt_div_of_pos_right (by norm_num) hdpos
    linarith
  have hw_r0 : ‖w - z₀‖ < r₀ / 4 := hw_close.trans_le ((min_le_left _ _).trans (by linarith))
  have hw_δ : dist w z₀ < δ := by
    rw [dist_eq_norm]
    exact hw_close.trans_le ((min_le_right _ _).trans (by linarith))
  have hPw_lt : ‖P.eval w‖ < m / 4 := by
    have := hδ hw_δ
    rw [dist_eq_norm, hPeval z₀, hz₀_root, sub_zero] at this
    exact this
  have h2r_lt_d : 2 * rNum < d := by
    have h1 : 2 * ((rNum : ℝ) / (d : ℝ)) < 1 := by linarith [norm_nonneg z₀]
    have h2 : (2 * rNum : ℝ) < (d : ℝ) := by
      have := mul_lt_mul_of_pos_right h1 hdpos
      have hrw : 2 * ((rNum : ℝ) / (d : ℝ)) * (d : ℝ) = (2 * rNum : ℝ) := by
        field_simp [hdpos.ne']
      linarith
    exact_mod_cast h2
  have hdisk_in : 4 * (u ^ 2 + v ^ 2) < ((d : ℤ) - 2 * (rNum : ℤ)) ^ 2 := by
    have hwn : ‖w‖ < 1 / 2 - (rNum : ℝ) / (d : ℝ) := by
      have htri : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (w - z₀) z₀
      linarith
    have hwn2 : 2 * (d : ℝ) * ‖w‖ < (d : ℝ) - 2 * (rNum : ℝ) := by
      have := mul_lt_mul_of_pos_left hwn (by positivity : (0 : ℝ) < 2 * (d : ℝ))
      have hrw : 2 * (d : ℝ) * (1 / 2 - (rNum : ℝ) / (d : ℝ)) = (d : ℝ) - 2 * (rNum : ℝ) := by
        field_simp [hdpos.ne']
      linarith
    have hwsq := norm_rat_pt_sq u v d hd1
    have hpow : (2 * (d : ℝ) * ‖w‖) ^ 2 < ((d : ℝ) - 2 * (rNum : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hwn2 (by positivity) (by norm_num)
    have hreal : 4 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) < ((d : ℝ) - 2 * (rNum : ℝ)) ^ 2 := by
      have heq : (2 * (d : ℝ) * ‖w‖) ^ 2 = 4 * ((d : ℝ) ^ 2 * ‖w‖ ^ 2) := by ring
      rw [heq, hwsq] at hpow
      exact hpow
    exact_mod_cast hreal
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (8 * ((polyLip f : ℝ) * (rNum : ℝ)) / (m * (d : ℝ))) (16 / (m * (d : ℝ))))
  let M : ℕ := max 1 M₀
  have hM1 : 1 ≤ M := le_max_left 1 M₀
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hMlip : 2 * (polyLip f : ℝ) * (rNum : ℝ) < (M : ℝ) * (d : ℝ) * (m / 4) := by
    have h1 : 8 * ((polyLip f : ℝ) * (rNum : ℝ)) / (m * (d : ℝ)) < (M : ℝ) :=
      (le_max_left _ _).trans_lt (hM₀.trans_le (by exact_mod_cast le_max_right 1 M₀))
    have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < m * (d : ℝ))).mp h1
    linarith
  have hMstep : 1 < (M : ℝ) * (d : ℝ) * (m / 4) := by
    have h1 : 16 / (m * (d : ℝ)) < (M : ℝ) :=
      (le_max_right _ _).trans_lt (hM₀.trans_le (by exact_mod_cast le_max_right 1 M₀))
    have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < m * (d : ℝ))).mp h1
    linarith
  let tNum : ℕ := Nat.floor ((M : ℝ) * (d : ℝ) * (m / 2))
  have htNum_ge1 : 1 ≤ tNum := Nat.le_floor (by push_cast; linarith)
  have ht_lo : (M : ℝ) * (d : ℝ) * (m / 4) < (tNum : ℝ) := by
    have := Nat.lt_floor_add_one ((M : ℝ) * (d : ℝ) * (m / 2))
    linarith
  have ht_hi : (tNum : ℝ) ≤ (M : ℝ) * (d : ℝ) * (m / 2) := Nat.floor_le (by positivity)
  refine ⟨(u, v, d, rNum, tNum, M), hd1, hrNum_ge1, htNum_ge1, hM1, h2r_lt_d, hdisk_in, ?_, ?_⟩
  · have hnsq := polyEvalHom_normSq f u v (d : ℤ) (by omega)
    dsimp only at hnsq
    have h1 : (M : ℝ) * (d : ℝ) * ‖P.eval w‖ < (tNum : ℝ) := by
      have := mul_lt_mul_of_pos_left hPw_lt (by positivity : (0 : ℝ) < (M : ℝ) * (d : ℝ))
      linarith
    have hdpow : (0 : ℝ) < (d : ℝ) ^ (f.length - 1) := pow_pos hdpos _
    have hlt : (M : ℝ) * (d : ℝ) * ((d : ℝ) ^ (f.length - 1) * ‖P.eval w‖) <
        (tNum : ℝ) * (d : ℝ) ^ (f.length - 1) := by nlinarith
    have h2 : ((M : ℝ) * (d : ℝ) * ((d : ℝ) ^ (f.length - 1) * ‖P.eval w‖)) ^ 2 <
        ((tNum : ℝ) * (d : ℝ) ^ (f.length - 1)) ^ 2 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    have hcast :
        (((M : ℤ) ^ 2 * (d : ℤ) ^ 2 *
          ((polyEvalHom f u v (d : ℤ)).1 ^ 2 + (polyEvalHom f u v (d : ℤ)).2 ^ 2) : ℤ) : ℝ) <
        (((tNum : ℤ) ^ 2 * (d : ℤ) ^ (2 * (f.length - 1)) : ℤ) : ℝ) := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_natCast,
        Int.cast_natCast, hnsq]
      push_cast
      rw [show (polynomialOfCoefficients f).eval₂ (Int.castRingHom ℂ) (((u : ℂ) + (v : ℂ) * Complex.I) / (d : ℂ)) =
          P.eval w by rw [hPeval]]
      have hr1 : ((M : ℝ) * (d : ℝ) * ((d : ℝ) ^ (f.length - 1) * ‖P.eval w‖)) ^ 2 =
          (M : ℝ) ^ 2 * (d : ℝ) ^ 2 * ((d : ℝ) ^ (f.length - 1) * ‖P.eval w‖) ^ 2 := by ring
      have hr2 : ((tNum : ℝ) * (d : ℝ) ^ (f.length - 1)) ^ 2 =
          (tNum : ℝ) ^ 2 * (d : ℝ) ^ (2 * (f.length - 1)) := by
        rw [mul_pow, ← pow_mul, mul_comm (f.length - 1) 2]
      linarith
    exact_mod_cast hcast
  · intro k _
    set s : ℤ := (k : ℤ) - (M : ℤ)
    have hval_sig : ∀ (sig : ℤ), sig = 1 ∨ sig = -1 →
        (tNum : ℝ) + 2 * (polyLip f : ℝ) * (rNum : ℝ) <
          (M : ℝ) * (d : ℝ) *
            ‖(polynomialOfCoefficients f).eval₂ (Int.castRingHom ℂ)
              ((((u : ℂ) + (v : ℂ) * Complex.I) / (d : ℂ)) +
                (((rNum : ℝ) / (d : ℝ) : ℝ) : ℂ) *
                  ((((sig * ((M : ℤ) ^ 2 - s ^ 2) : ℤ) : ℂ) +
                    ((sig * (2 * (M : ℤ) * s) : ℤ) : ℂ) * Complex.I) /
                    (((M : ℤ) ^ 2 + s ^ 2 : ℤ) : ℂ)))‖ := by
      intro sig hsig
      let ζ : ℂ :=
        (((sig * ((M : ℤ) ^ 2 - s ^ 2) : ℤ) : ℂ) +
         ((sig * (2 * (M : ℤ) * s) : ℤ) : ℂ) * Complex.I) / (((M : ℤ) ^ 2 + s ^ 2 : ℤ) : ℂ)
      have hζ1 : ‖ζ‖ = 1 := norm_stereo_sample sig hsig M hM1 s
      let z : ℂ := w + (((rNum : ℝ) / (d : ℝ) : ℝ) : ℂ) * ζ
      have hz_inA : z ∈ A := by
        have hzw : ‖z - w‖ = (rNum : ℝ) / (d : ℝ) := by
          have : z - w = (((rNum : ℝ) / (d : ℝ) : ℝ) : ℂ) * ζ := by dsimp [z]; ring
          rw [this, norm_mul, hζ1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        constructor
        · have htri : ‖z - w‖ ≤ ‖z - z₀‖ + ‖w - z₀‖ := by
            have : z - w = (z - z₀) - (w - z₀) := by ring
            rw [this]; exact norm_sub_le _ _
          linarith
        · have htri : ‖z - z₀‖ ≤ ‖z - w‖ + ‖w - z₀‖ := by
            have : z - z₀ = (z - w) + (w - z₀) := by ring
            rw [this]; exact norm_add_le _ _
          linarith
      have hPz_ge : m ≤ ‖P.eval z‖ := hm_min hz_inA
      rw [hPeval z] at hPz_ge
      have h2 : (M : ℝ) * (d : ℝ) * m ≤
          (M : ℝ) * (d : ℝ) * ‖(polynomialOfCoefficients f).eval₂ (Int.castRingHom ℂ) z‖ :=
        mul_le_mul_of_nonneg_left hPz_ge (by positivity)
      linarith
    have hpos := smallRoot_circle_pt f u v d rNum tNum M hd1 hM1 s 1 (hval_sig 1 (Or.inl rfl))
    have hneg := smallRoot_circle_pt f u v d rNum tNum M hd1 hM1 s (-1) (hval_sig (-1) (Or.inr rfl))
    refine ⟨?_, ?_⟩
    · simpa only [one_mul] using hpos
    · simpa only [neg_one_mul, ← sub_eq_add_neg] using hneg

private lemma smallRoot_sound (f : List ℤ) :
    (∃ w : SmallWitness, CheckSmallRoot f w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2) →
      ∃ z : ℂ, ‖z‖ < 1 / 2 ∧ (polynomialOfCoefficients f).eval₂ (Int.castRingHom ℂ) z = 0 := by
  let P : Polynomial ℂ := (polynomialOfCoefficients f).map (Int.castRingHom ℂ)
  have hPeval : ∀ z : ℂ, P.eval z = (polynomialOfCoefficients f).eval₂ (Int.castRingHom ℂ) z :=
    fun z => Polynomial.eval_map (Int.castRingHom ℂ) z
  rintro ⟨⟨u, v, d, rNum, tNum, M⟩, hd1, hr1, ht1, hM1, h2r, hdisk, hcenter, hcircle⟩
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have htpos : (0 : ℝ) < (tNum : ℝ) := by exact_mod_cast ht1
  let w : ℂ := ((u : ℂ) + (v : ℂ) * Complex.I) / (d : ℂ)
  let r : ℝ := (rNum : ℝ) / (d : ℝ)
  have hr_pos : 0 < r := div_pos (by exact_mod_cast hr1) hdpos
  have hball_sub : Metric.closedBall w r ⊆ Metric.ball (0 : ℂ) (1 / 2) := by
    have hwn : ‖w‖ + r < 1 / 2 := by
      have h1 : 4 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) < ((d : ℝ) - 2 * (rNum : ℝ)) ^ 2 := by
        exact_mod_cast hdisk
      have hpos_rhs : 0 < (d : ℝ) - 2 * (rNum : ℝ) := by
        have : (2 * rNum : ℝ) < (d : ℝ) := by exact_mod_cast h2r
        linarith
      have hwsq := norm_rat_pt_sq u v d hd1
      have hsq : (2 * (d : ℝ) * ‖w‖) ^ 2 < ((d : ℝ) - 2 * (rNum : ℝ)) ^ 2 := by
        have heq : (2 * (d : ℝ) * ‖w‖) ^ 2 = 4 * ((d : ℝ) ^ 2 * ‖w‖ ^ 2) := by ring
        rw [heq, hwsq]; exact h1
      have h2 : 2 * (d : ℝ) * ‖w‖ < (d : ℝ) - 2 * (rNum : ℝ) :=
        lt_of_pow_lt_pow_left₀ 2 hpos_rhs.le hsq
      dsimp [r]
      have h3 : ‖w‖ < ((d : ℝ) - 2 * (rNum : ℝ)) / (2 * (d : ℝ)) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]; linarith
      have hrw : ((d : ℝ) - 2 * (rNum : ℝ)) / (2 * (d : ℝ)) = 1 / 2 - (rNum : ℝ) / (d : ℝ) := by
        field_simp [hdpos.ne']
      linarith
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa using norm_add_le (z - w) w
    linarith
  by_contra hno
  have hno_ball : ∀ z ∈ Metric.closedBall w r, P.eval z ≠ 0 := fun z hz h0 =>
    hno ⟨z, by simpa [Metric.mem_ball, dist_zero_right] using hball_sub hz, by rwa [← hPeval]⟩
  set T : ℝ := (tNum : ℝ) / ((M : ℝ) * (d : ℝ))
  have hT_pos : 0 < T := by positivity
  have hPw_lt_T : ‖P.eval w‖ < T := by
    have hnsq := polyEvalHom_normSq f u v (d : ℤ) (by exact_mod_cast hdpos.ne')
    dsimp only at hnsq
    have h1 : (((M : ℤ) ^ 2 * (d : ℤ) ^ 2 *
        ((polyEvalHom f u v (d : ℤ)).1 ^ 2 + (polyEvalHom f u v (d : ℤ)).2 ^ 2) : ℤ) : ℝ) <
        (((tNum : ℤ) ^ 2 * (d : ℤ) ^ (2 * (f.length - 1)) : ℤ) : ℝ) := by
      exact_mod_cast hcenter
    rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_natCast,
      Int.cast_natCast, hnsq] at h1
    push_cast at h1
    rw [show (polynomialOfCoefficients f).eval₂ (Int.castRingHom ℂ) (((u : ℂ) + (v : ℂ) * Complex.I) / (d : ℂ)) =
        P.eval w by rw [hPeval]] at h1
    have hdpow : (0 : ℝ) < (d : ℝ) ^ (f.length - 1) := pow_pos hdpos _
    have hsq : ((M : ℝ) * (d : ℝ) * ((d : ℝ) ^ (f.length - 1) * ‖P.eval w‖)) ^ 2 <
        ((tNum : ℝ) * (d : ℝ) ^ (f.length - 1)) ^ 2 := by
      have hr1 : ((M : ℝ) * (d : ℝ) * ((d : ℝ) ^ (f.length - 1) * ‖P.eval w‖)) ^ 2 =
          (M : ℝ) ^ 2 * (d : ℝ) ^ 2 * ((d : ℝ) ^ (f.length - 1) * ‖P.eval w‖) ^ 2 := by ring
      have hr2 : ((tNum : ℝ) * (d : ℝ) ^ (f.length - 1)) ^ 2 =
          (tNum : ℝ) ^ 2 * (d : ℝ) ^ (2 * (f.length - 1)) := by
        rw [mul_pow, ← pow_mul, mul_comm (f.length - 1) 2]
      linarith
    have h2 : (M : ℝ) * (d : ℝ) * ((d : ℝ) ^ (f.length - 1) * ‖P.eval w‖) <
        (tNum : ℝ) * (d : ℝ) ^ (f.length - 1) :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have h3 : (M : ℝ) * (d : ℝ) * ‖P.eval w‖ < (tNum : ℝ) := by nlinarith
    dsimp [T]
    rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) * (d : ℝ)), mul_comm]
  have hsphere_ge : ∀ z ∈ frontier (Metric.ball w r), ‖(P.eval z)⁻¹‖ ≤ T⁻¹ := by
    intro z hz
    have hzw_eq : ‖z - w‖ = r := by
      have h1 : z ∈ closure (Metric.ball w r) := hz.1
      have h2 : z ∉ interior (Metric.ball w r) := hz.2
      rw [closure_ball w hr_pos.ne', Metric.mem_closedBall, dist_eq_norm] at h1
      rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_eq_norm] at h2
      linarith
    let ζ : ℂ := (z - w) / (r : ℂ)
    have hζ1 : ‖ζ‖ = 1 := by
      dsimp [ζ]
      rw [norm_div, hzw_eq, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
    obtain ⟨sgn, k, hk, hdist⟩ := exists_stereo_sample hζ1 hM1
    set s : ℤ := (k : ℤ) - (M : ℤ)
    set D : ℤ := (M : ℤ) ^ 2 + s ^ 2
    set Den : ℤ := (d : ℤ) * D
    have hDpos : (0 : ℝ) < (D : ℝ) := by dsimp [D]; push_cast; positivity
    have hDenpos : (0 : ℝ) < (Den : ℝ) := by dsimp [Den]; push_cast; positivity
    have hDenne : Den ≠ 0 := by intro h0; rw [h0] at hDenpos; simp at hDenpos
    set sig : ℤ := if sgn then 1 else -1
    have hsig : sig = 1 ∨ sig = -1 := by cases sgn <;> simp [sig]
    let ζ₀ : ℂ :=
      (((sig * ((M : ℤ) ^ 2 - s ^ 2) : ℤ) : ℂ) +
       ((sig * (2 * (M : ℤ) * s) : ℤ) : ℂ) * Complex.I) / (D : ℂ)
    have hζ₀1 : ‖ζ₀‖ = 1 := norm_stereo_sample sig hsig M hM1 s
    let z_samp : ℂ := w + (r : ℂ) * ζ₀
    have hz_samp_eq : z_samp =
        ((((u * D + sig * ((rNum : ℤ) * ((M : ℤ) ^ 2 - s ^ 2)) : ℤ) : ℂ) +
          ((v * D + sig * ((rNum : ℤ) * (2 * (M : ℤ) * s)) : ℤ) : ℂ) * Complex.I)) /
          (Den : ℂ) := by
      have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
      have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
      dsimp [z_samp, w, r, ζ₀, Den]
      push_cast
      field_simp [hDC, hdC]
      ring
    have hstrict :
        (((tNum : ℤ) + 2 * polyLip f * (rNum : ℤ)) * Den ^ (f.length - 1)) ^ 2 <
          (M : ℤ) ^ 2 * (d : ℤ) ^ 2 *
            ((polyEvalHom f (u * D + sig * ((rNum : ℤ) * ((M : ℤ) ^ 2 - s ^ 2)))
              (v * D + sig * ((rNum : ℤ) * (2 * (M : ℤ) * s))) Den).1 ^ 2 +
             (polyEvalHom f (u * D + sig * ((rNum : ℤ) * ((M : ℤ) ^ 2 - s ^ 2)))
              (v * D + sig * ((rNum : ℤ) * (2 * (M : ℤ) * s))) Den).2 ^ 2) := by
      have hc := hcircle k hk
      cases sgn
      · simpa [sig, s, D, Den, sub_eq_add_neg] using hc.2
      · simpa [sig, s, D, Den] using hc.1
    have hnsq := polyEvalHom_normSq f
      (u * D + sig * ((rNum : ℤ) * ((M : ℤ) ^ 2 - s ^ 2)))
      (v * D + sig * ((rNum : ℤ) * (2 * (M : ℤ) * s))) Den hDenne
    dsimp only at hnsq
    have hDenpow : (0 : ℝ) < (Den : ℝ) ^ (f.length - 1) := pow_pos hDenpos _
    have hlip_nn : (0 : ℝ) ≤ (polyLip f : ℝ) := by exact_mod_cast polyLip_nonneg f
    have hsamp_gt : T + (polyLip f : ℝ) * (2 * r / (M : ℝ)) < ‖P.eval z_samp‖ := by
      have h1 : (((((tNum : ℤ) + 2 * polyLip f * (rNum : ℤ)) * Den ^ (f.length - 1)) ^ 2 : ℤ) : ℝ) <
          (((M : ℤ) ^ 2 * (d : ℤ) ^ 2 *
            ((polyEvalHom f (u * D + sig * ((rNum : ℤ) * ((M : ℤ) ^ 2 - s ^ 2)))
              (v * D + sig * ((rNum : ℤ) * (2 * (M : ℤ) * s))) Den).1 ^ 2 +
             (polyEvalHom f (u * D + sig * ((rNum : ℤ) * ((M : ℤ) ^ 2 - s ^ 2)))
              (v * D + sig * ((rNum : ℤ) * (2 * (M : ℤ) * s))) Den).2 ^ 2) : ℤ) : ℝ) := by
        exact_mod_cast hstrict
      rw [Int.cast_mul, Int.cast_mul, hnsq, ← hz_samp_eq, ← hPeval z_samp] at h1
      push_cast at h1
      have hsq : (((tNum : ℝ) + 2 * (polyLip f : ℝ) * (rNum : ℝ)) * (Den : ℝ) ^ (f.length - 1)) ^ 2 <
          ((M : ℝ) * (d : ℝ) * ((Den : ℝ) ^ (f.length - 1) * ‖P.eval z_samp‖)) ^ 2 := by
        linarith [show ((M : ℝ) * (d : ℝ) * ((Den : ℝ) ^ (f.length - 1) * ‖P.eval z_samp‖)) ^ 2 =
          (M : ℝ) ^ 2 * (d : ℝ) ^ 2 * ((Den : ℝ) ^ (f.length - 1) * ‖P.eval z_samp‖) ^ 2 by ring]
      have h2 : ((tNum : ℝ) + 2 * (polyLip f : ℝ) * (rNum : ℝ)) * (Den : ℝ) ^ (f.length - 1) <
          (M : ℝ) * (d : ℝ) * ((Den : ℝ) ^ (f.length - 1) * ‖P.eval z_samp‖) :=
        lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      have h3 : (tNum : ℝ) + 2 * (polyLip f : ℝ) * (rNum : ℝ) < (M : ℝ) * (d : ℝ) * ‖P.eval z_samp‖ := by
        nlinarith
      dsimp [T, r]
      have hrw : (tNum : ℝ) / ((M : ℝ) * (d : ℝ)) + (polyLip f : ℝ) * (2 * ((rNum : ℝ) / (d : ℝ)) / (M : ℝ)) =
          ((tNum : ℝ) + 2 * (polyLip f : ℝ) * (rNum : ℝ)) / ((M : ℝ) * (d : ℝ)) := by
        field_simp [hMpos.ne', hdpos.ne']
      rw [hrw, div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) * (d : ℝ))]
      linarith
    have hz_le1 : ‖z‖ ≤ 1 := by
      have := hball_sub (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hzw_eq.le)
      rw [Metric.mem_ball, dist_zero_right] at this
      linarith
    have hzsamp_le1 : ‖z_samp‖ ≤ 1 := by
      have hmem : z_samp ∈ Metric.closedBall w r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have : z_samp - w = (r : ℂ) * ζ₀ := by dsimp [z_samp]; ring
        rw [this, norm_mul, hζ₀1, mul_one, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have := hball_sub hmem
      rw [Metric.mem_ball, dist_zero_right] at this
      linarith
    have hdiff_z : ‖z - z_samp‖ ≤ 2 * r / (M : ℝ) := by
      have h1 : z - z_samp = (r : ℂ) * (ζ - ζ₀) := by
        have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
        dsimp [z_samp, ζ]; field_simp [hrC]; ring
      rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      calc r * ‖ζ - ζ₀‖ ≤ r * (2 / (M : ℝ)) := mul_le_mul_of_nonneg_left hdist hr_pos.le
        _ = 2 * r / (M : ℝ) := by ring
    have hlip_z : ‖P.eval z_samp - P.eval z‖ ≤ (polyLip f : ℝ) * (2 * r / (M : ℝ)) := by
      rw [hPeval, hPeval]
      exact (norm_eval_sub_le f hzsamp_le1 hz_le1).trans
        (mul_le_mul_of_nonneg_left (by rwa [norm_sub_rev]) hlip_nn)
    have hPz_ge_T : T ≤ ‖P.eval z‖ := by
      have htri : ‖P.eval z_samp‖ - ‖P.eval z‖ ≤ ‖P.eval z_samp - P.eval z‖ :=
        norm_sub_norm_le _ _
      linarith
    rw [norm_inv]
    exact inv_anti₀ hT_pos hPz_ge_T
  have hdiff : DiffContOnCl ℂ (fun z : ℂ => (P.eval z)⁻¹) (Metric.ball w r) := by
    constructor
    · intro z hz
      have hnz : P.eval z ≠ 0 := hno_ball z (Metric.ball_subset_closedBall hz)
      exact ((Polynomial.differentiable P z).inv hnz).differentiableWithinAt
    · intro z hz
      rw [closure_ball w hr_pos.ne'] at hz
      have hnz : P.eval z ≠ 0 := hno_ball z hz
      exact ((Polynomial.continuous P).continuousAt.inv₀ hnz).continuousWithinAt
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball (x := w) (r := r)) hdiff hsphere_ge
    (by rw [closure_ball w hr_pos.ne']; exact Metric.mem_closedBall_self hr_pos.le)
  rw [norm_inv] at hmax
  have hPw_pos : 0 < ‖P.eval w‖ := norm_pos_iff.mpr (hno_ball w (Metric.mem_closedBall_self hr_pos.le))
  have hT_le : T ≤ ‖P.eval w‖ := (inv_le_inv₀ hPw_pos hT_pos).mp hmax
  linarith

-- ============================================================================
-- Section 5: Unit-root factorization equivalence (Gauss's Lemma)
-- ============================================================================

private lemma eligible_poly_ne_zero {a : List ℤ} (hel : Eligible a) :
    polynomialOfCoefficients a ≠ 0 := by
  intro h0
  have hl := OMA.R_mo_50022_R1_H2_R1.leading_coeff_list a
  rw [h0, Polynomial.leadingCoeff_zero] at hl
  rcases hel.1.2 with h | h
  · change 0 = listLeading a at hl; omega
  · change 0 = listLeading a at hl; omega

private lemma unitRoot_and_not_aperiodic_iff {a : List ℤ} (hel : Eligible a) :
    (UnitRoot (polynomialOfCoefficients a) ∧ ¬ AperiodicUnitRoot (polynomialOfCoefficients a)) ↔
      ∃ (g q h : List ℤ) (k m M : ℕ),
        1 ≤ k ∧ 1 ≤ m ∧
        1 ≤ (polynomialOfCoefficients g).natDegree ∧
        polynomialOfCoefficients (polyMul g q) = polynomialOfCoefficients a ∧
        polynomialOfCoefficients (polyMul g h) = polynomialOfCoefficients (xPowSubOnePow k m) ∧
        CheckNoUnitRoot q M := by
  classical
  set p := polynomialOfCoefficients a
  have hp0 : p ≠ 0 := eligible_poly_ne_zero hel
  constructor
  · rintro ⟨⟨z₁, hz₁_norm, hz₁_root⟩, hnoap⟩
    let P : Polynomial ℂ := p.map (Int.castRingHom ℂ)
    have hP0 : P ≠ 0 := by
      intro h0
      exact hp0 (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa [P] using h0))
    let S : Finset ℂ := P.roots.toFinset.filter (fun z => ‖z‖ = 1)
    have hS_ord : ∀ z ∈ S, ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
      intro z hz
      simp only [S, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hP0,
        Polynomial.IsRoot.def] at hz
      have hzr : p.eval₂ (Int.castRingHom ℂ) z = 0 := by
        simpa [P, Polynomial.eval_map] using hz.1
      by_contra hno
      push Not at hno
      exact hnoap ⟨z, hz.2, hzr, hno⟩
    choose ord hord_pos hord_eq using hS_ord
    let k : ℕ := ∏ z ∈ S.attach, ord z.1 z.2
    have hk_pos : 1 ≤ k := by
      have : 0 < k := Finset.prod_pos fun z _ => hord_pos z.1 z.2
      omega
    have hS_pow : ∀ z : ℂ, ‖z‖ = 1 → p.eval₂ (Int.castRingHom ℂ) z = 0 → z ^ k = 1 := by
      intro z hz1 hzroot
      have hzS : z ∈ S := by
        simp only [S, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hP0,
          Polynomial.IsRoot.def]
        exact ⟨by simpa [P, Polynomial.eval_map] using hzroot, hz1⟩
      have hdvd : ord z hzS ∣ k := by
        have hmem : (⟨z, hzS⟩ : {w // w ∈ S}) ∈ S.attach := Finset.mem_attach _ _
        exact Finset.dvd_prod_of_mem (fun w : {w // w ∈ S} => ord w.1 w.2) hmem
      obtain ⟨t, ht⟩ := hdvd
      rw [ht, pow_mul, hord_eq z hzS, one_pow]
    let m : ℕ := max 1 p.natDegree
    have hm1 : 1 ≤ m := le_max_left 1 _
    let fZ : Polynomial ℤ := ((X : Polynomial ℤ) ^ k - 1) ^ m
    have hfZ_monic : fZ.Monic :=
      (Polynomial.monic_X_pow_sub_C (1 : ℤ) (by omega : k ≠ 0)).pow m
    let pQ : Polynomial ℚ := p.map (Int.castRingHom ℚ)
    let fQ : Polynomial ℚ := fZ.map (Int.castRingHom ℚ)
    let G0 : Polynomial ℚ := EuclideanDomain.gcd pQ fQ
    have hpQ_ne : pQ ≠ 0 := by
      intro h0
      exact hp0 (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa [pQ] using h0))
    have hfQ_ne : fQ ≠ 0 := (hfZ_monic.map (Int.castRingHom ℚ)).ne_zero
    have hG0_ne : G0 ≠ 0 := fun h =>
      hfQ_ne (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_right pQ fQ))
    let D : ℕ := ∏ i ∈ G0.support, (G0.coeff i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ => (G0.coeff i).pos
    let G_raw : Polynomial ℤ :=
      ∑ i ∈ G0.support, C ((G0.coeff i).num * ((D / (G0.coeff i).den : ℕ) : ℤ)) * X ^ i
    have hGraw_map : G_raw.map (Int.castRingHom ℚ) = C (D : ℚ) * G0 := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      have hcoeff_raw : G_raw.coeff i =
          if G0.coeff i = 0 then 0 else (G0.coeff i).num * ((D / (G0.coeff i).den : ℕ) : ℤ) := by
        simp only [G_raw, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero]
        by_cases hi : G0.coeff i = 0 <;> simp [hi]
      rw [hcoeff_raw]
      by_cases hi : G0.coeff i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
        have hdvd : (G0.coeff i).den ∣ D :=
          Finset.dvd_prod_of_mem (fun j => (G0.coeff j).den) (Polynomial.mem_support_iff.mpr hi)
        have hden0 : ((G0.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (G0.coeff i).pos.ne'
        rw [Nat.cast_div hdvd hden0, ← mul_div_assoc, mul_comm ((G0.coeff i).num : ℚ),
          mul_div_assoc, Rat.num_div_den]
    have hGraw_ne : G_raw ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hGraw_map
      have hCne : (C (D : ℚ) : Polynomial ℚ) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (by exact_mod_cast hD_pos.ne')
      exact hG0_ne ((mul_eq_zero.mp hGraw_map.symm).resolve_left hCne)
    let G : Polynomial ℤ := G_raw.primPart
    have hG_prim : G.IsPrimitive := G_raw.isPrimitive_primPart
    have hG_eq_mul : G_raw = C G_raw.content * G := G_raw.eq_C_content_mul_primPart
    have hcont_ne : G_raw.content ≠ 0 := by
      intro h0; rw [h0, map_zero, zero_mul] at hG_eq_mul; exact hGraw_ne hG_eq_mul
    have hG_map_eq : G.map (Int.castRingHom ℚ) = C ((D : ℚ) / (G_raw.content : ℚ)) * G0 := by
      have h1 : C (D : ℚ) * G0 = C (G_raw.content : ℚ) * G.map (Int.castRingHom ℚ) := by
        have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) hG_eq_mul
        simpa [hGraw_map, Polynomial.map_mul, Polynomial.map_C] using h
      have hcq : (G_raw.content : ℚ) ≠ 0 := by exact_mod_cast hcont_ne
      have hCinv : C ((G_raw.content : ℚ)⁻¹) * (C (G_raw.content : ℚ) * G.map (Int.castRingHom ℚ)) =
          G.map (Int.castRingHom ℚ) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcq, map_one, one_mul]
      rw [← hCinv, ← h1, ← mul_assoc, ← map_mul, div_eq_inv_mul]
    have hG_assoc_dvd_G0 : G.map (Int.castRingHom ℚ) ∣ G0 := by
      have hcq : (G_raw.content : ℚ) ≠ 0 := by exact_mod_cast hcont_ne
      have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
      refine ⟨C ((G_raw.content : ℚ) / (D : ℚ)), ?_⟩
      rw [hG_map_eq, mul_comm (C ((D : ℚ) / (G_raw.content : ℚ))), mul_assoc, ← map_mul]
      have : (D : ℚ) / (G_raw.content : ℚ) * ((G_raw.content : ℚ) / (D : ℚ)) = 1 := by
        field_simp [hcq, hDq]
      rw [this, map_one, mul_one]
    have hG0_dvd_G_map : G0 ∣ G.map (Int.castRingHom ℚ) := by
      rw [hG_map_eq]; exact dvd_mul_left G0 _
    have hG_dvd_p : G ∣ p := by
      rw [hG_prim.dvd_iff_fraction_map_dvd_fraction_map ℚ]
      exact hG_assoc_dvd_G0.trans (EuclideanDomain.gcd_dvd_left pQ fQ)
    have hG_dvd_f : G ∣ fZ := by
      rw [hG_prim.dvd_iff_fraction_map_dvd_fraction_map ℚ]
      exact hG_assoc_dvd_G0.trans (EuclideanDomain.gcd_dvd_right pQ fQ)
    obtain ⟨Q, hGQ⟩ := hG_dvd_p
    obtain ⟨H, hGH⟩ := hG_dvd_f
    have hz₁_int : IsIntegral ℚ z₁ := (isIntegral_of_eligible_root hel hz₁_root).1.tower_top
    have hμ₁_dvd_G0 : minpoly ℚ z₁ ∣ G0 := by
      refine EuclideanDomain.dvd_gcd ?_ ?_
      · refine minpoly.dvd ℚ z₁ ?_
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
          ext; simp
        simpa [hcomp] using hz₁_root
      · refine minpoly.dvd ℚ z₁ ?_
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
          ext; simp
        rw [hcomp]
        dsimp [fZ]
        rw [eval₂_pow, eval₂_sub, eval₂_X_pow, eval₂_one, hS_pow z₁ hz₁_norm hz₁_root, sub_self,
          zero_pow (by omega : m ≠ 0)]
    have hG_deg1 : 1 ≤ G.natDegree := by
      have hμ_dvd : minpoly ℚ z₁ ∣ G.map (Int.castRingHom ℚ) := hμ₁_dvd_G0.trans hG0_dvd_G_map
      have hG_map_ne : G.map (Int.castRingHom ℚ) ≠ 0 := by
        intro h0
        have h1 : G0 ∣ 0 := h0 ▸ hG0_dvd_G_map
        -- Actually if G.map ℚ = 0 then hG_assoc_dvd_G0 gives 0 ∣ G0 so G0 = 0
        have h2 : (0 : Polynomial ℚ) ∣ G0 := h0 ▸ hG_assoc_dvd_G0
        exact hG0_ne (zero_dvd_iff.mp h2)
      have hdeg_le : (minpoly ℚ z₁).natDegree ≤ (G.map (Int.castRingHom ℚ)).natDegree :=
        Polynomial.natDegree_le_of_dvd hμ_dvd hG_map_ne
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at hdeg_le
      have hpos : 0 < (minpoly ℚ z₁).natDegree := minpoly.natDegree_pos hz₁_int
      omega
    have hQ_noUnit : ¬ UnitRoot Q := by
      rintro ⟨z, hz1, hzQ⟩
      have hzp : p.eval₂ (Int.castRingHom ℂ) z = 0 := by
        rw [hGQ, eval₂_mul, hzQ, mul_zero]
      have hzk : z ^ k = 1 := hS_pow z hz1 hzp
      have hz_int : IsIntegral ℚ z := (isIntegral_of_eligible_root hel hzp).1.tower_top
      set μ := minpoly ℚ z
      have hμ_deg : 1 ≤ μ.natDegree := minpoly.natDegree_pos hz_int
      have hμ_dvd_Xk : μ ∣ ((X : Polynomial ℚ) ^ k - 1) := by
        refine minpoly.dvd ℚ z ?_
        simp [hzk]
      have hμ_dvd_Q : μ ∣ Q.map (Int.castRingHom ℚ) := by
        refine minpoly.dvd ℚ z ?_
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
          ext; simp
        simpa [hcomp] using hzQ
      let e : ℕ := Nat.findGreatest (fun t => μ ^ t ∣ pQ) p.natDegree
      have he_le : e ≤ p.natDegree := Nat.findGreatest_le (P := fun t => μ ^ t ∣ pQ) p.natDegree
      have he_dvd : μ ^ e ∣ pQ :=
        Nat.findGreatest_spec (P := fun t => μ ^ t ∣ pQ) (m := 0) (Nat.zero_le _) (by rw [pow_zero]; exact one_dvd _)
      have he_dvd_f : μ ^ e ∣ fQ := by
        have h1 : μ ^ e ∣ ((X : Polynomial ℚ) ^ k - 1) ^ e := pow_dvd_pow_of_dvd hμ_dvd_Xk e
        have h2 : ((X : Polynomial ℚ) ^ k - 1) ^ e ∣ ((X : Polynomial ℚ) ^ k - 1) ^ m :=
          pow_dvd_pow _ (le_trans he_le (le_max_right 1 _))
        have hfQ_eq : fQ = ((X : Polynomial ℚ) ^ k - 1) ^ m := by
          simp [fQ, fZ]
        rw [hfQ_eq]
        exact h1.trans h2
      have he_dvd_G : μ ^ e ∣ G.map (Int.castRingHom ℚ) :=
        (EuclideanDomain.dvd_gcd he_dvd he_dvd_f).trans hG0_dvd_G_map
      have he1_dvd_pQ : μ ^ (e + 1) ∣ pQ := by
        have hpQ_mul : pQ = G.map (Int.castRingHom ℚ) * Q.map (Int.castRingHom ℚ) := by
          simp [pQ, hGQ]
        rw [hpQ_mul, pow_succ]
        exact mul_dvd_mul he_dvd_G hμ_dvd_Q
      have he1_le : e + 1 ≤ p.natDegree := by
        have h1 := Polynomial.natDegree_le_of_dvd he1_dvd_pQ hpQ_ne
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at h1
        have : e + 1 ≤ (e + 1) * μ.natDegree := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have := Nat.le_findGreatest (P := fun t => μ ^ t ∣ pQ) he1_le he1_dvd_pQ
      omega
    obtain ⟨g, hg⟩ := poly_of_list_exists G
    obtain ⟨q, hq⟩ := poly_of_list_exists Q
    obtain ⟨h, hh⟩ := poly_of_list_exists H
    obtain ⟨M, hM⟩ := (noUnitRoot_iff_exists_check q).mp (by rwa [hq])
    refine ⟨g, q, h, k, m, M, hk_pos, hm1, by rwa [hg], ?_, ?_, hM⟩
    · rw [poly_polyMul, hg, hq, ← hGQ]
    · rw [poly_polyMul, poly_xPowSubOnePow (by omega : 0 < k), hg, hh, ← hGH]
  · rintro ⟨g, q, h, k, m, M, hk1, hm1, hg_deg, hmul_p, hmul_x, hcheck_q⟩
    have hq_no : ¬ UnitRoot (polynomialOfCoefficients q) :=
      (noUnitRoot_iff_exists_check q).mpr ⟨M, hcheck_q⟩
    rw [poly_polyMul] at hmul_p hmul_x
    rw [poly_xPowSubOnePow (by omega : 0 < k)] at hmul_x
    set G := polynomialOfCoefficients g
    set Q := polynomialOfCoefficients q
    have hG_degC : 0 < (G.map (Int.castRingHom ℂ)).degree := by
      have hG0 : G ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hg_deg; omega
      have hGC0 : G.map (Int.castRingHom ℂ) ≠ 0 := by
        intro h0
        exact hG0 (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using h0))
      rw [Polynomial.degree_eq_natDegree hGC0, Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
      exact_mod_cast hg_deg
    obtain ⟨z₀, hz₀⟩ := Complex.exists_root hG_degC
    rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hz₀
    have hG_pow : ∀ z : ℂ, G.eval₂ (Int.castRingHom ℂ) z = 0 → z ^ k = 1 := by
      intro z hz
      have h1 := congrArg (fun r : Polynomial ℤ => r.eval₂ (Int.castRingHom ℂ) z) hmul_x
      simp only [eval₂_mul, hz, zero_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_one] at h1
      have h2 : z ^ k - 1 = 0 := eq_zero_of_pow_eq_zero h1.symm
      exact sub_eq_zero.mp h2
    have hz₀_pow : z₀ ^ k = 1 := hG_pow z₀ hz₀
    have hz₀_norm : ‖z₀‖ = 1 := by
      have h1 : ‖z₀‖ ^ k = 1 := by rw [← norm_pow, hz₀_pow, norm_one]
      have hne : k ≠ 0 := by omega
      rcases lt_trichotomy ‖z₀‖ 1 with hlt | heq | hgt
      · have : ‖z₀‖ ^ k < 1 ^ k := pow_lt_pow_left₀ hlt (norm_nonneg z₀) hne
        simp [h1] at this
      · exact heq
      · have : 1 ^ k < ‖z₀‖ ^ k := pow_lt_pow_left₀ hgt zero_le_one hne
        simp [h1] at this
    have hz₀_p : p.eval₂ (Int.castRingHom ℂ) z₀ = 0 := by
      rw [← hmul_p, eval₂_mul, hz₀, zero_mul]
    refine ⟨⟨z₀, hz₀_norm, hz₀_p⟩, ?_⟩
    rintro ⟨z, hz1, hzp, hno⟩
    rw [← hmul_p, eval₂_mul, mul_eq_zero] at hzp
    rcases hzp with hzG | hzQ
    · exact hno k (by omega) (hG_pow z hzG)
    · exact hq_no ⟨z, hz1, hzQ⟩

-- ============================================================================
-- Section 6: Final REPred assembly
-- ============================================================================

private lemma primrecPred_natDegree_ge_one :
    PrimrecPred (fun g : List ℤ => 1 ≤ (polynomialOfCoefficients g).natDegree) := by
  have hiff : ∀ g : List ℤ,
      1 ≤ (polynomialOfCoefficients g).natDegree ↔
        ∃ k < g.length, 1 ≤ k ∧ g.getD k 0 ≠ 0 := by
    intro g
    constructor
    · intro h
      have hne : polynomialOfCoefficients g ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at h; omega
      have hlc : (polynomialOfCoefficients g).coeff (polynomialOfCoefficients g).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hne
      rw [coeff_list] at hlc
      have hlt : (polynomialOfCoefficients g).natDegree < g.length := by
        by_contra hge
        have : g.getD (polynomialOfCoefficients g).natDegree 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hge)]
        exact hlc this
      exact ⟨(polynomialOfCoefficients g).natDegree, hlt, h, hlc⟩
    · rintro ⟨k, _, hk1, hne⟩
      rw [← coeff_list] at hne
      exact hk1.trans (Polynomial.le_natDegree_of_ne_zero hne)
  have hiff2 : (fun g : List ℤ => 1 ≤ (polynomialOfCoefficients g).natDegree) =
      fun g => ¬ ∀ k < g.length, ¬ (1 ≤ k ∧ g.getD k 0 ≠ 0) := by
    funext g
    rw [hiff g]
    apply propext
    push Not
    simp
  rw [hiff2]
  refine (primrecPred_forall_lt primrec_list_length ?_).not
  exact ((Primrec.nat_le.comp (Primrec.const 1) Primrec.snd).and
    (Primrec.eq.comp (primrec_list_getD_int.comp Primrec.fst Primrec.snd) (Primrec.const (0 : ℤ))).not).not

private abbrev FullWitness :=
  (List ℤ × List ℤ × List ℤ × ℕ × ℕ × ℕ) × (Bool × SmallWitness)

private def CheckFull (a : List ℤ) (w : FullWitness) : Prop :=
  let g := w.1.1
  let q := w.1.2.1
  let h := w.1.2.2.1
  let k := w.1.2.2.2.1
  let m := w.1.2.2.2.2.1
  let M := w.1.2.2.2.2.2
  let useRev := w.2.1
  let sw := w.2.2
  Eligible a ∧
  1 ≤ k ∧ 1 ≤ m ∧
  1 ≤ (polynomialOfCoefficients g).natDegree ∧
  polynomialOfCoefficients (polyMul g q) = polynomialOfCoefficients a ∧
  polynomialOfCoefficients (polyMul g h) = polynomialOfCoefficients (xPowSubOnePow k m) ∧
  CheckNoUnitRoot q M ∧
  ((useRev = false ∧ CheckSmallRoot a sw.1 sw.2.1 sw.2.2.1 sw.2.2.2.1 sw.2.2.2.2.1 sw.2.2.2.2.2) ∨
   (useRev = true ∧ CheckSmallRoot (polyRevTrim a) sw.1 sw.2.1 sw.2.2.1 sw.2.2.2.1 sw.2.2.2.2.1 sw.2.2.2.2.2))

private lemma primrecPred_checkFull :
    PrimrecPred (fun p : List ℤ × FullWitness => CheckFull p.1 p.2) := by
  unfold CheckFull
  have ha : Primrec (fun p : List ℤ × FullWitness => p.1) := Primrec.fst
  have hg : Primrec (fun p : List ℤ × FullWitness => p.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hq : Primrec (fun p : List ℤ × FullWitness => p.2.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hh : Primrec (fun p : List ℤ × FullWitness => p.2.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  have hk : Primrec (fun p : List ℤ × FullWitness => p.2.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
  have hm : Primrec (fun p : List ℤ × FullWitness => p.2.1.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))))
  have hM : Primrec (fun p : List ℤ × FullWitness => p.2.1.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))))
  have hrev : Primrec (fun p : List ℤ × FullWitness => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hsw : Primrec (fun p : List ℤ × FullWitness => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  refine (primrecPred_eligible.comp ha).and ?_
  refine (Primrec.nat_le.comp (Primrec.const 1) hk).and ?_
  refine (Primrec.nat_le.comp (Primrec.const 1) hm).and ?_
  refine (primrecPred_natDegree_ge_one.comp hg).and ?_
  refine (primrecRel_poly_eq.comp (primrec_polyMul.comp hg hq) ha).and ?_
  refine (primrecRel_poly_eq.comp (primrec_polyMul.comp hg hh) (primrec_xPowSubOnePow.comp hk hm)).and ?_
  refine (primrecPred_checkNoUnitRoot.comp (Primrec.pair hq hM)).and ?_
  exact ((Primrec.eq.comp hrev (Primrec.const false)).and
      (primrecPred_checkSmallRoot.comp (Primrec.pair ha hsw))).or
    ((Primrec.eq.comp hrev (Primrec.const true)).and
      (primrecPred_checkSmallRoot.comp (Primrec.pair (primrec_polyRevTrim.comp ha) hsw)))

private lemma target_iff_exists_checkFull (a : List ℤ) :
    (Eligible a ∧ UnitRoot (polynomialOfCoefficients a) ∧
      ¬ AperiodicUnitRoot (polynomialOfCoefficients a) ∧
      OffCircleRoot (polynomialOfCoefficients a) ∧
      ¬ Annulus (polynomialOfCoefficients a)) ↔
      ∃ w : FullWitness, CheckFull a w := by
  constructor
  · rintro ⟨hel, hu, hnap, ho, hna⟩
    obtain ⟨g, q, h, k, m, M, hk1, hm1, hgd, hp1, hp2, hchk⟩ :=
      (unitRoot_and_not_aperiodic_iff hel).mp ⟨hu, hnap⟩
    obtain ⟨z, hzlt, hzp | hzrev⟩ := (not_annulus_iff_strict hel).mp ⟨ho, hna⟩
    · obtain ⟨sw, hsw⟩ := smallRoot_complete (eligible_poly_ne_zero hel) ⟨z, hzlt, hzp⟩
      exact ⟨((g, q, h, k, m, M), (false, sw)), hel, hk1, hm1, hgd, hp1, hp2, hchk,
        Or.inl ⟨rfl, hsw⟩⟩
    · have hrev0 : polynomialOfCoefficients (polyRevTrim a) ≠ 0 := by
        intro h0
        have hc0 := (polyRevTrim_spec hel).1
        rw [h0, Polynomial.coeff_zero] at hc0
        rcases hel.1.2 with h1 | h1 <;> omega
      obtain ⟨sw, hsw⟩ := smallRoot_complete hrev0 ⟨z, hzlt, hzrev⟩
      exact ⟨((g, q, h, k, m, M), (true, sw)), hel, hk1, hm1, hgd, hp1, hp2, hchk,
        Or.inr ⟨rfl, hsw⟩⟩
  · rintro ⟨⟨⟨g, q, h, k, m, M⟩, ⟨useRev, sw⟩⟩, hel, hk1, hm1, hgd, hp1, hp2, hchk, hsm⟩
    have ⟨hu, hnap⟩ := (unitRoot_and_not_aperiodic_iff hel).mpr ⟨g, q, h, k, m, M, hk1, hm1, hgd, hp1, hp2, hchk⟩
    have ⟨ho, hna⟩ : OffCircleRoot (polynomialOfCoefficients a) ∧ ¬ Annulus (polynomialOfCoefficients a) := by
      rw [not_annulus_iff_strict hel]
      rcases hsm with ⟨_, hsw⟩ | ⟨_, hsw⟩
      · obtain ⟨z, hzlt, hzr⟩ := smallRoot_sound a ⟨sw, hsw⟩
        exact ⟨z, hzlt, Or.inl hzr⟩
      · obtain ⟨z, hzlt, hzr⟩ := smallRoot_sound (polyRevTrim a) ⟨sw, hsw⟩
        exact ⟨z, hzlt, Or.inr hzr⟩
    exact ⟨hel, hu, hnap, ho, hna⟩

end OMA.Proof_mo_50022_H4_H2

theorem OMA.solution : OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
  classical
  unfold OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2
  change REPred (fun a : List ℤ =>
    OMA.Proof_mo_50022_H4_H2.Eligible a ∧
    OMA.Proof_mo_50022_H4_H2.UnitRoot (polynomialOfCoefficients a) ∧
    ¬ OMA.Proof_mo_50022_H4_H2.AperiodicUnitRoot (polynomialOfCoefficients a) ∧
    OMA.Proof_mo_50022_H4_H2.OffCircleRoot (polynomialOfCoefficients a) ∧
    ¬ OMA.Proof_mo_50022_H4_H2.Annulus (polynomialOfCoefficients a))
  have heq : (fun a : List ℤ =>
      OMA.Proof_mo_50022_H4_H2.Eligible a ∧
      OMA.Proof_mo_50022_H4_H2.UnitRoot (polynomialOfCoefficients a) ∧
      ¬ OMA.Proof_mo_50022_H4_H2.AperiodicUnitRoot (polynomialOfCoefficients a) ∧
      OMA.Proof_mo_50022_H4_H2.OffCircleRoot (polynomialOfCoefficients a) ∧
      ¬ OMA.Proof_mo_50022_H4_H2.Annulus (polynomialOfCoefficients a)) =
      fun a => ∃ w : OMA.Proof_mo_50022_H4_H2.FullWitness, OMA.Proof_mo_50022_H4_H2.CheckFull a w := by
    funext a
    exact propext (OMA.Proof_mo_50022_H4_H2.target_iff_exists_checkFull a)
  rw [heq]
  exact OMA.Proof_mo_50022_H4_H2.rePred_exists_of_primrecPred
    OMA.Proof_mo_50022_H4_H2.primrecPred_checkFull
