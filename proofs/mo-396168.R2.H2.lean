import OMAReductions.R_mo_396168_R2
import Mathlib

-- Step mo-396168.R2.H2: long exact sequence transfer of ZeroHom for short exact sequences of vector bundles
-- Credit: @benfavre

noncomputable section

namespace OMA_mo_396168_H2

open OMA.S_mo_396168 MvPolynomial Matrix

/-! ### Part 1: Regular functions, homogeneity, and pullback to affine charts -/

private lemma eval_smul_of_isHomogeneous {m d : ℕ} (P : MvPolynomial (Fin m) ℂ)
    (hP : P.IsHomogeneous d) (c : ℂ) (x : Coord m) :
    eval (c • x) P = c ^ d * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ i, s i = d := by
    have hcoeff : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have h := hP hcoeff
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  have hprod : (∏ i : Fin m, (c • x) i ^ s i) = c ^ d * ∏ i : Fin m, x i ^ s i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

private lemma smul_mem_projectiveClosure {m n : ℕ} {a : Fin m → Fin n → ℤ}
    {x : Coord m} (hx : x ∈ ProjectiveClosure a) {c : ℂ} (hc : c ≠ 0) :
    c • x ∈ ProjectiveClosure a := by
  refine ⟨?_, fun d f hf horb => ?_⟩
  · intro h0
    apply hx.1
    funext i
    have hi := congrFun h0 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hc
  · rw [eval_smul_of_isHomogeneous f hf c x, hx.2 d f hf horb, mul_zero]

private lemma reg_const {m : ℕ} (U : Set (Coord m)) (c : ℂ) :
    Reg U (fun _ => c) := by
  intro x _
  refine ⟨0, C c, 1, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, fun y _ _ => by simp⟩

private lemma reg_zero {m : ℕ} (U : Set (Coord m)) : Reg U (fun _ => 0) :=
  reg_const U 0

private lemma reg_neg {m : ℕ} {U : Set (Coord m)} {f : Coord m → ℂ} (hf : Reg U f) :
    Reg U (fun x => -f x) := by
  intro x hx
  obtain ⟨d, P, Q, hP, hQ, hQx, hEq⟩ := hf x hx
  refine ⟨d, -P, Q, hP.neg, hQ, hQx, fun y hy hQy => ?_⟩
  simp [hEq y hy hQy]

private lemma reg_add {m : ℕ} {U : Set (Coord m)} {f g : Coord m → ℂ}
    (hf : Reg U f) (hg : Reg U g) : Reg U (fun x => f x + g x) := by
  intro x hx
  obtain ⟨d1, P1, Q1, hP1, hQ1, hQ1x, hEq1⟩ := hf x hx
  obtain ⟨d2, P2, Q2, hP2, hQ2, hQ2x, hEq2⟩ := hg x hx
  refine ⟨d1 + d2, P1 * Q2 + P2 * Q1, Q1 * Q2,
    (hP1.mul hQ2).add (by simpa [add_comm] using hP2.mul hQ1),
    hQ1.mul hQ2, by simp [hQ1x, hQ2x], fun y hy hQy => ?_⟩
  simp only [map_mul, map_add] at hQy ⊢
  have h1 : eval y Q1 ≠ 0 := left_ne_zero_of_mul hQy
  have h2 : eval y Q2 ≠ 0 := right_ne_zero_of_mul hQy
  have e1 := hEq1 y hy h1
  have e2 := hEq2 y hy h2
  calc (f y + g y) * (eval y Q1 * eval y Q2)
      = (f y * eval y Q1) * eval y Q2 + (g y * eval y Q2) * eval y Q1 := by ring
    _ = eval y P1 * eval y Q2 + eval y P2 * eval y Q1 := by rw [e1, e2]

private lemma reg_mul {m : ℕ} {U : Set (Coord m)} {f g : Coord m → ℂ}
    (hf : Reg U f) (hg : Reg U g) : Reg U (fun x => f x * g x) := by
  intro x hx
  obtain ⟨d1, P1, Q1, hP1, hQ1, hQ1x, hEq1⟩ := hf x hx
  obtain ⟨d2, P2, Q2, hP2, hQ2, hQ2x, hEq2⟩ := hg x hx
  refine ⟨d1 + d2, P1 * P2, Q1 * Q2, hP1.mul hP2, hQ1.mul hQ2,
    by simp [hQ1x, hQ2x], fun y hy hQy => ?_⟩
  simp only [map_mul] at hQy ⊢
  have h1 : eval y Q1 ≠ 0 := left_ne_zero_of_mul hQy
  have h2 : eval y Q2 ≠ 0 := right_ne_zero_of_mul hQy
  calc (f y * g y) * (eval y Q1 * eval y Q2)
      = (f y * eval y Q1) * (g y * eval y Q2) := by ring
    _ = eval y P1 * eval y P2 := by rw [hEq1 y hy h1, hEq2 y hy h2]

private lemma reg_sum {m : ℕ} {ι : Type*} {U : Set (Coord m)} (s : Finset ι)
    (f : ι → Coord m → ℂ) (hf : ∀ i ∈ s, Reg U (f i)) :
    Reg U (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using reg_zero U
  | insert a s ha ih =>
    have h1 : Reg U (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Reg U (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using reg_add h1 h2

private lemma reg_mono {m : ℕ} {U V : Set (Coord m)} (hVU : V ⊆ U)
    {f : Coord m → ℂ} (hf : Reg U f) : Reg V f := by
  intro x hx
  obtain ⟨d, P, Q, hP, hQ, hQx, hEq⟩ := hf x (hVU hx)
  exact ⟨d, P, Q, hP, hQ, hQx, fun y hy hQy => hEq y (hVU hy) hQy⟩

private lemma regMat_mono {m r s : ℕ} {U V : Set (Coord m)} (hVU : V ⊆ U)
    {f : Coord m → Mat r s} (hf : RegMat U f) : RegMat V f :=
  fun i j => reg_mono hVU (hf i j)

private lemma regMat_zero {m r s : ℕ} (U : Set (Coord m)) :
    RegMat U (fun _ : Coord m => (0 : Mat r s)) :=
  fun _ _ => reg_zero U

private lemma regMat_add {m r s : ℕ} {U : Set (Coord m)} {A B : Coord m → Mat r s}
    (hA : RegMat U A) (hB : RegMat U B) : RegMat U (fun x => A x + B x) :=
  fun i j => reg_add (hA i j) (hB i j)

private lemma regMat_sub {m r s : ℕ} {U : Set (Coord m)} {A B : Coord m → Mat r s}
    (hA : RegMat U A) (hB : RegMat U B) : RegMat U (fun x => A x - B x) :=
  fun i j => by
    simpa [sub_eq_add_neg] using reg_add (hA i j) (reg_neg (hB i j))

private lemma regMat_smul {m r s : ℕ} {U : Set (Coord m)} (c : ℂ) {A : Coord m → Mat r s}
    (hA : RegMat U A) : RegMat U (fun x => c • A x) :=
  fun i j => reg_mul (reg_const U c) (hA i j)

private lemma regMat_mul {m r s t : ℕ} {U : Set (Coord m)}
    {A : Coord m → Mat r s} {B : Coord m → Mat s t}
    (hA : RegMat U A) (hB : RegMat U B) : RegMat U (fun x => A x * B x) := by
  intro i j
  change Reg U (fun x => ∑ k : Fin s, A x i k * B x k j)
  exact reg_sum Finset.univ _ fun k _ => reg_mul (hA i k) (hB k j)

private lemma reg_smul_invariant {m : ℕ} {U : Set (Coord m)}
    (hcone : ∀ x ∈ U, ∀ c : ℂ, c ≠ 0 → c • x ∈ U)
    {f : Coord m → ℂ} (hf : Reg U f) {x : Coord m} (hx : x ∈ U)
    {c : ℂ} (hc : c ≠ 0) : f (c • x) = f x := by
  obtain ⟨d, P, Q, hP, hQ, hQx, hEq⟩ := hf x hx
  have hQcx : eval (c • x) Q ≠ 0 := by
    rw [eval_smul_of_isHomogeneous Q hQ c x]
    exact mul_ne_zero (pow_ne_zero d hc) hQx
  have h1 := hEq (c • x) (hcone x hx c hc) hQcx
  have h2 := hEq x hx hQx
  rw [eval_smul_of_isHomogeneous Q hQ c x, eval_smul_of_isHomogeneous P hP c x] at h1
  have h3 : f (c • x) * (c ^ d * eval x Q) = f x * (c ^ d * eval x Q) := by
    calc f (c • x) * (c ^ d * eval x Q) = c ^ d * eval x P := h1
      _ = c ^ d * (f x * eval x Q) := by rw [h2]
      _ = f x * (c ^ d * eval x Q) := by ring
  exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero d hc) hQx) h3

private lemma eval_comp_polyMap {m n : ℕ} {g : Coord n → Coord m}
    (hg : PolyMap g) (P : MvPolynomial (Fin m) ℂ) :
    ∃ R : MvPolynomial (Fin n) ℂ, ∀ t : Coord n, eval (g t) P = eval t R := by
  choose G hG using hg
  refine ⟨bind₁ G P, fun t => ?_⟩
  have h1 := MvPolynomial.aeval_bind₁ (R := ℂ) (S := ℂ) t G P
  simp only [aeval_eq_eval] at h1
  rw [h1]
  congr 2
  funext i
  exact hG i t

private lemma reg_pullback_poly {m n : ℕ} {U : Set (Coord m)}
    {g : Coord n → Coord m} (hg : PolyMap g) (hgU : ∀ t, g t ∈ U)
    {h : Coord m → ℂ} (hh : Reg U h) :
    ∃ R : MvPolynomial (Fin n) ℂ, ∀ t : Coord n, h (g t) = eval t R := by
  have hloc : ∀ t : Coord n, ∃ P Q : MvPolynomial (Fin n) ℂ,
      eval t Q ≠ 0 ∧ ∀ s : Coord n, eval s Q ≠ 0 → h (g s) * eval s Q = eval s P := by
    intro t
    obtain ⟨d, P0, Q0, _, _, hQ0t, hEq0⟩ := hh (g t) (hgU t)
    obtain ⟨P, hP⟩ := eval_comp_polyMap hg P0
    obtain ⟨Q, hQ⟩ := eval_comp_polyMap hg Q0
    refine ⟨P, Q, by rwa [← hQ t], fun s hQs => ?_⟩
    rw [← hQ s, ← hP s]
    exact hEq0 (g s) (hgU s) (by rwa [hQ s])
  choose P Q hQt hEq using hloc
  have hAll : ∀ t s : Coord n, h (g s) * eval s (Q t) = eval s (P t) := by
    intro t s
    by_cases hts : eval s (Q t) = 0
    · rw [hts, mul_zero]
      have hD0 : ∀ y : Coord n, eval y ((P t * Q s - P s * Q t) * Q t * Q s) = 0 := by
        intro y
        by_cases h1 : eval y (Q t) = 0
        · simp [h1]
        · by_cases h2 : eval y (Q s) = 0
          · simp [h2]
          · have e1 := hEq t y h1
            have e2 := hEq s y h2
            simp only [map_mul, map_sub]
            linear_combination (e2 * eval y (Q t) - e1 * eval y (Q s)) * eval y (Q t) * eval y (Q s)
      have hDpoly : (P t * Q s - P s * Q t) * Q t * Q s = 0 := by
        apply MvPolynomial.funext
        intro y
        simpa using hD0 y
      have hQt0 : Q t ≠ 0 := fun h0 => hQt t (by simp [h0])
      have hQs0 : Q s ≠ 0 := fun h0 => hQt s (by simp [h0])
      have hDiff : P t * Q s - P s * Q t = 0 := by
        rcases mul_eq_zero.mp hDpoly with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact h1
          · exact absurd h2 hQt0
        · exact absurd h3 hQs0
      have hEv := congrArg (eval s) hDiff
      simp only [map_sub, map_mul, map_zero, hts, mul_zero, sub_zero] at hEv
      exact (mul_eq_zero.mp hEv).resolve_right (hQt s) |>.symm
    · exact hEq t s hts
  let I : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range Q)
  have hZL : MvPolynomial.zeroLocus ℂ I = ∅ := by
    ext t
    simp only [Set.mem_empty_iff_false, iff_false, MvPolynomial.mem_zeroLocus_iff]
    intro ht
    have hmem : Q t ∈ I := Ideal.subset_span ⟨t, rfl⟩
    have := ht (Q t) hmem
    exact hQt t (by simpa [aeval_eq_eval] using this)
  have hOneRad : (1 : MvPolynomial (Fin n) ℂ) ∈ I.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I, hZL,
      MvPolynomial.vanishingIdeal_empty]
    trivial
  obtain ⟨k, hk⟩ := hOneRad
  rw [one_pow] at hk
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hk
  obtain ⟨c, hc⟩ := hk
  refine ⟨∑ t ∈ c.support, c t * P t, fun s => ?_⟩
  have hsum1 : ∑ t ∈ c.support, eval s (c t) * eval s (Q t) = 1 := by
    have h1 := congrArg (eval s) hc
    simp only [Finsupp.sum, smul_eq_mul, map_sum, map_mul, map_one] at h1
    exact h1
  calc h (g s) = h (g s) * 1 := (mul_one _).symm
    _ = h (g s) * ∑ t ∈ c.support, eval s (c t) * eval s (Q t) := by rw [hsum1]
    _ = ∑ t ∈ c.support, eval s (c t) * (h (g s) * eval s (Q t)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ t ∈ c.support, eval s (c t) * eval s (P t) := by
        refine Finset.sum_congr rfl fun t _ => by rw [hAll t s]
    _ = eval s (∑ t ∈ c.support, c t * P t) := by
        simp only [map_sum, map_mul]

private lemma reg_of_poly_scaled {m n : ℕ} (X : Set (Coord m)) (ui : Fin m)
    {f : Coord m → Coord n} (hf : PolyMap f) (R : MvPolynomial (Fin n) ℂ) :
    Reg {x ∈ X | x ui ≠ 0} (fun x => eval (f ((x ui)⁻¹ • x)) R) := by
  obtain ⟨S, hS⟩ := eval_comp_polyMap hf R
  let d : ℕ := S.totalDegree
  let Q : MvPolynomial (Fin m) ℂ := (MvPolynomial.X ui : MvPolynomial (Fin m) ℂ) ^ d
  let P : MvPolynomial (Fin m) ℂ :=
    ∑ s ∈ S.support, monomial s (S.coeff s) * (MvPolynomial.X ui) ^ (d - s.sum (fun _ k => k))
  have hQhom : Q.IsHomogeneous d := by
    simpa [Q] using (isHomogeneous_X ℂ ui).pow d
  have hPhom : P.IsHomogeneous d := by
    apply MvPolynomial.IsHomogeneous.sum
    intro s hs
    have hle : s.sum (fun _ k => k) ≤ d :=
      Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ e => e) hs
    have hm : (monomial s (S.coeff s)).IsHomogeneous (s.sum fun _ k => k) :=
      isHomogeneous_monomial (S.coeff s) (by rfl)
    have hx : ((MvPolynomial.X ui : MvPolynomial (Fin m) ℂ) ^ (d - s.sum (fun _ k => k))).IsHomogeneous
        (d - s.sum (fun _ k => k)) := by
      simpa using (isHomogeneous_X ℂ ui).pow (d - s.sum (fun _ k => k))
    simpa [Nat.add_sub_of_le hle] using hm.mul hx
  intro x hx
  refine ⟨d, P, Q, hPhom, hQhom, ?_, fun y hy _ => ?_⟩
  · simp [Q, hx.2]
  · dsimp only
    rw [hS ((y ui)⁻¹ • y)]
    have hy0 : y ui ≠ 0 := hy.2
    simp only [Q, P, map_pow, eval_X, map_sum, map_mul, eval_monomial]
    rw [eval_eq', Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hle : s.sum (fun _ k => k) ≤ d :=
      Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ e => e) hs
    have hdeg : ∑ j : Fin m, s j = s.sum (fun _ k => k) := by
      rw [Finsupp.sum_fintype]
      intro _; rfl
    have hprod : (∏ j : Fin m, ((y ui)⁻¹ • y) j ^ s j) =
        (y ui)⁻¹ ^ (s.sum fun _ k => k) * ∏ j : Fin m, y j ^ s j := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, hdeg]
    have hpow : (y ui)⁻¹ ^ (s.sum fun _ k => k) * (y ui) ^ d =
        (y ui) ^ (d - s.sum fun _ k => k) := by
      have hd : d = (s.sum fun _ k => k) + (d - s.sum fun _ k => k) := (Nat.add_sub_of_le hle).symm
      conv_lhs => rw [hd, pow_add]
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hy0, one_pow, one_mul]
    have hfinprod : (s.prod fun j k => y j ^ k) = ∏ j : Fin m, y j ^ s j := by
      rw [Finsupp.prod_fintype]
      intro _; exact pow_zero _
    rw [hprod, hfinprod]
    calc S.coeff s * ((y ui)⁻¹ ^ (s.sum fun _ k => k) * ∏ j : Fin m, y j ^ s j) * y ui ^ d
        = S.coeff s * (∏ j : Fin m, y j ^ s j) * ((y ui)⁻¹ ^ (s.sum fun _ k => k) * y ui ^ d) := by ring
      _ = S.coeff s * (∏ j : Fin m, y j ^ s j) * y ui ^ (d - s.sum fun _ k => k) := by rw [hpow]

/-! ### Part 2: Global polynomial and regular inverses via Nullstellensatz -/

private lemma exists_nonvanishing_minor {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ)
    (hinj : Function.Injective A.mulVec) :
    ∃ σ : Fin q → Fin p, (A.submatrix σ id).det ≠ 0 := by
  have hspan : Submodule.span ℂ (Set.range A) = ⊤ := by
    rw [eq_top_iff]
    by_contra hne
    have hlt : Submodule.span ℂ (Set.range A) < ⊤ := lt_top_iff_ne_top.mpr fun h => hne (le_of_eq h.symm)
    obtain ⟨φ, hφ0, hφker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    let v : Fin q → ℂ := fun j => φ (Pi.single j 1)
    have hv0 : v ≠ 0 := by
      intro hv
      apply hφ0
      apply LinearMap.ext
      intro w
      have hw : w = ∑ j : Fin q, w j • Pi.single j (1 : ℂ) := by
        ext k
        simp [Pi.single_apply]
      rw [hw, map_sum]
      simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : v j = 0 := congrFun hv j
      simp [v] at hj
      simp [hj]
    have hAv : A.mulVec v = 0 := by
      ext r
      have hmem : A r ∈ LinearMap.ker φ := hφker (Submodule.subset_span ⟨r, rfl⟩)
      have h0 : φ (A r) = 0 := hmem
      have hrow : A r = ∑ j : Fin q, A r j • Pi.single j (1 : ℂ) := by
        ext k
        simp [Pi.single_apply]
      rw [hrow, map_sum] at h0
      simpa [Matrix.mulVec, dotProduct, v, smul_eq_mul] using h0
    exact hv0 (hinj (hAv.trans (Matrix.mulVec_zero A).symm))
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent ℂ (Set.range A)
  rw [hspan] at hs_span
  let b : Module.Basis s ℂ (Fin q → ℂ) :=
    Module.Basis.mk hs_ind (by rw [Subtype.range_coe, hs_span])
  have : Fintype s := Set.Finite.fintype (Set.finite_range A |>.subset hs_sub)
  have hcard : Fintype.card s = q := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi_fintype] at h1
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h1
    exact h1.symm
  let e : Fin q ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hchoose : ∀ k : Fin q, ∃ r : Fin p, A r = (e k).1 := fun k => hs_sub (e k).2
  choose σ hσ using hchoose
  refine ⟨σ, ?_⟩
  have hind : LinearIndependent ℂ (fun k : Fin q => A (σ k)) := by
    have h1 : LinearIndependent ℂ (fun k : Fin q => (e k).1) := hs_ind.comp e e.injective
    simpa [hσ] using h1
  intro hdet
  obtain ⟨v, hv0, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  apply hv0
  have hcomb : ∑ k : Fin q, v k • A (σ k) = 0 := by
    ext j
    have hj := congrFun hvM j
    simpa [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, smul_eq_mul] using hj
  exact funext (Fintype.linearIndependent_iff.mp hind v hcomb)

private lemma exists_poly_left_inv {n p q : ℕ}
    (F : Matrix (Fin p) (Fin q) (MvPolynomial (Fin n) ℂ))
    (hinj : ∀ t : Coord n, Function.Injective (F.map (eval t)).mulVec) :
    ∃ L : Matrix (Fin q) (Fin p) (MvPolynomial (Fin n) ℂ), L * F = 1 := by
  let Δ : (Fin q → Fin p) → MvPolynomial (Fin n) ℂ := fun σ => (F.submatrix σ id).det
  let I : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range Δ)
  have hZL : MvPolynomial.zeroLocus ℂ I = ∅ := by
    ext t
    simp only [Set.mem_empty_iff_false, iff_false, MvPolynomial.mem_zeroLocus_iff]
    intro ht
    obtain ⟨σ, hσ⟩ := exists_nonvanishing_minor (F.map (eval t)) (hinj t)
    have hmem : Δ σ ∈ I := Ideal.subset_span ⟨σ, rfl⟩
    have h0 := ht (Δ σ) hmem
    have hdet : eval t (Δ σ) = ((F.map (eval t)).submatrix σ id).det := by
      simp only [Δ, RingHom.map_det]
      rfl
    exact hσ (by rw [← hdet]; simpa [aeval_eq_eval] using h0)
  have hOneRad : (1 : MvPolynomial (Fin n) ℂ) ∈ I.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I, hZL,
      MvPolynomial.vanishingIdeal_empty]
    trivial
  obtain ⟨k, hk⟩ := hOneRad
  rw [one_pow, Finsupp.mem_span_range_iff_exists_finsupp] at hk
  obtain ⟨c, hc⟩ := hk
  let P : (Fin q → Fin p) → Matrix (Fin q) (Fin p) (MvPolynomial (Fin n) ℂ) :=
    fun σ j r => ∑ k : Fin q, if σ k = r then (F.submatrix σ id).adjugate j k else 0
  have hPF : ∀ σ : Fin q → Fin p, P σ * F = Δ σ • (1 : Matrix (Fin q) (Fin q) _) := by
    intro σ
    apply Matrix.ext
    intro j j'
    rw [Matrix.mul_apply]
    simp only [P, Finset.sum_mul, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin q,
        (∑ r : Fin p, (if σ k = r then (F.submatrix σ id).adjugate j k else 0) * F r j') =
        (F.submatrix σ id).adjugate j k * (F.submatrix σ id) k j' := by
      intro k
      simp [Matrix.submatrix_apply]
    simp_rw [hinner]
    have hadj := congrFun (congrFun (Matrix.adjugate_mul (F.submatrix σ id)) j) j'
    simpa [Matrix.mul_apply, Δ, Matrix.smul_apply, smul_eq_mul] using hadj
  refine ⟨∑ σ ∈ c.support, c σ • P σ, ?_⟩
  have hsum_mul : ∀ s : Finset (Fin q → Fin p),
      (∑ σ ∈ s, c σ • P σ) * F = ∑ σ ∈ s, (c σ • P σ) * F := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, Matrix.add_mul, ih]
  rw [hsum_mul]
  simp only [Matrix.smul_mul, hPF, smul_smul]
  rw [← Finset.sum_smul]
  have hsum : (∑ σ ∈ c.support, c σ * Δ σ) = 1 := by
    simpa [Finsupp.sum, smul_eq_mul] using hc
  rw [hsum, one_smul]

private lemma exists_reg_left_inv {m l p q : ℕ} (X : Set (Coord m)) (u : Fin l → Fin m)
    (hX : SmoothToric X u) (i : Fin l)
    (f : Coord m → Mat p q)
    (hf : RegMat {x ∈ X | x (u i) ≠ 0} f)
    (hinj : ∀ x ∈ {x ∈ X | x (u i) ≠ 0}, Function.Injective (f x).mulVec) :
    ∃ L : Coord m → Mat q p, RegMat {x ∈ X | x (u i) ≠ 0} L ∧
      ∀ x ∈ {x ∈ X | x (u i) ≠ 0}, L x * f x = 1 := by
  let Ui := {x ∈ X | x (u i) ≠ 0}
  obtain ⟨_, n, a, rfl, _, hcharts⟩ := hX
  obtain ⟨φ, ψ, hφ, hψ, hψ_props, hφψ⟩ := hcharts i
  have hψU : ∀ t : Coord n, ψ t ∈ Ui := fun t => ⟨(hψ_props t).1, by simp [(hψ_props t).2.1]⟩
  have hcone : ∀ x ∈ Ui, ∀ c : ℂ, c ≠ 0 → c • x ∈ Ui := fun x hx c hc =>
    ⟨smul_mem_projectiveClosure hx.1 hc, by simp [hx.2, hc]⟩
  have hpoly : ∀ r c, ∃ R : MvPolynomial (Fin n) ℂ, ∀ t : Coord n, f (ψ t) r c = eval t R :=
    fun r c => reg_pullback_poly hψ hψU (hf r c)
  choose F hF using hpoly
  let Fmat : Matrix (Fin p) (Fin q) (MvPolynomial (Fin n) ℂ) := Matrix.of F
  have hFeval : ∀ t : Coord n, Fmat.map (eval t) = f (ψ t) := by
    intro t
    ext r c
    exact (hF r c t).symm
  obtain ⟨Lpoly, hLpoly⟩ := exists_poly_left_inv Fmat (fun t => by rw [hFeval t]; exact hinj (ψ t) (hψU t))
  let L : Coord m → Mat q p := fun x => Lpoly.map (eval (φ ((x (u i))⁻¹ • x)))
  refine ⟨L, fun r c => reg_of_poly_scaled (ProjectiveClosure a) (u i) hφ (Lpoly r c), fun x hx => ?_⟩
  have hx0 : x (u i) ≠ 0 := hx.2
  let x' : Coord m := (x (u i))⁻¹ • x
  have hx'X : x' ∈ ProjectiveClosure a := smul_mem_projectiveClosure hx.1 (inv_ne_zero hx0)
  have hx'1 : x' (u i) = 1 := by simp [x', inv_mul_cancel₀ hx0]
  have hψφ : ψ (φ x') = x' := hφψ x' hx'X hx'1
  have hfx : f x = f (ψ (φ x')) := by
    rw [hψφ]
    ext r c
    exact (reg_smul_invariant hcone (hf r c) hx (inv_ne_zero hx0)).symm
  rw [hfx, ← hFeval (φ x')]
  have hmul : Lpoly.map (eval (φ x')) * Fmat.map (eval (φ x')) = (Lpoly * Fmat).map (eval (φ x')) := by
    ext r c
    simp [Matrix.mul_apply, map_sum, map_mul]
  change Lpoly.map (eval (φ x')) * Fmat.map (eval (φ x')) = 1
  rw [hmul, hLpoly]
  ext r c
  simp [Matrix.one_apply]

private lemma exists_reg_right_inv {m l p q : ℕ} (X : Set (Coord m)) (u : Fin l → Fin m)
    (hX : SmoothToric X u) (i : Fin l)
    (g : Coord m → Mat q p)
    (hg : RegMat {x ∈ X | x (u i) ≠ 0} g)
    (hsurj : ∀ x ∈ {x ∈ X | x (u i) ≠ 0}, Function.Surjective (g x).mulVec) :
    ∃ R : Coord m → Mat p q, RegMat {x ∈ X | x (u i) ≠ 0} R ∧
      ∀ x ∈ {x ∈ X | x (u i) ≠ 0}, g x * R x = 1 := by
  have hgT : RegMat {x ∈ X | x (u i) ≠ 0} (fun x => (g x)ᵀ) := fun r c => hg c r
  have hinjT : ∀ x ∈ {x ∈ X | x (u i) ≠ 0}, Function.Injective ((g x)ᵀ).mulVec := by
    intro x hx w1 w2 h
    have h0 : (g x)ᵀ.mulVec (w1 - w2) = 0 := by
      rw [Matrix.mulVec_sub, h, sub_self]
    have hdiff : w1 - w2 = 0 := by
      ext j
      obtain ⟨v, hv⟩ := hsurj x hx (Pi.single j 1)
      have hdot : (w1 - w2) ⬝ᵥ (g x).mulVec v = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h0, zero_dotProduct]
      rw [hv] at hdot
      simpa [dotProduct, Pi.single_apply] using hdot
    exact sub_eq_zero.mp hdiff
  obtain ⟨L, hLreg, hLmul⟩ := exists_reg_left_inv X u hX i (fun x => (g x)ᵀ) hgT hinjT
  refine ⟨fun x => (L x)ᵀ, fun r c => hLreg c r, fun x hx => ?_⟩
  have h1 := congrArg Matrix.transpose (hLmul x hx)
  simpa [Matrix.transpose_mul] using h1

/-! ### Part 3: Cochain differentials, `D² = 0`, and bundle-morphism pullbacks -/

private lemma across_regular {m l : ℕ} {U : Fin l → Set (Coord m)}
    {E : VBundle m l} {K : SequenceData m l} (hE : Glues U E) (hK : Bounded U K)
    {c : Cochains E K} (hc : RegularCochain U E K c) :
    RegularCochain U E K (Across E K c) := by
  intro p k a
  cases p with
  | zero => exact regMat_zero (Meet U a)
  | succ p =>
    intro r s
    have hfun : (fun x => Across E K c (p + 1) k a x r s) =
        (fun x => ∑ j : Fin (p + 2), (((-1 : ℂ) ^ (j : ℕ)) •
          (let v := c p k (a ∘ j.succAbove) x
           if j = 0 then (K.obj k).tr (a 0) (a 1) x * v * E.tr (a 1) (a 0) x else v)) r s) := by
      funext x
      simp only [Across, Matrix.sum_apply]
    rw [hfun]
    refine reg_sum Finset.univ _ fun j _ => ?_
    have hsub : Meet U a ⊆ Meet U (a ∘ j.succAbove) := fun x hx t => hx (j.succAbove t)
    have hv : RegMat (Meet U a) (fun x => c p k (a ∘ j.succAbove) x) :=
      regMat_mono hsub (hc p k (a ∘ j.succAbove))
    by_cases hj : j = 0
    · subst hj
      have h01 : Meet U a ⊆ U (a 0) ∩ U (a 1) := fun x hx => ⟨hx 0, hx 1⟩
      have h10 : Meet U a ⊆ U (a 1) ∩ U (a 0) := fun x hx => ⟨hx 1, hx 0⟩
      have hKtr := regMat_mono h01 ((hK.2.1 k).1 (a 0) (a 1))
      have hEtr := regMat_mono h10 (hE.1 (a 1) (a 0))
      have hterm := regMat_smul ((-1 : ℂ) ^ (0 : ℕ)) (regMat_mul (regMat_mul hKtr hv) hEtr)
      simpa using hterm r s
    · have hterm := regMat_smul ((-1 : ℂ) ^ (j : ℕ)) hv
      simpa [hj] using hterm r s

private lemma up_regular {m l : ℕ} {U : Fin l → Set (Coord m)}
    {E : VBundle m l} {K : SequenceData m l} (hK : Bounded U K)
    {c : Cochains E K} (hc : RegularCochain U E K c) :
    RegularCochain U E K (Up E K c) := by
  intro p k a
  cases k with
  | zero => exact regMat_zero (Meet U a)
  | succ k =>
    have h0 : Meet U a ⊆ U (a 0) := fun x hx => hx 0
    have hd := regMat_mono h0 (hK.2.2.1 k (a 0))
    exact regMat_smul ((-1 : ℂ) ^ p) (regMat_mul hd (hc p k a))

private abbrev totalD {m l : ℕ} (E : VBundle m l) (K : SequenceData m l) (c : Cochains E K) :
    Cochains E K :=
  fun p k a x => Across E K c p k a x + Up E K c p k a x

private lemma totalD_regular {m l : ℕ} {U : Fin l → Set (Coord m)}
    {E : VBundle m l} {K : SequenceData m l} (hE : Glues U E) (hK : Bounded U K)
    {c : Cochains E K} (hc : RegularCochain U E K c) :
    RegularCochain U E K (totalD E K c) :=
  fun p k a => regMat_add (across_regular hE hK hc p k a) (up_regular hK hc p k a)

private lemma totalD_congr_deg {m l : ℕ} {U : Fin l → Set (Coord m)}
    {E : VBundle m l} {K : SequenceData m l} {c1 c2 : Cochains E K} {t : ℕ}
    (h : ∀ p k, p + k = t → ∀ a, ∀ x ∈ Meet U a, c1 p k a x = c2 p k a x) :
    ∀ p k, p + k = t + 1 → ∀ a, ∀ x ∈ Meet U a,
      totalD E K c1 p k a x = totalD E K c2 p k a x := by
  intro p k hpk a x hx
  unfold totalD
  congr 1
  · cases p with
    | zero => rfl
    | succ p =>
      simp only [Across]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hxj : x ∈ Meet U (a ∘ j.succAbove) := fun i => hx (j.succAbove i)
      have heq := h p k (by omega) (a ∘ j.succAbove) x hxj
      rw [heq]
  · cases k with
    | zero => rfl
    | succ k =>
      simp only [Up]
      have heq := h p k (by omega) a x hx
      rw [heq]

private lemma up_up_eq_zero {m l : ℕ} {U : Fin l → Set (Coord m)}
    {E : VBundle m l} {K : SequenceData m l} (hK : Bounded U K) (c : Cochains E K) :
    ∀ p k a, ∀ x ∈ Meet U a, Up E K (Up E K c) p k a x = 0 := by
  intro p k a x hx
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => simp [Up]
    | succ k =>
      simp only [Up, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
      rw [hK.2.2.2.2 k (a 0) x (hx 0), Matrix.zero_mul, smul_zero]

private lemma across_up_add_up_across {m l : ℕ} {U : Fin l → Set (Coord m)}
    {E : VBundle m l} {K : SequenceData m l} (hK : Bounded U K) (c : Cochains E K) :
    ∀ p k a, ∀ x ∈ Meet U a,
      Across E K (Up E K c) p k a x + Up E K (Across E K c) p k a x = 0 := by
  intro p k a x hx
  cases p with
  | zero =>
    cases k with
    | zero => simp [Across, Up]
    | succ k => simp [Across, Up]
  | succ p =>
    cases k with
    | zero => simp [Across, Up]
    | succ k =>
      simp only [Across, Up, Matrix.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = 0
      · subst hj
        have hcomp : (a ∘ (0 : Fin (p + 2)).succAbove) 0 = a 1 := rfl
        have hdtr : (K.obj (k + 1)).tr (a 0) (a 1) x * K.d k (a 1) x =
            K.d k (a 0) x * (K.obj k).tr (a 0) (a 1) x :=
          (hK.2.2.2.1 k (a 0) (a 1) x ⟨hx 0, hx 1⟩).symm
        simp only [↓reduceIte, hcomp, Fin.val_zero, pow_zero, one_smul,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul, one_mul]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hdtr]
        simp only [Matrix.mul_assoc]
        rw [pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
      · have hcomp : (a ∘ j.succAbove) 0 = a 0 := by
          simp only [Function.comp_apply]
          congr 1
          exact Fin.succAbove_of_castSucc_lt j 0 (by
            show ((0 : Fin (p + 1)).castSucc : ℕ) < (j : ℕ)
            have := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
            simpa using this)
        rw [if_neg hj, if_neg hj, hcomp, Matrix.mul_smul, smul_smul, smul_smul, ← add_smul]
        convert zero_smul ℂ _
        rw [pow_succ]
        ring

private lemma across_across_eq_zero {m l : ℕ} {U : Fin l → Set (Coord m)}
    {E : VBundle m l} {K : SequenceData m l} (hE : Glues U E) (hK : Bounded U K)
    (c : Cochains E K) :
    ∀ p k a, ∀ x ∈ Meet U a, Across E K (Across E K c) p k a x = 0 := by
  intro p k a x hx
  cases p with
  | zero => rfl
  | succ p =>
    cases p with
    | zero => simp [Across]
    | succ p =>
      let term : Fin (p + 3) × Fin (p + 2) → Mat (K.obj k).rk E.rk := fun ⟨i, j⟩ =>
        ((-1 : ℂ) ^ (i : ℕ) * (-1 : ℂ) ^ (j : ℕ)) •
          (if i = 0 then
             (K.obj k).tr (a 0) (a 1) x *
               (if j = 0 then
                  (K.obj k).tr (a 1) (a 2) x *
                    c p k ((a ∘ i.succAbove) ∘ j.succAbove) x *
                    E.tr (a 2) (a 1) x
                else c p k ((a ∘ i.succAbove) ∘ j.succAbove) x) *
               E.tr (a 1) (a 0) x
           else
             if j = 0 then
               (K.obj k).tr ((a ∘ i.succAbove) 0) ((a ∘ i.succAbove) 1) x *
                 c p k ((a ∘ i.succAbove) ∘ j.succAbove) x *
                 E.tr ((a ∘ i.succAbove) 1) ((a ∘ i.succAbove) 0) x
             else c p k ((a ∘ i.succAbove) ∘ j.succAbove) x)
      have hrew : Across E K (Across E K c) (p + 2) k a x =
          ∑ ij : Fin (p + 3) × Fin (p + 2), term ij := by
        rw [Fintype.sum_prod_type]
        simp only [Across]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = 0
        · subst hi
          simp only [↓reduceIte, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum,
            Matrix.mul_smul, Matrix.smul_mul, smul_smul, term]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = 0 <;> simp [hj, Function.comp_apply]
        · simp only [hi, ↓reduceIte, Finset.smul_sum, smul_smul, term]
      rw [hrew]
      let τ : Fin (p + 3) × Fin (p + 2) ≃ Fin (p + 3) × Fin (p + 2) :=
        { toFun := fun ⟨i, j⟩ => (i.succAbove j, j.predAbove i)
          invFun := fun ⟨i, j⟩ => (i.succAbove j, j.predAbove i)
          left_inv := fun ⟨i, j⟩ => Prod.ext (Fin.succAbove_succAbove_predAbove i j)
            (Fin.predAbove_predAbove_succAbove i j)
          right_inv := fun ⟨i, j⟩ => Prod.ext (Fin.succAbove_succAbove_predAbove i j)
            (Fin.predAbove_predAbove_succAbove i j) }
      have hneg : ∀ ij : Fin (p + 3) × Fin (p + 2), term (τ ij) = -term ij := by
        rintro ⟨i, j⟩
        have hcomp : (a ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove =
            (a ∘ i.succAbove) ∘ j.succAbove := by
          funext t
          simp only [Function.comp_apply]
          congr 1
          exact Fin.succAbove_succAbove_succAbove_predAbove i j t
        have hsign : (-1 : ℂ) ^ ((i.succAbove j : Fin (p + 3)) : ℕ) *
            (-1 : ℂ) ^ ((j.predAbove i : Fin (p + 2)) : ℕ) =
            -((-1 : ℂ) ^ (i : ℕ) * (-1 : ℂ) ^ (j : ℕ)) := by
          rcases lt_or_ge j.castSucc i with hlt | hle
          · rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.predAbove_of_castSucc_lt _ _ hlt]
            have hi0 : 1 ≤ (i : ℕ) := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hlt)
            have hi_eq : (i : ℕ) = ((i.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hlt))) : ℕ) + 1 := by
              simp [Nat.sub_add_cancel hi0]
            simp only [Fin.val_castSucc]
            conv_rhs => rw [hi_eq, pow_succ]
            ring
          · rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.predAbove_of_le_castSucc _ _ hle]
            simp only [Fin.val_succ, Fin.coe_castPred, pow_succ]
            ring
        have hbody :
            (if i.succAbove j = 0 then
               (K.obj k).tr (a 0) (a 1) x *
                 (if j.predAbove i = 0 then
                    (K.obj k).tr (a 1) (a 2) x *
                      c p k ((a ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove) x *
                      E.tr (a 2) (a 1) x
                  else c p k ((a ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove) x) *
                 E.tr (a 1) (a 0) x
             else
               if j.predAbove i = 0 then
                 (K.obj k).tr ((a ∘ (i.succAbove j).succAbove) 0) ((a ∘ (i.succAbove j).succAbove) 1) x *
                   c p k ((a ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove) x *
                   E.tr ((a ∘ (i.succAbove j).succAbove) 1) ((a ∘ (i.succAbove j).succAbove) 0) x
               else c p k ((a ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove) x) =
            (if i = 0 then
               (K.obj k).tr (a 0) (a 1) x *
                 (if j = 0 then
                    (K.obj k).tr (a 1) (a 2) x *
                      c p k ((a ∘ i.succAbove) ∘ j.succAbove) x *
                      E.tr (a 2) (a 1) x
                  else c p k ((a ∘ i.succAbove) ∘ j.succAbove) x) *
                 E.tr (a 1) (a 0) x
             else
               if j = 0 then
                 (K.obj k).tr ((a ∘ i.succAbove) 0) ((a ∘ i.succAbove) 1) x *
                   c p k ((a ∘ i.succAbove) ∘ j.succAbove) x *
                   E.tr ((a ∘ i.succAbove) 1) ((a ∘ i.succAbove) 0) x
               else c p k ((a ∘ i.succAbove) ∘ j.succAbove) x) := by
          rw [hcomp]
          have hKglue := (hK.2.1 k).2.2 (a 0) (a 1) (a 2) x ⟨⟨hx 0, hx 1⟩, hx 2⟩
          have hEglue := hE.2.2 (a 2) (a 1) (a 0) x ⟨⟨hx 2, hx 1⟩, hx 0⟩
          by_cases hi : i = 0
          · subst hi
            have hne0 : (0 : Fin (p + 3)).succAbove j ≠ 0 := by simp [Fin.succAbove]
            have hp0 : j.predAbove (0 : Fin (p + 3)) = 0 := by
              rw [Fin.predAbove_of_le_castSucc _ _ (Fin.zero_le _)]
              ext; rfl
            simp only [hne0, hp0, ↓reduceIte]
            by_cases hj : j = 0
            · subst hj
              have h0 : ((0 : Fin (p + 3)).succAbove 0).succAbove 0 = 0 := by
                ext; simp [Fin.succAbove]
              have h1 : ((0 : Fin (p + 3)).succAbove 0).succAbove 1 = 2 := by
                ext; simp [Fin.succAbove]
              simp only [↓reduceIte, Function.comp_apply, h0, h1]
              calc (K.obj k).tr (a 0) (a 2) x * c p k ((a ∘ (0 : Fin (p + 3)).succAbove) ∘ (0 : Fin (p + 2)).succAbove) x * E.tr (a 2) (a 0) x
                  = ((K.obj k).tr (a 0) (a 1) x * (K.obj k).tr (a 1) (a 2) x) *
                      c p k ((a ∘ (0 : Fin (p + 3)).succAbove) ∘ (0 : Fin (p + 2)).succAbove) x *
                      (E.tr (a 2) (a 1) x * E.tr (a 1) (a 0) x) := by rw [hKglue, hEglue]
                _ = (K.obj k).tr (a 0) (a 1) x *
                      ((K.obj k).tr (a 1) (a 2) x *
                        c p k ((a ∘ (0 : Fin (p + 3)).succAbove) ∘ (0 : Fin (p + 2)).succAbove) x *
                        E.tr (a 2) (a 1) x) *
                      E.tr (a 1) (a 0) x := by simp only [Matrix.mul_assoc]
            · have h0j : (0 : Fin (p + 3)).succAbove j = j.succ := congrFun Fin.succAbove_zero j
              have h0 : ((0 : Fin (p + 3)).succAbove j).succAbove 0 = 0 := by
                rw [h0j, Fin.succAbove_of_castSucc_lt _ _ (by show (0 : ℕ) < (j : ℕ) + 1; omega)]
                rfl
              have h1 : ((0 : Fin (p + 3)).succAbove j).succAbove 1 = 1 := by
                have hjpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
                rw [h0j, Fin.succAbove_of_castSucc_lt _ _ (by show (1 : ℕ) < (j : ℕ) + 1; omega)]
                rfl
              simp only [hj, ↓reduceIte, Function.comp_apply, h0, h1]
          · by_cases hj : j = 0
            · subst hj
              have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
              have h0_eq : i.succAbove (0 : Fin (p + 2)) = 0 := by
                rw [Fin.succAbove_of_castSucc_lt _ _ (by show (0 : ℕ) < (i : ℕ); exact hi_pos)]
                rfl
              rw [h0_eq, if_pos rfl, if_neg hi, if_pos rfl]
              by_cases hi1 : (i : ℕ) = 1
              · have hp0 : (0 : Fin (p + 2)).predAbove i = 0 := by
                  rw [Fin.predAbove_of_castSucc_lt _ _ (by show (0 : ℕ) < (i : ℕ); omega)]
                  ext
                  simp [hi1]
                have h0 : i.succAbove 0 = 0 := h0_eq
                have h1 : i.succAbove 1 = 2 := by
                  rw [Fin.succAbove_of_le_castSucc _ _ (by show (i : ℕ) ≤ 1; omega)]
                  rfl
                simp only [hp0, ↓reduceIte, Function.comp_apply, h0, h1]
                calc (K.obj k).tr (a 0) (a 1) x *
                      ((K.obj k).tr (a 1) (a 2) x *
                        c p k ((a ∘ i.succAbove) ∘ (0 : Fin (p + 2)).succAbove) x *
                        E.tr (a 2) (a 1) x) *
                      E.tr (a 1) (a 0) x
                    = ((K.obj k).tr (a 0) (a 1) x * (K.obj k).tr (a 1) (a 2) x) *
                        c p k ((a ∘ i.succAbove) ∘ (0 : Fin (p + 2)).succAbove) x *
                        (E.tr (a 2) (a 1) x * E.tr (a 1) (a 0) x) := by simp only [Matrix.mul_assoc]
                  _ = (K.obj k).tr (a 0) (a 2) x *
                        c p k ((a ∘ i.succAbove) ∘ (0 : Fin (p + 2)).succAbove) x *
                        E.tr (a 2) (a 0) x := by rw [hKglue, hEglue]
              · have hpne : (0 : Fin (p + 2)).predAbove i ≠ 0 := by
                  rw [Fin.predAbove_of_castSucc_lt _ _ (by show (0 : ℕ) < (i : ℕ); omega)]
                  intro h0
                  have hv := congrArg Fin.val h0
                  simp at hv
                  omega
                have h0 : i.succAbove 0 = 0 := h0_eq
                have h1 : i.succAbove 1 = 1 := by
                  rw [Fin.succAbove_of_castSucc_lt _ _ (by show (1 : ℕ) < (i : ℕ); omega)]
                  rfl
                simp only [hpne, ↓reduceIte, Function.comp_apply, h0, h1]
            · have hjpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
              have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
              have hne1 : i.succAbove j ≠ 0 := by
                rcases lt_or_ge j.castSucc i with hlt | hle
                · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
                  intro h0
                  have hv := congrArg Fin.val h0
                  simp at hv
                  omega
                · rw [Fin.succAbove_of_le_castSucc _ _ hle]
                  exact Fin.succ_ne_zero j
              have hne2 : j.predAbove i ≠ 0 := by
                rcases lt_or_ge j.castSucc i with hlt | hle
                · rw [Fin.predAbove_of_castSucc_lt _ _ hlt]
                  intro h0
                  have hv := congrArg Fin.val h0
                  have hlt' : (j : ℕ) < (i : ℕ) := hlt
                  simp at hv
                  omega
                · rw [Fin.predAbove_of_le_castSucc _ _ hle]
                  intro h0
                  have hv := congrArg Fin.val h0
                  simp at hv
                  omega
              simp only [hne1, hne2, hi, hj, ↓reduceIte]
        show ((-1 : ℂ) ^ ((i.succAbove j : Fin (p + 3)) : ℕ) *
            (-1 : ℂ) ^ ((j.predAbove i : Fin (p + 2)) : ℕ)) • _ = -term (i, j)
        rw [hsign, hbody, neg_smul]
      have hsum_eq : (∑ ij, term ij) = -(∑ ij, term ij) := by
        calc (∑ ij, term ij) = ∑ ij, term (τ ij) := (Fintype.sum_equiv τ _ _ fun _ => rfl).symm
          _ = ∑ ij, -term ij := Finset.sum_congr rfl fun ij _ => hneg ij
          _ = -(∑ ij, term ij) := Finset.sum_neg_distrib (f := term)
      have h2 : (2 : ℂ) • (∑ ij, term ij) = 0 := by
        rw [two_smul]
        conv_rhs => rw [← add_neg_cancel (∑ ij, term ij)]
        rw [← hsum_eq]
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma totalD_totalD {m l : ℕ} {U : Fin l → Set (Coord m)}
    {E : VBundle m l} {K : SequenceData m l} (hE : Glues U E) (hK : Bounded U K)
    (c : Cochains E K) :
    ∀ p k a, ∀ x ∈ Meet U a, totalD E K (totalD E K c) p k a x = 0 := by
  intro p k a x hx
  have hlinA : Across E K (totalD E K c) p k a x =
      Across E K (Across E K c) p k a x + Across E K (Up E K c) p k a x := by
    cases p with
    | zero => simp [Across]
    | succ p =>
      simp only [Across, totalD, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = 0 <;> simp [hj, Matrix.mul_add, Matrix.add_mul, smul_add]
  have hlinU : Up E K (totalD E K c) p k a x =
      Up E K (Across E K c) p k a x + Up E K (Up E K c) p k a x := by
    cases k with
    | zero => simp [Up]
    | succ k => simp [Up, totalD, Matrix.mul_add, smul_add]
  change Across E K (totalD E K c) p k a x + Up E K (totalD E K c) p k a x = 0
  rw [hlinA, hlinU, across_across_eq_zero hE hK c p k a x hx,
    up_up_eq_zero hK c p k a x hx, zero_add, add_zero]
  exact across_up_add_up_across hK c p k a x hx

private lemma totalD_sub {m l : ℕ} {E : VBundle m l} {K : SequenceData m l}
    (c1 c2 : Cochains E K) (p k : ℕ) (a : Index l p) (x : Coord m) :
    totalD E K (fun p' k' a' x' => c1 p' k' a' x' - c2 p' k' a' x') p k a x =
      totalD E K c1 p k a x - totalD E K c2 p k a x := by
  have hA : Across E K (fun p' k' a' x' => c1 p' k' a' x' - c2 p' k' a' x') p k a x =
      Across E K c1 p k a x - Across E K c2 p k a x := by
    cases p with
    | zero => simp [Across]
    | succ p =>
      simp only [Across, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = 0 <;> simp [hj, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
  have hU : Up E K (fun p' k' a' x' => c1 p' k' a' x' - c2 p' k' a' x') p k a x =
      Up E K c1 p k a x - Up E K c2 p k a x := by
    cases k with
    | zero => simp [Up]
    | succ k => simp [Up, Matrix.mul_sub, smul_sub]
  change Across E K _ p k a x + Up E K _ p k a x = _
  rw [hA, hU]
  unfold totalD
  abel

private lemma totalD_add {m l : ℕ} {E : VBundle m l} {K : SequenceData m l}
    (c1 c2 : Cochains E K) (p k : ℕ) (a : Index l p) (x : Coord m) :
    totalD E K (fun p' k' a' x' => c1 p' k' a' x' + c2 p' k' a' x') p k a x =
      totalD E K c1 p k a x + totalD E K c2 p k a x := by
  have hA : Across E K (fun p' k' a' x' => c1 p' k' a' x' + c2 p' k' a' x') p k a x =
      Across E K c1 p k a x + Across E K c2 p k a x := by
    cases p with
    | zero => simp [Across]
    | succ p =>
      simp only [Across, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = 0 <;> simp [hj, Matrix.mul_add, Matrix.add_mul, smul_add]
  have hU : Up E K (fun p' k' a' x' => c1 p' k' a' x' + c2 p' k' a' x') p k a x =
      Up E K c1 p k a x + Up E K c2 p k a x := by
    cases k with
    | zero => simp [Up]
    | succ k => simp [Up, Matrix.mul_add, smul_add]
  change Across E K _ p k a x + Up E K _ p k a x = _
  rw [hA, hU]
  unfold totalD
  abel

private abbrev pull {m l : ℕ} {E1 E2 : VBundle m l} {K : SequenceData m l}
    (h : Fin l → Coord m → Mat E2.rk E1.rk) (c : Cochains E2 K) : Cochains E1 K :=
  fun p k a x => c p k a x * h (a 0) x

private lemma pull_regular {m l : ℕ} {U : Fin l → Set (Coord m)}
    {E1 E2 : VBundle m l} {K : SequenceData m l}
    {h : Fin l → Coord m → Mat E2.rk E1.rk} (hh : ∀ i, RegMat (U i) (h i))
    {c : Cochains E2 K} (hc : RegularCochain U E2 K c) :
    RegularCochain U E1 K (pull h c) :=
  fun p k a => regMat_mul (hc p k a) (regMat_mono (fun _ (hx : _ ∈ Meet U a) => hx 0) (hh (a 0)))

private lemma totalD_pull {m l : ℕ} {U : Fin l → Set (Coord m)}
    {E1 E2 : VBundle m l} {K : SequenceData m l}
    {h : Fin l → Coord m → Mat E2.rk E1.rk}
    (hcomm : ∀ i j, ∀ x ∈ U i ∩ U j, h i x * E1.tr i j x = E2.tr i j x * h j x)
    (c : Cochains E2 K) (p k : ℕ) (a : Index l p) (x : Coord m) (hx : x ∈ Meet U a) :
    totalD E1 K (pull h c) p k a x = pull h (totalD E2 K c) p k a x := by
  have hA : Across E1 K (pull h c) p k a x = Across E2 K c p k a x * h (a 0) x := by
    cases p with
    | zero => simp [Across]
    | succ p =>
      have hsm : ∀ (s : Finset (Fin (p + 2))) (F : Fin (p + 2) → Mat (K.obj k).rk E2.rk),
          (∑ j ∈ s, F j) * h (a 0) x = ∑ j ∈ s, F j * h (a 0) x := by
        intro s F
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert b s hb ih => simp [Finset.sum_insert hb, Matrix.add_mul, ih]
      simp only [Across]
      rw [hsm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul]
      by_cases hj : j = 0
      · subst hj
        have hcomp : (a ∘ (0 : Fin (p + 2)).succAbove) 0 = a 1 := rfl
        simp only [↓reduceIte, pull, hcomp]
        have hc := hcomm (a 1) (a 0) x ⟨hx 1, hx 0⟩
        simp only [Matrix.mul_assoc]
        rw [hc]
      · have hcomp : (a ∘ j.succAbove) 0 = a 0 := by
          simp only [Function.comp_apply]
          congr 1
          exact Fin.succAbove_of_castSucc_lt j 0 (by
            show ((0 : Fin (p + 1)).castSucc : ℕ) < (j : ℕ)
            have := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
            simpa using this)
        simp only [hj, ↓reduceIte, pull, hcomp]
  have hU : Up E1 K (pull h c) p k a x = Up E2 K c p k a x * h (a 0) x := by
    cases k with
    | zero => simp [Up]
    | succ k => simp [Up, Matrix.smul_mul, Matrix.mul_assoc]
  show Across E1 K (pull h c) p k a x + Up E1 K (pull h c) p k a x =
    (Across E2 K c p k a x + Up E2 K c p k a x) * h (a 0) x
  rw [hA, hU, Matrix.add_mul]

/-! ### Part 4: Pointwise exactness and the three diagram-chase transfers -/

private lemma exact_matrix_lift {r a b c : ℕ}
    (F : Mat b a) (G : Mat c b) (R : Mat b c)
    (hGR : G * R = 1)
    (hex : LinearMap.range F.mulVecLin = LinearMap.ker G.mulVecLin)
    (M : Mat r b) (hMF : M * F = 0) :
    M = (M * R) * G := by
  have hMker : ∀ v : Fin b → ℂ, G.mulVec v = 0 → M.mulVec v = 0 := by
    intro v hv
    have hv' : v ∈ LinearMap.ker G.mulVecLin := hv
    rw [← hex] at hv'
    obtain ⟨w, rfl⟩ := hv'
    change M.mulVec (F.mulVec w) = 0
    rw [Matrix.mulVec_mulVec, hMF, Matrix.zero_mulVec]
  ext i j
  let ej : Fin b → ℂ := Pi.single j 1
  let d : Fin b → ℂ := ej - R.mulVec (G.mulVec ej)
  have hGd : G.mulVec d = 0 := by
    simp only [d, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hGR,
      Matrix.one_mul, sub_self]
  have hMd := hMker d hGd
  have hM_eq : M.mulVec ej = M.mulVec (R.mulVec (G.mulVec ej)) :=
    sub_eq_zero.mp (by simpa [d, Matrix.mulVec_sub] using hMd)
  have hi := congrFun hM_eq i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hi
  simpa [ej, Matrix.mulVec, dotProduct, Pi.single_apply] using hi

private lemma mul_eq_zero_of_mul_right_inv {r b c : ℕ}
    (G : Mat c b) (R : Mat b c) (hGR : G * R = 1) (M : Mat r c) (h : M * G = 0) :
    M = 0 := by
  calc M = M * 1 := (Matrix.mul_one M).symm
    _ = M * (G * R) := by rw [hGR]
    _ = (M * G) * R := (Matrix.mul_assoc M G R).symm
    _ = (0 : Mat r b) * R := by rw [h]
    _ = 0 := Matrix.zero_mul R

private lemma gf_eq_zero {a b c : ℕ} (F : Mat b a) (G : Mat c b)
    (hex : LinearMap.range F.mulVecLin = LinearMap.ker G.mulVecLin) :
    G * F = 0 := by
  ext i j
  have hmem : F.mulVec (Pi.single j 1) ∈ LinearMap.ker G.mulVecLin := by
    rw [← hex]
    exact ⟨Pi.single j 1, rfl⟩
  have h0 : (G * F).mulVec (Pi.single j 1) = 0 := by
    rw [← Matrix.mulVec_mulVec]
    exact hmem
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h0 i

private lemma zeroHom_transfers {m l : ℕ} (X : Set (Coord m)) (u : Fin l → Fin m)
    (hX : SmoothToric X u) (K : SequenceData m l)
    (hK : Bounded (fun i => {x ∈ X | x (u i) ≠ 0}) K)
    (E1 E2 E3 : VBundle m l)
    (hE1 : Glues (fun i => {x ∈ X | x (u i) ≠ 0}) E1)
    (hE2 : Glues (fun i => {x ∈ X | x (u i) ≠ 0}) E2)
    (hE3 : Glues (fun i => {x ∈ X | x (u i) ≠ 0}) E3)
    (f : Fin l → Coord m → Mat E2.rk E1.rk)
    (g : Fin l → Coord m → Mat E3.rk E2.rk)
    (hfg_reg : ∀ i, RegMat {x ∈ X | x (u i) ≠ 0} (f i) ∧ RegMat {x ∈ X | x (u i) ≠ 0} (g i))
    (hfg_comm : ∀ i j, ∀ x ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0},
      f i x * E1.tr i j x = E2.tr i j x * f j x ∧
      g i x * E2.tr i j x = E3.tr i j x * g j x)
    (hfg_ex : ∀ i, ∀ x ∈ {x ∈ X | x (u i) ≠ 0},
      Function.Injective (f i x).mulVec ∧
      LinearMap.range (f i x).mulVecLin = LinearMap.ker (g i x).mulVecLin ∧
      Function.Surjective (g i x).mulVec) :
    let U := fun i => {x ∈ X | x (u i) ≠ 0}
    ((∀ t, ZeroHom U E1 K t) → (∀ t, ZeroHom U E2 K t) → ∀ t, ZeroHom U E3 K t) ∧
    ((∀ t, ZeroHom U E1 K t) → (∀ t, ZeroHom U E3 K t) → ∀ t, ZeroHom U E2 K t) ∧
    ((∀ t, ZeroHom U E2 K t) → (∀ t, ZeroHom U E3 K t) → ∀ t, ZeroHom U E1 K t) := by
  let U := fun i => {x ∈ X | x (u i) ≠ 0}
  have hL_ex : ∀ i, ∃ L : Coord m → Mat E1.rk E2.rk, RegMat (U i) L ∧ ∀ x ∈ U i, L x * f i x = 1 :=
    fun i => exists_reg_left_inv X u hX i (f i) (hfg_reg i).1 (fun x hx => (hfg_ex i x hx).1)
  have hR_ex : ∀ i, ∃ R : Coord m → Mat E2.rk E3.rk, RegMat (U i) R ∧ ∀ x ∈ U i, g i x * R x = 1 :=
    fun i => exists_reg_right_inv X u hX i (g i) (hfg_reg i).2 (fun x hx => (hfg_ex i x hx).2.2)
  choose L hLreg hLf using hL_ex
  choose R hRreg hgR using hR_ex
  have hf_comm : ∀ i j, ∀ x ∈ U i ∩ U j, f i x * E1.tr i j x = E2.tr i j x * f j x :=
    fun i j x hx => (hfg_comm i j x hx).1
  have hg_comm : ∀ i j, ∀ x ∈ U i ∩ U j, g i x * E2.tr i j x = E3.tr i j x * g j x :=
    fun i j x hx => (hfg_comm i j x hx).2
  have hgf : ∀ i, ∀ x ∈ U i, g i x * f i x = 0 :=
    fun i x hx => gf_eq_zero (f i x) (g i x) (hfg_ex i x hx).2.1
  have hpull_gf : ∀ c : Cochains E3 K, ∀ p k a, ∀ x ∈ Meet U a,
      pull f (pull g c) p k a x = 0 := by
    intro c p k a x hx
    simp only [pull, Matrix.mul_assoc, hgf (a 0) x (hx 0), Matrix.mul_zero]
  have hpull_Lf : ∀ c : Cochains E1 K, ∀ p k a, ∀ x ∈ Meet U a,
      pull f (pull L c) p k a x = c p k a x := by
    intro c p k a x hx
    simp only [pull, Matrix.mul_assoc, hLf (a 0) x (hx 0), Matrix.mul_one]
  have hpull_g_inj : ∀ {c : Cochains E3 K} {p k a x}, x ∈ Meet U a →
      pull g c p k a x = 0 → c p k a x = 0 := by
    intro c p k a x hx h0
    exact mul_eq_zero_of_mul_right_inv (g (a 0) x) (R (a 0) x) (hgR (a 0) x (hx 0)) (c p k a x) h0
  have hpull_ker : ∀ {b : Cochains E2 K} {p k a x}, x ∈ Meet U a →
      pull f b p k a x = 0 → b p k a x = pull g (pull R b) p k a x := by
    intro b p k a x hx h0
    exact exact_matrix_lift (f (a 0) x) (g (a 0) x) (R (a 0) x) (hgR (a 0) x (hx 0))
      (hfg_ex (a 0) x (hx 0)).2.1 (b p k a x) h0
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: ZeroHom E1 ∧ ZeroHom E2 → ZeroHom E3
    intro hZ1 hZ2 t c hc hcoc
    have hgc_reg : RegularCochain U E2 K (pull g c) := pull_regular (fun i => (hfg_reg i).2) hc
    have hgc_coc : ∀ p k, p + k = t + 1 → ∀ a, ∀ x ∈ Meet U a, totalD E2 K (pull g c) p k a x = 0 := by
      intro p k hpk a x hx
      rw [totalD_pull hg_comm c p k a x hx]
      dsimp only [pull, totalD]
      rw [hcoc p k hpk a x hx, Matrix.zero_mul]
    obtain ⟨b, hb_reg, hb_eq⟩ := hZ2 t (pull g c) hgc_reg hgc_coc
    cases t with
    | zero =>
      refine ⟨fun _ _ _ _ => 0, fun _ _ a => regMat_zero (Meet U a), fun p k hpk a x hx => ?_⟩
      have hp0 : p = 0 := by omega
      have hk0 : k = 0 := by omega
      subst hp0; subst hk0
      have h0 : pull g c 0 0 a x = 0 := by
        simpa [Across, Up] using hb_eq 0 0 rfl a x hx
      simpa [Across, Up] using hpull_g_inj hx h0
    | succ t =>
      have hfb_reg : RegularCochain U E1 K (pull f b) := pull_regular (fun i => (hfg_reg i).1) hb_reg
      have hfb_coc : ∀ p k, p + k = t + 1 → ∀ a, ∀ x ∈ Meet U a, totalD E1 K (pull f b) p k a x = 0 := by
        intro p k hpk a x hx
        rw [totalD_pull hf_comm b p k a x hx]
        dsimp only [pull, totalD]
        rw [← hb_eq p k hpk a x hx]
        exact hpull_gf c p k a x hx
      obtain ⟨a0, ha0_reg, ha0_eq⟩ := hZ1 t (pull f b) hfb_reg hfb_coc
      let b' : Cochains E2 K := pull L a0
      have hb'_reg : RegularCochain U E2 K b' := pull_regular hLreg ha0_reg
      let diff : Cochains E2 K := fun p k a x => b p k a x - totalD E2 K b' p k a x
      have hdiff_reg : RegularCochain U E2 K diff :=
        fun p k a => regMat_sub (hb_reg p k a) (totalD_regular hE2 hK hb'_reg p k a)
      let c' : Cochains E3 K := pull R diff
      have hc'_reg : RegularCochain U E3 K c' := pull_regular hRreg hdiff_reg
      have hgc'_eq : ∀ p k, p + k = t → ∀ a, ∀ x ∈ Meet U a,
          pull g c' p k a x = diff p k a x := by
        intro p k hpk a x hx
        refine (hpull_ker hx ?_).symm
        change (b p k a x - totalD E2 K b' p k a x) * f (a 0) x = 0
        rw [Matrix.sub_mul]
        have h1 : totalD E2 K b' p k a x * f (a 0) x = totalD E1 K (pull f b') p k a x :=
          (totalD_pull hf_comm b' p k a x hx).symm
        have h2 : totalD E1 K (pull f b') p k a x = totalD E1 K a0 p k a x := by
          cases t with
          | zero =>
            have hp0 : p = 0 := by omega
            have hk0 : k = 0 := by omega
            subst hp0; subst hk0
            simp [totalD, Across, Up]
          | succ t' =>
            exact totalD_congr_deg (fun p' k' _ a' x' hx' => hpull_Lf a0 p' k' a' x' hx') p k hpk a x hx
        rw [h1, h2]
        have h3 := ha0_eq p k hpk a x hx
        exact sub_eq_zero.mpr h3
      refine ⟨c', hc'_reg, fun p k hpk a x hx => ?_⟩
      have hstep : pull g (totalD E3 K c') p k a x = pull g c p k a x := by
        rw [← totalD_pull hg_comm c' p k a x hx]
        rw [totalD_congr_deg hgc'_eq p k hpk a x hx]
        rw [totalD_sub b (totalD E2 K b') p k a x, totalD_totalD hE2 hK b' p k a x hx, sub_zero]
        exact (hb_eq p k hpk a x hx).symm
      have hsub : pull g (fun p k a x => c p k a x - totalD E3 K c' p k a x) p k a x = 0 := by
        simp only [pull, Matrix.sub_mul]
        exact sub_eq_zero.mpr hstep.symm
      exact sub_eq_zero.mp (hpull_g_inj hx hsub)
  · -- Case 2: ZeroHom E1 ∧ ZeroHom E3 → ZeroHom E2
    intro hZ1 hZ3 t c hc hcoc
    have hfc_reg : RegularCochain U E1 K (pull f c) := pull_regular (fun i => (hfg_reg i).1) hc
    have hfc_coc : ∀ p k, p + k = t + 1 → ∀ a, ∀ x ∈ Meet U a, totalD E1 K (pull f c) p k a x = 0 := by
      intro p k hpk a x hx
      rw [totalD_pull hf_comm c p k a x hx]
      dsimp only [pull, totalD]
      rw [hcoc p k hpk a x hx, Matrix.zero_mul]
    obtain ⟨a0, ha0_reg, ha0_eq⟩ := hZ1 t (pull f c) hfc_reg hfc_coc
    let c1 : Cochains E2 K := pull L a0
    have hc1_reg : RegularCochain U E2 K c1 := pull_regular hLreg ha0_reg
    let diff : Cochains E2 K := fun p k a x => c p k a x - totalD E2 K c1 p k a x
    have hdiff_reg : RegularCochain U E2 K diff :=
      fun p k a => regMat_sub (hc p k a) (totalD_regular hE2 hK hc1_reg p k a)
    let b0 : Cochains E3 K := pull R diff
    have hb0_reg : RegularCochain U E3 K b0 := pull_regular hRreg hdiff_reg
    have hgb0_eq : ∀ p k, p + k = t → ∀ a, ∀ x ∈ Meet U a,
        pull g b0 p k a x = diff p k a x := by
      intro p k hpk a x hx
      refine (hpull_ker hx ?_).symm
      change (c p k a x - totalD E2 K c1 p k a x) * f (a 0) x = 0
      rw [Matrix.sub_mul]
      have h1 : totalD E2 K c1 p k a x * f (a 0) x = totalD E1 K (pull f c1) p k a x :=
        (totalD_pull hf_comm c1 p k a x hx).symm
      have h2 : totalD E1 K (pull f c1) p k a x = totalD E1 K a0 p k a x := by
        cases t with
        | zero =>
          have hp0 : p = 0 := by omega
          have hk0 : k = 0 := by omega
          subst hp0; subst hk0
          simp [totalD, Across, Up]
        | succ t' =>
          exact totalD_congr_deg (fun p' k' _ a' x' hx' => hpull_Lf a0 p' k' a' x' hx') p k hpk a x hx
      rw [h1, h2]
      exact sub_eq_zero.mpr (ha0_eq p k hpk a x hx)
    have hb0_coc : ∀ p k, p + k = t + 1 → ∀ a, ∀ x ∈ Meet U a, totalD E3 K b0 p k a x = 0 := by
      intro p k hpk a x hx
      apply hpull_g_inj hx
      rw [← totalD_pull hg_comm b0 p k a x hx]
      rw [totalD_congr_deg hgb0_eq p k hpk a x hx]
      rw [totalD_sub c (totalD E2 K c1) p k a x,
        totalD_totalD hE2 hK c1 p k a x hx, sub_zero]
      exact hcoc p k hpk a x hx
    obtain ⟨b1, hb1_reg, hb1_eq⟩ := hZ3 t b0 hb0_reg hb0_coc
    let res : Cochains E2 K := fun p k a x => c1 p k a x + pull g b1 p k a x
    have hres_reg : RegularCochain U E2 K res :=
      fun p k a => regMat_add (hc1_reg p k a) (pull_regular (fun i => (hfg_reg i).2) hb1_reg p k a)
    refine ⟨res, hres_reg, fun p k hpk a x hx => ?_⟩
    change c p k a x = totalD E2 K res p k a x
    rw [totalD_add c1 (pull g b1) p k a x, totalD_pull hg_comm b1 p k a x hx]
    have h1 : pull g (totalD E3 K b1) p k a x = pull g b0 p k a x := by
      simp only [pull, ← hb1_eq p k hpk a x hx]
    rw [h1, hgb0_eq p k hpk a x hx]
    change c p k a x = totalD E2 K c1 p k a x + (c p k a x - totalD E2 K c1 p k a x)
    abel
  · -- Case 3: ZeroHom E2 ∧ ZeroHom E3 → ZeroHom E1
    intro hZ2 hZ3 t c hc hcoc
    let a0 : Cochains E2 K := pull L c
    have ha0_reg : RegularCochain U E2 K a0 := pull_regular hLreg hc
    let da0 : Cochains E2 K := totalD E2 K a0
    have hda0_reg : RegularCochain U E2 K da0 := totalD_regular hE2 hK ha0_reg
    let b0 : Cochains E3 K := pull R da0
    have hb0_reg : RegularCochain U E3 K b0 := pull_regular hRreg hda0_reg
    have hgb0_eq : ∀ p k, p + k = t + 1 → ∀ a, ∀ x ∈ Meet U a,
        pull g b0 p k a x = da0 p k a x := by
      intro p k hpk a x hx
      refine (hpull_ker hx ?_).symm
      change pull f (totalD E2 K a0) p k a x = 0
      rw [← totalD_pull hf_comm a0 p k a x hx]
      rw [totalD_congr_deg (fun p' k' _ a' x' hx' => hpull_Lf c p' k' a' x' hx') p k hpk a x hx]
      exact hcoc p k hpk a x hx
    have hb0_coc : ∀ p k, p + k = t + 2 → ∀ a, ∀ x ∈ Meet U a, totalD E3 K b0 p k a x = 0 := by
      intro p k hpk a x hx
      apply hpull_g_inj hx
      rw [← totalD_pull hg_comm b0 p k a x hx]
      rw [totalD_congr_deg hgb0_eq p k hpk a x hx]
      exact totalD_totalD hE2 hK a0 p k a x hx
    obtain ⟨b1, hb1_reg, hb1_eq⟩ := hZ3 (t + 1) b0 hb0_reg hb0_coc
    let a1 : Cochains E2 K := fun p k a x => a0 p k a x - pull g b1 p k a x
    have ha1_reg : RegularCochain U E2 K a1 :=
      fun p k a => regMat_sub (ha0_reg p k a) (pull_regular (fun i => (hfg_reg i).2) hb1_reg p k a)
    have ha1_coc : ∀ p k, p + k = t + 1 → ∀ a, ∀ x ∈ Meet U a, totalD E2 K a1 p k a x = 0 := by
      intro p k hpk a x hx
      rw [totalD_sub a0 (pull g b1) p k a x, totalD_pull hg_comm b1 p k a x hx]
      have h1 : pull g (totalD E3 K b1) p k a x = pull g b0 p k a x := by
        simp only [pull, ← hb1_eq p k hpk a x hx]
      rw [h1, hgb0_eq p k hpk a x hx]
      exact sub_self _
    obtain ⟨a2, ha2_reg, ha2_eq⟩ := hZ2 t a1 ha1_reg ha1_coc
    refine ⟨pull f a2, pull_regular (fun i => (hfg_reg i).1) ha2_reg, fun p k hpk a x hx => ?_⟩
    change c p k a x = totalD E1 K (pull f a2) p k a x
    rw [totalD_pull hf_comm a2 p k a x hx]
    have h1 : pull f (totalD E2 K a2) p k a x = pull f a1 p k a x := by
      simp only [pull, ← ha2_eq p k hpk a x hx]
    rw [h1]
    change c p k a x = (a0 p k a x - pull g b1 p k a x) * f (a 0) x
    rw [Matrix.sub_mul]
    have hL : a0 p k a x * f (a 0) x = c p k a x := hpull_Lf c p k a x hx
    have hG : pull g b1 p k a x * f (a 0) x = 0 := hpull_gf b1 p k a x hx
    rw [hL, hG, sub_zero]

end OMA_mo_396168_H2

theorem OMA.solution : OMA.R_mo_396168_R2.H2 := by
  dsimp only [OMA.R_mo_396168_R2.H2]
  intro m l X u hX K hK A B C hS hZA hZB
  rcases hS with hCAB | hACB | hABC
  · obtain ⟨hC, hA, hB, f, g, hfg_reg, hfg_comm, hfg_ex⟩ := hCAB
    exact (OMA_mo_396168_H2.zeroHom_transfers X u hX K hK C A B hC hA hB f g
      hfg_reg hfg_comm hfg_ex).2.2 hZA hZB
  · obtain ⟨hA, hC, hB, f, g, hfg_reg, hfg_comm, hfg_ex⟩ := hACB
    exact (OMA_mo_396168_H2.zeroHom_transfers X u hX K hK A C B hA hC hB f g
      hfg_reg hfg_comm hfg_ex).2.1 hZA hZB
  · obtain ⟨hA, hB, hC, f, g, hfg_reg, hfg_comm, hfg_ex⟩ := hABC
    exact (OMA_mo_396168_H2.zeroHom_transfers X u hX K hK A B C hA hB hC f g
      hfg_reg hfg_comm hfg_ex).1 hZA hZB
