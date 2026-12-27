import OMAReductions.R_Green68_green_68_R2_H3_R1_H1_R1

-- Step Green68.green_68.R2.H3.R1.H1.R1.H1: hypothesis H1 of reduction Green68.green_68.R2.H3.R1.H1.R1
-- Credit: @ebastos

namespace Green68H1Proof

open MvPolynomial Finset
open scoped Classical

/-! ### Section 1: `toPolyY` equivalence, units, and explicit degree-2 form -/

lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

noncomputable def toPolyYHom (K : Type) [Field K] :
    MvPolynomial (Fin 2) K →ₐ[K] Polynomial (Polynomial K) :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.C Polynomial.X else Polynomial.X)

noncomputable def fromPolyYHom (K : Type) [Field K] :
    Polynomial (Polynomial K) →+* MvPolynomial (Fin 2) K :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) (MvPolynomial.X 0))
    (MvPolynomial.X 1)

lemma fromPolyY_toPolyY {K : Type} [Field K] (P : MvPolynomial (Fin 2) K) :
    fromPolyYHom K (toPolyYHom K P) = P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [toPolyYHom, fromPolyYHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    fin_cases i <;> simp [toPolyYHom, fromPolyYHom]

lemma toPolyY_fromPolyY {K : Type} [Field K] (Q : Polynomial (Polynomial K)) :
    toPolyYHom K (fromPolyYHom K Q) = Q := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [fromPolyYHom, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    have hX1 : toPolyYHom K (MvPolynomial.X 1) = Polynomial.X := by simp [toPolyYHom]
    rw [hX1]
    have ha : toPolyYHom K (Polynomial.eval₂ (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)
        (MvPolynomial.X 0) a) = Polynomial.C a := by
      induction a using Polynomial.induction_on' with
      | add p q hp hq => simp [Polynomial.eval₂_add, map_add, hp, hq]
      | monomial m r =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp [toPolyYHom, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C,
          Polynomial.eval₂_X, Polynomial.C_mul, Polynomial.C_pow]
    rw [ha]

lemma toPolyY_injective {K : Type} [Field K] : Function.Injective (toPolyYHom K) :=
  Function.LeftInverse.injective fromPolyY_toPolyY

lemma toPolyY_eval {K : Type} [Field K] (P : MvPolynomial (Fin 2) K) (x y : K) :
    ((toPolyYHom K P).eval (Polynomial.C y)).eval x = MvPolynomial.eval ![x, y] P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [toPolyYHom]
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp]
    fin_cases i <;> simp [toPolyYHom]

lemma isUnit_mvPoly_eq_C {K : Type} [Field K] {M : MvPolynomial (Fin 2) K} (hM : IsUnit M) :
    ∃ r : K, r ≠ 0 ∧ M = C r := by
  have hu : IsUnit (toPolyYHom K M) := hM.map (toPolyYHom K)
  rw [Polynomial.isUnit_iff] at hu
  obtain ⟨p, hp, hMp⟩ := hu
  rw [Polynomial.isUnit_iff] at hp
  obtain ⟨r, hr, hpr⟩ := hp
  refine ⟨r, hr.ne_zero, ?_⟩
  apply toPolyY_injective
  rw [← hMp, ← hpr]
  simp [toPolyYHom]

lemma totalDegree_eq_zero_of_isUnit {K : Type} [Field K] {M : MvPolynomial (Fin 2) K}
    (hM : IsUnit M) : M.totalDegree = 0 := by
  obtain ⟨r, _, rfl⟩ := isUnit_mvPoly_eq_C hM
  simp [totalDegree_C]

lemma quad_form {K : Type} [Field K] {F : MvPolynomial (Fin 2) K} (h : F.totalDegree ≤ 2) :
    ∃ a b c d e f : K,
      F = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C f := by
  let m00 : Fin 2 →₀ ℕ := 0
  let m10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let m01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let m20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let m11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let m02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  have hsub : F.support ⊆ {m00, m10, m01, m20, m11, m02} := by
    intro m hm
    have hd := (le_totalDegree hm).trans h
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hcases :
        (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) ∨
        (m 0 = 2 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 2) := by omega
    rcases hcases with h1 | h1 | h1 | h1 | h1 | h1
    · left; ext i; fin_cases i <;> simp [m00, h1]
    · right; left; ext i; fin_cases i <;> simp [m10, h1]
    · right; right; left; ext i; fin_cases i <;> simp [m01, h1]
    · right; right; right; left; ext i; fin_cases i <;> simp [m20, h1]
    · right; right; right; right; left; ext i; fin_cases i <;> simp [m11, h1]
    · right; right; right; right; right; ext i; fin_cases i <;> simp [m02, h1]
  have hne : m00 ≠ m10 ∧ m00 ≠ m01 ∧ m00 ≠ m20 ∧ m00 ≠ m11 ∧ m00 ≠ m02 ∧
      m10 ≠ m01 ∧ m10 ≠ m20 ∧ m10 ≠ m11 ∧ m10 ≠ m02 ∧
      m01 ≠ m20 ∧ m01 ≠ m11 ∧ m01 ≠ m02 ∧
      m20 ≠ m11 ∧ m20 ≠ m02 ∧ m11 ≠ m02 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro he
      have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) he
      have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) he
      simp [m00, m10, m01, m20, m11, m02] at h0 h1
  refine ⟨F.coeff m20, F.coeff m11, F.coeff m02, F.coeff m10, F.coeff m01, F.coeff m00, ?_⟩
  have hsum : F = ∑ m ∈ ({m00, m10, m01, m20, m11, m02} : Finset (Fin 2 →₀ ℕ)),
      monomial m (F.coeff m) := by
    conv_lhs => rw [F.as_sum]
    apply Finset.sum_subset hsub
    intro m _ hm
    rw [mem_support_iff, not_ne_iff] at hm
    rw [hm, monomial_zero]
  conv_lhs => rw [hsum]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
    hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1,
    hne.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1,
    hne.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    or_self, not_false_eq_true]
  have e00 : ∀ r : K, monomial m00 r = C r := fun r => rfl
  have e10 : ∀ r : K, monomial m10 r = C r * X 0 := fun r => by rw [C_mul_X_eq_monomial]
  have e01 : ∀ r : K, monomial m01 r = C r * X 1 := fun r => by rw [C_mul_X_eq_monomial]
  have e20 : ∀ r : K, monomial m20 r = C r * X 0 ^ 2 := fun r => by
    rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
  have e02 : ∀ r : K, monomial m02 r = C r * X 1 ^ 2 := fun r => by
    rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
  have e11 : ∀ r : K, monomial m11 r = C r * X 0 * X 1 := fun r => by
    rw [mul_assoc, X, X, monomial_mul, C_mul_monomial, mul_one, mul_one]
  rw [e00, e10, e01, e20, e11, e02]
  ring

lemma totalDegree_le_one_of_linear {K : Type} [Field K] (d e f : K) :
    (C d * X 0 + C e * X 1 + C f : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
  have h1 : (C d * X 0 : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
  have h2 : (C e * X 1 : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
  have h3 : (C f : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by simp [totalDegree_C]
  exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le h1 h2)) h3)

lemma quad_top_ne_zero {K : Type} [Field K] {F : MvPolynomial (Fin 2) K}
    {a b c d e f : K}
    (hF : F = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C f)
    (hd : F.totalDegree = 2) : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
  by_contra! h
  rcases h with ⟨rfl, rfl, rfl⟩
  simp only [map_zero, zero_mul, zero_add] at hF
  have hle := totalDegree_le_one_of_linear d e f
  rw [← hF, hd] at hle
  omega

lemma not_isUnit_linear {K : Type} [Field K] {u₀ u₁ c₀ : K} (hu : u₀ ≠ 0 ∨ u₁ ≠ 0) :
    ¬ IsUnit (C u₀ * X 0 + C u₁ * X 1 + C c₀ : MvPolynomial (Fin 2) K) := by
  intro hunit
  obtain ⟨r, _, hr⟩ := isUnit_mvPoly_eq_C hunit
  rcases hu with h0 | h1
  · have ev0 := congrArg (eval ![0, 0]) hr
    have ev1 := congrArg (eval ![1, 0]) hr
    simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at ev0 ev1
    apply h0; linear_combination ev1 - ev0
  · have ev0 := congrArg (eval ![0, 0]) hr
    have ev1 := congrArg (eval ![0, 1]) hr
    simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at ev0 ev1
    apply h1; linear_combination ev1 - ev0

lemma line_coeffs_not_all_zero {K : Type} [Field K] {F : MvPolynomial (Fin 2) K}
    {a b c d e f : K}
    (hF : F = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C f)
    (hirr : Irreducible F) (hdeg : F.totalDegree = 2)
    (x₀ v : Fin 2 → K) (hv : v 0 ≠ 0 ∨ v 1 ≠ 0) :
    let A2 := a * v 0 ^ 2 + b * v 0 * v 1 + c * v 1 ^ 2
    let A1 := (2 * a * x₀ 0 + b * x₀ 1 + d) * v 0 + (b * x₀ 0 + 2 * c * x₀ 1 + e) * v 1
    let A0 := a * x₀ 0 ^ 2 + b * x₀ 0 * x₀ 1 + c * x₀ 1 ^ 2 + d * x₀ 0 + e * x₀ 1 + f
    A2 ≠ 0 ∨ A1 ≠ 0 ∨ A0 ≠ 0 := by
  intro A2 A1 A0
  by_contra! hall
  rcases hall with ⟨hA2, hA1, hA0⟩
  let L : MvPolynomial (Fin 2) K :=
    C (v 1) * X 0 + C (-v 0) * X 1 + C (v 0 * x₀ 1 - v 1 * x₀ 0)
  have hL_not_unit : ¬ IsUnit L := not_isUnit_linear (by
    rcases hv with h0 | h1
    · right; exact neg_ne_zero.mpr h0
    · left; exact h1)
  have hL_deg : L.totalDegree ≤ 1 := totalDegree_le_one_of_linear _ _ _
  have hdvd : L ∣ F := by
    rcases hv with hv0 | hv1
    · let U : MvPolynomial (Fin 2) K := X 0 - C (x₀ 0)
      let M : MvPolynomial (Fin 2) K :=
        C (c / v 0 ^ 2) * L - C ((b * v 0 + 2 * c * v 1) / v 0 ^ 2) * U -
          C ((b * x₀ 0 + 2 * c * x₀ 1 + e) / v 0)
      refine ⟨M, ?_⟩
      have hX0 : X 0 = U + C (x₀ 0) := by dsimp [U]; ring
      have hX1 : X 1 = C (x₀ 1) + C (v 1 / v 0) * U - C (1 / v 0) * L := by
        dsimp [U, L]
        have h1 : (C (v 0) : MvPolynomial (Fin 2) K) * (C (x₀ 1) + C (v 1 / v 0) * (X 0 - C (x₀ 0)) -
            C (1 / v 0) * (C (v 1) * X 0 + C (-v 0) * X 1 + C (v 0 * x₀ 1 - v 1 * x₀ 0))) =
            (C (v 0) : MvPolynomial (Fin 2) K) * X 1 := by
          have hc1 : (C (v 0) : MvPolynomial (Fin 2) K) * C (v 1 / v 0) = C (v 1) := by
            rw [← map_mul, mul_div_cancel₀ _ hv0]
          have hc2 : (C (v 0) : MvPolynomial (Fin 2) K) * C (1 / v 0) = 1 := by
            rw [← map_mul, mul_one_div_cancel hv0, map_one]
          simp only [map_sub, map_mul, map_neg]
          linear_combination (X 0 - C (x₀ 0)) * hc1 -
            (C (v 1) * X 0 + -C (v 0) * X 1 + (C (v 0) * C (x₀ 1) - C (v 1) * C (x₀ 0))) * hc2
        have hc0 : (C (v 0) : MvPolynomial (Fin 2) K) ≠ 0 := by simp [hv0]
        exact mul_left_cancel₀ hc0 h1.symm
      rw [hF, hX0, hX1]
      -- Clear v 0 ^ 2 in the identity
      have hc02 : (C (v 0 ^ 2) : MvPolynomial (Fin 2) K) ≠ 0 := by simp [hv0]
      apply mul_left_cancel₀ hc02
      have hA2' : (C A2 : MvPolynomial (Fin 2) K) = 0 := by rw [hA2, map_zero]
      have hA1' : (C A1 : MvPolynomial (Fin 2) K) = 0 := by rw [hA1, map_zero]
      have hA0' : (C A0 : MvPolynomial (Fin 2) K) = 0 := by rw [hA0, map_zero]
      dsimp only [A2, A1, A0, M] at hA2' hA1' hA0' ⊢
      have h1 : (C (v 0 ^ 2) : MvPolynomial (Fin 2) K) * C (v 1 / v 0) = C (v 0) * C (v 1) := by
        rw [← map_mul, ← map_mul]; congr 1; field_simp [hv0]
      have h2 : (C (v 0 ^ 2) : MvPolynomial (Fin 2) K) * C (1 / v 0) = C (v 0) := by
        rw [← map_mul]; congr 1; field_simp [hv0]
      have h3 : (C (v 0 ^ 2) : MvPolynomial (Fin 2) K) * C (c / v 0 ^ 2) = C c := by
        rw [← map_mul, mul_div_cancel₀ _ (pow_ne_zero 2 hv0)]
      have h4 : (C (v 0 ^ 2) : MvPolynomial (Fin 2) K) * C ((b * v 0 + 2 * c * v 1) / v 0 ^ 2) =
          C (b * v 0 + 2 * c * v 1) := by
        rw [← map_mul, mul_div_cancel₀ _ (pow_ne_zero 2 hv0)]
      have h5 : (C (v 0 ^ 2) : MvPolynomial (Fin 2) K) * C ((b * x₀ 0 + 2 * c * x₀ 1 + e) / v 0) =
          C (v 0) * C (b * x₀ 0 + 2 * c * x₀ 1 + e) := by
        rw [← map_mul, ← map_mul]; congr 1; field_simp [hv0]
      have h6 : (C (v 0 ^ 2) : MvPolynomial (Fin 2) K) * C (v 1 / v 0) ^ 2 = C (v 1) ^ 2 := by
        rw [← map_pow, ← map_mul, ← map_pow]; congr 1; field_simp [hv0]
      have h7 : (C (v 0 ^ 2) : MvPolynomial (Fin 2) K) * C (1 / v 0) ^ 2 = 1 := by
        rw [← map_pow, ← map_mul]; have : v 0 ^ 2 * (1 / v 0) ^ 2 = 1 := by field_simp [hv0]
        rw [this, map_one]
      have h8 : (C (v 0 ^ 2) : MvPolynomial (Fin 2) K) * (C (v 1 / v 0) * C (1 / v 0)) = C (v 1) := by
        rw [← map_mul, ← map_mul]; congr 1; field_simp [hv0]
      have h9 : (C (v 0 ^ 2) : MvPolynomial (Fin 2) K) = C (v 0) ^ 2 := by rw [map_pow]
      simp only [map_add, map_mul, map_pow, map_ofNat] at hA2' hA1' hA0'
      simp only [map_add, map_mul, map_ofNat] at h4 h5
      linear_combination
        (U ^ 2) * hA2' + (C (v 0) * U) * hA1' + (C (v 0) ^ 2) * hA0' +
        (C b * U ^ 2 + C b * C (x₀ 0) * U + 2 * C c * C (x₀ 1) * U + C e * U) * h1 -
        (C b * U * L + C b * C (x₀ 0) * L + 2 * C c * C (x₀ 1) * L + C e * L) * h2 -
        (L ^ 2) * h3 + (U * L) * h4 + (L) * h5 + (C c * U ^ 2) * h6 + (C c * L ^ 2) * h7 -
        (2 * C c * U * L) * h8 +
        (C a * U ^ 2 + 2 * C a * C (x₀ 0) * U + C a * C (x₀ 0) ^ 2 +
         C b * C (x₀ 0) * C (x₀ 1) + C b * C (x₀ 1) * U + C c * C (x₀ 1) ^ 2 +
         C d * U + C d * C (x₀ 0) + C e * C (x₀ 1) + C f) * h9
    · let V : MvPolynomial (Fin 2) K := X 1 - C (x₀ 1)
      let M : MvPolynomial (Fin 2) K :=
        C (a / v 1 ^ 2) * L + C ((2 * a * v 0 + b * v 1) / v 1 ^ 2) * V +
          C ((2 * a * x₀ 0 + b * x₀ 1 + d) / v 1)
      refine ⟨M, ?_⟩
      have hX1 : X 1 = V + C (x₀ 1) := by dsimp [V]; ring
      have hX0 : X 0 = C (x₀ 0) + C (v 0 / v 1) * V + C (1 / v 1) * L := by
        dsimp [V, L]
        have h1 : (C (v 1) : MvPolynomial (Fin 2) K) * (C (x₀ 0) + C (v 0 / v 1) * (X 1 - C (x₀ 1)) +
            C (1 / v 1) * (C (v 1) * X 0 + C (-v 0) * X 1 + C (v 0 * x₀ 1 - v 1 * x₀ 0))) =
            (C (v 1) : MvPolynomial (Fin 2) K) * X 0 := by
          have hc1 : (C (v 1) : MvPolynomial (Fin 2) K) * C (v 0 / v 1) = C (v 0) := by
            rw [← map_mul, mul_div_cancel₀ _ hv1]
          have hc2 : (C (v 1) : MvPolynomial (Fin 2) K) * C (1 / v 1) = 1 := by
            rw [← map_mul, mul_one_div_cancel hv1, map_one]
          simp only [map_sub, map_mul, map_neg]
          linear_combination (X 1 - C (x₀ 1)) * hc1 +
            (C (v 1) * X 0 + -C (v 0) * X 1 + (C (v 0) * C (x₀ 1) - C (v 1) * C (x₀ 0))) * hc2
        have hc1 : (C (v 1) : MvPolynomial (Fin 2) K) ≠ 0 := by simp [hv1]
        exact mul_left_cancel₀ hc1 h1.symm
      rw [hF, hX0, hX1]
      have hc12 : (C (v 1 ^ 2) : MvPolynomial (Fin 2) K) ≠ 0 := by simp [hv1]
      apply mul_left_cancel₀ hc12
      have hA2' : (C A2 : MvPolynomial (Fin 2) K) = 0 := by rw [hA2, map_zero]
      have hA1' : (C A1 : MvPolynomial (Fin 2) K) = 0 := by rw [hA1, map_zero]
      have hA0' : (C A0 : MvPolynomial (Fin 2) K) = 0 := by rw [hA0, map_zero]
      dsimp only [A2, A1, A0, M] at hA2' hA1' hA0' ⊢
      have h1 : (C (v 1 ^ 2) : MvPolynomial (Fin 2) K) * C (v 0 / v 1) = C (v 1) * C (v 0) := by
        rw [← map_mul, ← map_mul]; congr 1; field_simp [hv1]
      have h2 : (C (v 1 ^ 2) : MvPolynomial (Fin 2) K) * C (1 / v 1) = C (v 1) := by
        rw [← map_mul]; congr 1; field_simp [hv1]
      have h3 : (C (v 1 ^ 2) : MvPolynomial (Fin 2) K) * C (a / v 1 ^ 2) = C a := by
        rw [← map_mul, mul_div_cancel₀ _ (pow_ne_zero 2 hv1)]
      have h4 : (C (v 1 ^ 2) : MvPolynomial (Fin 2) K) * C ((2 * a * v 0 + b * v 1) / v 1 ^ 2) =
          C (2 * a * v 0 + b * v 1) := by
        rw [← map_mul, mul_div_cancel₀ _ (pow_ne_zero 2 hv1)]
      have h5 : (C (v 1 ^ 2) : MvPolynomial (Fin 2) K) * C ((2 * a * x₀ 0 + b * x₀ 1 + d) / v 1) =
          C (v 1) * C (2 * a * x₀ 0 + b * x₀ 1 + d) := by
        rw [← map_mul, ← map_mul]; congr 1; field_simp [hv1]
      have h6 : (C (v 1 ^ 2) : MvPolynomial (Fin 2) K) * C (v 0 / v 1) ^ 2 = C (v 0) ^ 2 := by
        rw [← map_pow, ← map_mul, ← map_pow]; congr 1; field_simp [hv1]
      have h7 : (C (v 1 ^ 2) : MvPolynomial (Fin 2) K) * C (1 / v 1) ^ 2 = 1 := by
        rw [← map_pow, ← map_mul]; have : v 1 ^ 2 * (1 / v 1) ^ 2 = 1 := by field_simp [hv1]
        rw [this, map_one]
      have h8 : (C (v 1 ^ 2) : MvPolynomial (Fin 2) K) * (C (v 0 / v 1) * C (1 / v 1)) = C (v 0) := by
        rw [← map_mul, ← map_mul]; congr 1; field_simp [hv1]
      have h9 : (C (v 1 ^ 2) : MvPolynomial (Fin 2) K) = C (v 1) ^ 2 := by rw [map_pow]
      simp only [map_add, map_mul, map_pow, map_ofNat] at hA2' hA1' hA0'
      simp only [map_add, map_mul, map_ofNat] at h4 h5
      linear_combination
        (V ^ 2) * hA2' + (C (v 1) * V) * hA1' + (C (v 1) ^ 2) * hA0' +
        (2 * C a * C (x₀ 0) * V + C b * V ^ 2 + C b * C (x₀ 1) * V + C d * V) * h1 +
        (2 * C a * C (x₀ 0) * L + C b * V * L + C b * C (x₀ 1) * L + C d * L) * h2 -
        (L ^ 2) * h3 - (V * L) * h4 - (L) * h5 + (C a * V ^ 2) * h6 + (C a * L ^ 2) * h7 +
        (2 * C a * V * L) * h8 +
        (C a * C (x₀ 0) ^ 2 + C b * C (x₀ 0) * C (x₀ 1) + C b * C (x₀ 0) * V +
         C c * V ^ 2 + 2 * C c * C (x₀ 1) * V + C c * C (x₀ 1) ^ 2 +
         C d * C (x₀ 0) + C e * V + C e * C (x₀ 1) + C f) * h9
  obtain ⟨M, hFM⟩ := hdvd
  rcases hirr.isUnit_or_isUnit hFM with hLu | hMu
  · exact hL_not_unit hLu
  · have hM0 : M.totalDegree = 0 := totalDegree_eq_zero_of_isUnit hMu
    have hF_le : F.totalDegree ≤ 1 := by
      rw [hFM]
      calc (L * M).totalDegree ≤ L.totalDegree + M.totalDegree := totalDegree_mul _ _
        _ ≤ 1 + 0 := add_le_add hL_deg hM0.le
        _ = 1 := by omega
    omega

noncomputable def linePoly {K : Type} [Field K] (a b c d e f : K) (x₀ v : Fin 2 → K) : Polynomial K :=
  Polynomial.C (a * v 0 ^ 2 + b * v 0 * v 1 + c * v 1 ^ 2) * Polynomial.X ^ 2 +
  Polynomial.C ((2 * a * x₀ 0 + b * x₀ 1 + d) * v 0 + (b * x₀ 0 + 2 * c * x₀ 1 + e) * v 1) * Polynomial.X +
  Polynomial.C (a * x₀ 0 ^ 2 + b * x₀ 0 * x₀ 1 + c * x₀ 1 ^ 2 + d * x₀ 0 + e * x₀ 1 + f)

lemma linePoly_eval {K : Type} [Field K] {F : MvPolynomial (Fin 2) K} {a b c d e f : K}
    (hF : F = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C f)
    (x₀ v : Fin 2 → K) (t : K) :
    (linePoly a b c d e f x₀ v).eval t = eval (x₀ + t • v) F := by
  rw [hF]
  simp only [linePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, map_add, map_mul, map_pow, eval_C, eval_X,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma linePoly_natDegree_le {K : Type} [Field K] (a b c d e f : K) (x₀ v : Fin 2 → K) :
    (linePoly a b c d e f x₀ v).natDegree ≤ 2 := by
  unfold linePoly
  have h1 : (Polynomial.C (a * v 0 ^ 2 + b * v 0 * v 1 + c * v 1 ^ 2) * Polynomial.X ^ 2).natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_X_pow_le _ 2)
  have h2 : (Polynomial.C ((2 * a * x₀ 0 + b * x₀ 1 + d) * v 0 + (b * x₀ 0 + 2 * c * x₀ 1 + e) * v 1) *
      Polynomial.X).natDegree ≤ 1 := by
    simpa using Polynomial.natDegree_C_mul_X_pow_le
      ((2 * a * x₀ 0 + b * x₀ 1 + d) * v 0 + (b * x₀ 0 + 2 * c * x₀ 1 + e) * v 1) 1
  have h3 : (Polynomial.C (a * x₀ 0 ^ 2 + b * x₀ 0 * x₀ 1 + c * x₀ 1 ^ 2 + d * x₀ 0 + e * x₀ 1 + f)).natDegree ≤ 0 :=
    (Polynomial.natDegree_C _).le
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le h1 (by omega))) (by omega))

lemma linePoly_ne_zero {K : Type} [Field K] {F : MvPolynomial (Fin 2) K} {a b c d e f : K}
    (hF : F = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C f)
    (hirr : Irreducible F) (hdeg : F.totalDegree = 2)
    (x₀ v : Fin 2 → K) (hv : v 0 ≠ 0 ∨ v 1 ≠ 0) :
    linePoly a b c d e f x₀ v ≠ 0 := by
  intro hq
  have h2 := congrArg (fun P : Polynomial K => P.coeff 2) hq
  have h1 := congrArg (fun P : Polynomial K => P.coeff 1) hq
  have h0 := congrArg (fun P : Polynomial K => P.coeff 0) hq
  simp only [linePoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h2 h1 h0
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
    Nat.one_ne_zero, OfNat.zero_ne_ofNat, Nat.reduceEqDiff] at h2 h1 h0
  rcases line_coeffs_not_all_zero hF hirr hdeg x₀ v hv with h | h | h
  · exact h h2
  · exact h h1
  · exact h h0

lemma det4_ne_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {F : MvPolynomial (Fin 2) K}
    {a b c d e f : K}
    (hF : F = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C f)
    (hirr : Irreducible F) (hdeg : F.totalDegree = 2)
    {x₁ x₂ : Fin 2 → K} (hne : x₁ ≠ x₂) (hx₁ : eval x₁ F = 0) (hx₂ : eval x₂ F = 0) :
    4 * a * c * f + b * d * e - a * e ^ 2 - c * d ^ 2 - f * b ^ 2 ≠ 0 := by
  intro hdet
  have hex : ∃ w₀ w₁ w₂ : K, (w₀ ≠ 0 ∨ w₁ ≠ 0 ∨ w₂ ≠ 0) ∧
      2 * a * w₀ + b * w₁ + d * w₂ = 0 ∧
      b * w₀ + 2 * c * w₁ + e * w₂ = 0 ∧
      d * w₀ + e * w₁ + 2 * f * w₂ = 0 := by
    let m11 := 4 * c * f - e ^ 2
    let m12 := e * d - 2 * b * f
    let m13 := b * e - 2 * c * d
    let m22 := 4 * a * f - d ^ 2
    let m23 := b * d - 2 * a * e
    let m33 := 4 * a * c - b ^ 2
    by_cases h1 : m11 ≠ 0 ∨ m12 ≠ 0 ∨ m13 ≠ 0
    · refine ⟨m11, m12, m13, h1, ?_, ?_, ?_⟩
      · dsimp [m11, m12, m13]; linear_combination (2 : K) * hdet
      · dsimp [m11, m12, m13]; ring
      · dsimp [m11, m12, m13]; ring
    · push Not at h1
      by_cases h2' : m12 ≠ 0 ∨ m22 ≠ 0 ∨ m23 ≠ 0
      · refine ⟨m12, m22, m23, h2', ?_, ?_, ?_⟩
        · dsimp [m12, m22, m23]; ring
        · dsimp [m12, m22, m23]; linear_combination (2 : K) * hdet
        · dsimp [m12, m22, m23]; ring
      · push Not at h2'
        by_cases h3 : m13 ≠ 0 ∨ m23 ≠ 0 ∨ m33 ≠ 0
        · refine ⟨m13, m23, m33, h3, ?_, ?_, ?_⟩
          · dsimp [m13, m23, m33]; ring
          · dsimp [m13, m23, m33]; ring
          · dsimp [m13, m23, m33]; linear_combination (2 : K) * hdet
        · push Not at h3
          rcases quad_top_ne_zero hF hdeg with ha | hb | hc
          · refine ⟨-b, 2 * a, 0, Or.inr (Or.inl (mul_ne_zero h2 ha)), by ring, ?_, ?_⟩
            · dsimp [m33] at h3; linear_combination h3.2.2
            · dsimp [m23] at h3; linear_combination -h3.2.1
          · by_cases ha : a ≠ 0
            · refine ⟨-b, 2 * a, 0, Or.inr (Or.inl (mul_ne_zero h2 ha)), by ring, ?_, ?_⟩
              · dsimp [m33] at h3; linear_combination h3.2.2
              · dsimp [m23] at h3; linear_combination -h3.2.1
            · push Not at ha
              exfalso
              dsimp [m33] at h3
              rw [ha] at h3
              have hb2 : b ^ 2 = 0 := by linear_combination -h3.2.2
              exact hb (eq_zero_of_pow_eq_zero hb2)
          · by_cases ha : a ≠ 0
            · refine ⟨-b, 2 * a, 0, Or.inr (Or.inl (mul_ne_zero h2 ha)), by ring, ?_, ?_⟩
              · dsimp [m33] at h3; linear_combination h3.2.2
              · dsimp [m23] at h3; linear_combination -h3.2.1
            · push Not at ha
              have hb0 : b = 0 := by
                dsimp [m33] at h3; rw [ha] at h3
                exact eq_zero_of_pow_eq_zero (n := 2) (by linear_combination -h3.2.2)
              have hd0 : d = 0 := by
                dsimp [m13] at h3; rw [hb0] at h3
                have : 2 * c * d = 0 := by linear_combination -h3.1
                exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hc)
              refine ⟨1, 0, 0, Or.inl one_ne_zero, ?_, ?_, ?_⟩ <;> simp [ha, hb0, hd0]
  obtain ⟨w₀, w₁, w₂, hwnz, he1, he2, he3⟩ := hex
  by_cases hw2 : w₂ ≠ 0
  · let z₀ : Fin 2 → K := ![w₀ / w₂, w₁ / w₂]
    have hzx : 2 * a * z₀ 0 + b * z₀ 1 + d = 0 := by
      dsimp [z₀]; field_simp [hw2]; linear_combination he1
    have hzy : b * z₀ 0 + 2 * c * z₀ 1 + e = 0 := by
      dsimp [z₀]; field_simp [hw2]; linear_combination he2
    have hzz : d * z₀ 0 + e * z₀ 1 + 2 * f = 0 := by
      dsimp [z₀]; field_simp [hw2]; linear_combination he3
    have hFz0 : a * z₀ 0 ^ 2 + b * z₀ 0 * z₀ 1 + c * z₀ 1 ^ 2 + d * z₀ 0 + e * z₀ 1 + f = 0 := by
      apply mul_left_cancel₀ h2
      linear_combination z₀ 0 * hzx + z₀ 1 * hzy + hzz
    have hex_pt : ∃ x : Fin 2 → K, x ≠ z₀ ∧ eval x F = 0 := by
      by_cases h1 : x₁ = z₀
      · exact ⟨x₂, by rw [← h1]; exact hne.symm, hx₂⟩
      · exact ⟨x₁, h1, hx₁⟩
    obtain ⟨x, hxz, hFx⟩ := hex_pt
    let v : Fin 2 → K := x - z₀
    have hv : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h
      apply hxz; ext i; fin_cases i
      · exact sub_eq_zero.mp h.1
      · exact sub_eq_zero.mp h.2
    have hA1 : (2 * a * z₀ 0 + b * z₀ 1 + d) * v 0 + (b * z₀ 0 + 2 * c * z₀ 1 + e) * v 1 = 0 := by
      rw [hzx, hzy]; ring
    have hA2 : a * v 0 ^ 2 + b * v 0 * v 1 + c * v 1 ^ 2 = 0 := by
      have hev1 := linePoly_eval hF z₀ v 1
      have hadd : z₀ + (1 : K) • v = x := by dsimp [v]; ext i; simp
      rw [hadd, hFx] at hev1
      simp only [linePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one] at hev1
      linear_combination hev1 - hA1 - hFz0
    rcases line_coeffs_not_all_zero hF hirr hdeg z₀ v hv with h | h | h
    · exact h hA2
    · exact h hA1
    · exact h hFz0
  · push Not at hw2
    subst hw2
    simp only [mul_zero, add_zero] at he1 he2 he3
    let v : Fin 2 → K := ![w₀, w₁]
    have hv : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      dsimp [v]
      rcases hwnz with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (h rfl).elim
    have hA2 : a * v 0 ^ 2 + b * v 0 * v 1 + c * v 1 ^ 2 = 0 := by
      apply mul_left_cancel₀ h2
      dsimp [v]
      linear_combination w₀ * he1 + w₁ * he2
    have hA1 : (2 * a * x₁ 0 + b * x₁ 1 + d) * v 0 + (b * x₁ 0 + 2 * c * x₁ 1 + e) * v 1 = 0 := by
      dsimp [v]
      linear_combination x₁ 0 * he1 + x₁ 1 * he2 + he3
    have hA0 : a * x₁ 0 ^ 2 + b * x₁ 0 * x₁ 1 + c * x₁ 1 ^ 2 + d * x₁ 0 + e * x₁ 1 + f = 0 := by
      rw [hF] at hx₁
      simpa only [map_add, map_mul, map_pow, eval_C, eval_X] using hx₁
    rcases line_coeffs_not_all_zero hF hirr hdeg x₁ v hv with h | h | h
    · exact h hA2
    · exact h hA1
    · exact h hA0

/-! ### Section 2: Direction map and conic size bound `B.card ≤ p + 1` -/

noncomputable def dir {K : Type} [Field K] (z x : Fin 2 → K) : Option K :=
  if x 0 = z 0 then none else some ((x 1 - z 1) / (x 0 - z 0))

def dirVec {K : Type} [Field K] : Option K → Fin 2 → K
  | none => ![0, 1]
  | some m => ![1, m]

lemma dirVec_ne_zero {K : Type} [Field K] (d : Option K) :
    dirVec d 0 ≠ 0 ∨ dirVec d 1 ≠ 0 := by
  cases d with
  | none => right; simp [dirVec]
  | some m => left; simp [dirVec]

lemma eq_add_smul_dirVec {K : Type} [Field K] {z x : Fin 2 → K} {d : Option K}
    (h : dir z x = d) :
    ∃ t : K, x = z + t • dirVec d ∧ (x ≠ z → t ≠ 0) := by
  unfold dir at h
  split_ifs at h with h0
  · subst h
    refine ⟨x 1 - z 1, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [dirVec, h0]
    · intro hne ht
      apply hne; ext i; fin_cases i
      · exact h0
      · exact sub_eq_zero.mp ht
  · subst h
    refine ⟨x 0 - z 0, ?_, ?_⟩
    · ext i; fin_cases i
      · simp [dirVec]
      · change x 1 = z 1 + (x 0 - z 0) * ((x 1 - z 1) / (x 0 - z 0))
        rw [mul_div_cancel₀ _ (sub_ne_zero.mpr h0)]
        ring
    · intro _ ht; exact h0 (sub_eq_zero.mp ht)

lemma card_filter_dir_le_two {p : ℕ} [Fact p.Prime] {F : MvPolynomial (Fin 2) (ZMod p)}
    {a b c d e f : ZMod p}
    (hF : F = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C f)
    (hirr : Irreducible F) (hdeg : F.totalDegree = 2)
    {B : Finset (Fin 2 → ZMod p)} (hB : ∀ x ∈ B, eval x F = 0)
    (z : Fin 2 → ZMod p) (_hz : z ∉ B) (u : Option (ZMod p)) :
    (B.filter (fun x => dir z x = u)).card ≤ 2 := by
  let q := linePoly a b c d e f z (dirVec u)
  have hq0 : q ≠ 0 := linePoly_ne_zero hF hirr hdeg z (dirVec u) (dirVec_ne_zero u)
  have hqdeg : q.natDegree ≤ 2 := linePoly_natDegree_le a b c d e f z (dirVec u)
  let S := B.filter (fun x => dir z x = u)
  let param : (Fin 2 → ZMod p) → ZMod p := fun x =>
    match u with | none => x 1 - z 1 | some _ => x 0 - z 0
  have hinj : Set.InjOn param (S : Set (Fin 2 → ZMod p)) := by
    intro x hx y hy heq
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    obtain ⟨tx, htx, _⟩ := eq_add_smul_dirVec hx'
    obtain ⟨ty, hty, _⟩ := eq_add_smul_dirVec hy'
    have htx_eq : tx = param x := by
      cases u with
      | none =>
        have := congrArg (fun g : Fin 2 → ZMod p => g 1) htx
        simp [dirVec, param] at this ⊢; linear_combination -this
      | some m =>
        have := congrArg (fun g : Fin 2 → ZMod p => g 0) htx
        simp [dirVec, param] at this ⊢; linear_combination -this
    have hty_eq : ty = param y := by
      cases u with
      | none =>
        have := congrArg (fun g : Fin 2 → ZMod p => g 1) hty
        simp [dirVec, param] at this ⊢; linear_combination -this
      | some m =>
        have := congrArg (fun g : Fin 2 → ZMod p => g 0) hty
        simp [dirVec, param] at this ⊢; linear_combination -this
    rw [htx, hty, htx_eq, hty_eq, heq]
  have hmap : S.image param ⊆ q.roots.toFinset := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    have hxB := (Finset.mem_filter.mp hx).1
    have hxd := (Finset.mem_filter.mp hx).2
    obtain ⟨tx, htx, _⟩ := eq_add_smul_dirVec hxd
    have htx_eq : tx = param x := by
      cases u with
      | none =>
        have := congrArg (fun g : Fin 2 → ZMod p => g 1) htx
        simp [dirVec, param] at this ⊢; linear_combination -this
      | some m =>
        have := congrArg (fun g : Fin 2 → ZMod p => g 0) htx
        simp [dirVec, param] at this ⊢; linear_combination -this
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0]
    dsimp [q]
    rw [Polynomial.IsRoot, linePoly_eval hF z (dirVec u), ← htx_eq, ← htx]
    exact hB x hxB
  calc S.card = (S.image param).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ q.roots.toFinset.card := Finset.card_le_card hmap
    _ ≤ q.roots.card := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := Polynomial.card_roots' q
    _ ≤ 2 := hqdeg

lemma conic_card_le {p : ℕ} [Fact p.Prime] {F : MvPolynomial (Fin 2) (ZMod p)}
    {a b c d e f : ZMod p}
    (hF : F = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C f)
    (hirr : Irreducible F) (hdeg : F.totalDegree = 2)
    {B : Finset (Fin 2 → ZMod p)} (hB : ∀ x ∈ B, eval x F = 0) :
    B.card ≤ p + 1 := by
  by_cases hBe : B = ∅
  · subst hBe; simp
  obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hBe
  let B' := B.erase b₀
  have hFb₀ : a * b₀ 0 ^ 2 + b * b₀ 0 * b₀ 1 + c * b₀ 1 ^ 2 + d * b₀ 0 + e * b₀ 1 + f = 0 := by
    have := hB b₀ hb₀; rw [hF] at this
    simpa only [map_add, map_mul, map_pow, eval_C, eval_X] using this
  let α : ZMod p := 2 * a * b₀ 0 + b * b₀ 1 + d
  let β : ZMod p := b * b₀ 0 + 2 * c * b₀ 1 + e
  let d₀ : Option (ZMod p) := if β = 0 then none else some (-α / β)
  have hmiss : ∀ x ∈ B', dir b₀ x ≠ d₀ := by
    intro x hx hxd
    have hxB : x ∈ B := Finset.mem_of_mem_erase hx
    have hne : x ≠ b₀ := Finset.ne_of_mem_erase hx
    obtain ⟨t, htx, ht0⟩ := eq_add_smul_dirVec hxd
    have ht_ne : t ≠ 0 := ht0 hne
    have hA1 : α * dirVec d₀ 0 + β * dirVec d₀ 1 = 0 := by
      dsimp [d₀]
      split_ifs with hβ
      · simp [dirVec, hβ]
      · simp only [dirVec, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [mul_one, mul_div_cancel₀ _ hβ]; ring
    have hA2_ne : a * dirVec d₀ 0 ^ 2 + b * dirVec d₀ 0 * dirVec d₀ 1 + c * dirVec d₀ 1 ^ 2 ≠ 0 := by
      rcases line_coeffs_not_all_zero hF hirr hdeg b₀ (dirVec d₀) (dirVec_ne_zero d₀) with h | h | h
      · exact h
      · exact (h hA1).elim
      · exact (h hFb₀).elim
    have hev := linePoly_eval hF b₀ (dirVec d₀) t
    rw [← htx, hB x hxB] at hev
    simp only [linePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at hev
    have hprod : (a * dirVec d₀ 0 ^ 2 + b * dirVec d₀ 0 * dirVec d₀ 1 + c * dirVec d₀ 1 ^ 2) * t ^ 2 = 0 := by
      linear_combination hev - t * hA1 - hFb₀
    exact (mul_ne_zero hA2_ne (pow_ne_zero 2 ht_ne)) hprod
  have hinj : Set.InjOn (dir b₀) (B' : Set (Fin 2 → ZMod p)) := by
    intro x hx y hy hxy
    by_contra hne
    let u := dir b₀ x
    obtain ⟨tx, htx, htx0⟩ := eq_add_smul_dirVec (show dir b₀ x = u from rfl)
    obtain ⟨ty, hty, hty0⟩ := eq_add_smul_dirVec (show dir b₀ y = u from hxy.symm)
    have htx_ne : tx ≠ 0 := htx0 (Finset.ne_of_mem_erase hx)
    have hty_ne : ty ≠ 0 := hty0 (Finset.ne_of_mem_erase hy)
    have htxy_ne : tx ≠ ty := fun he => hne (by rw [htx, hty, he])
    let q := linePoly a b c d e f b₀ (dirVec u)
    have hq0 : q ≠ 0 := linePoly_ne_zero hF hirr hdeg b₀ (dirVec u) (dirVec_ne_zero u)
    have hqdeg : q.natDegree ≤ 2 := linePoly_natDegree_le a b c d e f b₀ (dirVec u)
    have hsub : ({0, tx, ty} : Finset (ZMod p)) ⊆ q.roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot]
      dsimp [q]
      rw [linePoly_eval hF b₀ (dirVec u)]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · simpa using hB b₀ hb₀
      · rw [← htx]; exact hB x (Finset.mem_of_mem_erase hx)
      · rw [← hty]; exact hB y (Finset.mem_of_mem_erase hy)
    have h3 : ({0, tx, ty} : Finset (ZMod p)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [htxy_ne]
      · simp [htx_ne.symm, hty_ne.symm]
    have hle : 3 ≤ 2 := by
      calc 3 = ({0, tx, ty} : Finset (ZMod p)).card := h3.symm
        _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ q.roots.card := Multiset.toFinset_card_le _
        _ ≤ q.natDegree := Polynomial.card_roots' q
        _ ≤ 2 := hqdeg
    omega
  have himg_sub : B'.image (dir b₀) ⊆ (Finset.univ : Finset (Option (ZMod p))).erase d₀ := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_erase.mpr ⟨hmiss x hx, Finset.mem_univ _⟩
  have hcard' : B'.card ≤ p := by
    calc B'.card = (B'.image (dir b₀)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.univ : Finset (Option (ZMod p))).erase d₀).card := Finset.card_le_card himg_sub
      _ = Fintype.card (Option (ZMod p)) - 1 := Finset.card_erase_of_mem (Finset.mem_univ d₀)
      _ = p := by simp [ZMod.card]
  have hBcard : B.card = B'.card + 1 := (Finset.card_erase_add_one hb₀).symm
  omega

/-! ### Section 3: Bézout bound `|V(F) ∩ V(G)| ≤ 6` for `deg F = 2, deg G ≤ 3` -/

lemma toPolyY_monomial {K : Type} [Field K] (m : Fin 2 →₀ ℕ) (r : K) :
    toPolyYHom K (monomial m r) =
      Polynomial.C (Polynomial.C r * Polynomial.X ^ (m 0)) * Polynomial.X ^ (m 1) := by
  have hm_eq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
    ext i; fin_cases i <;> simp
  have h1 : monomial m r = C r * X 0 ^ (m 0) * X 1 ^ (m 1) := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, mul_one, monomial_mul, mul_one, ← hm_eq]
  rw [h1, map_mul, map_mul, map_pow, map_pow]
  simp [toPolyYHom, Polynomial.C_mul, Polynomial.C_pow]

lemma toPolyY_coeff_deg {K : Type} [Field K] {G : MvPolynomial (Fin 2) K} {D : ℕ}
    (hG : G.totalDegree ≤ D) (k : ℕ) :
    ((toPolyYHom K G).coeff k).natDegree ≤ D - k ∧ (D < k → (toPolyYHom K G).coeff k = 0) := by
  rw [G.as_sum, map_sum, Polynomial.finsetSum_coeff]
  constructor
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun m hm => ?_⟩
    dsimp only [Function.comp_apply]
    rw [toPolyY_monomial, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hmk
    · have hmd : m 0 + m 1 ≤ D := by
        have := (le_totalDegree hm).trans hG
        rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · simp
  · intro hk
    apply Finset.sum_eq_zero
    intro m hm
    rw [toPolyY_monomial, Polynomial.coeff_C_mul_X_pow]
    have hmd : m 0 + m 1 ≤ D := by
      have := (le_totalDegree hm).trans hG
      rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
    rw [if_neg (by omega)]

lemma toPolyY_cubic_expand {K : Type} [Field K] {G : MvPolynomial (Fin 2) K}
    (hG : G.totalDegree ≤ 3) :
    let g0 := (toPolyYHom K G).coeff 0
    let g1 := (toPolyYHom K G).coeff 1
    let g2 := (toPolyYHom K G).coeff 2
    let g3 := (toPolyYHom K G).coeff 3
    toPolyYHom K G = Polynomial.C g3 * Polynomial.X ^ 3 + Polynomial.C g2 * Polynomial.X ^ 2 +
      Polynomial.C g1 * Polynomial.X + Polynomial.C g0 ∧
    g0.natDegree ≤ 3 ∧ g1.natDegree ≤ 2 ∧ g2.natDegree ≤ 1 ∧ g3.natDegree ≤ 0 := by
  refine ⟨?_, (toPolyY_coeff_deg hG 0).1, (toPolyY_coeff_deg hG 1).1,
    (toPolyY_coeff_deg hG 2).1, (toPolyY_coeff_deg hG 3).1⟩
  apply Polynomial.ext
  intro k
  have hgt : 3 < k → (toPolyYHom K G).coeff k = 0 := (toPolyY_coeff_deg hG k).2
  by_cases hk : k ≤ 3
  · interval_cases k <;>
    · simp [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X]
  · rw [hgt (by omega)]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    have h0 : k ≠ 0 := by omega
    have h1 : 1 ≠ k := by omega
    have h2 : k ≠ 2 := by omega
    have h3 : k ≠ 3 := by omega
    simp [h0, h1, h2, h3]

lemma bezout_monic_y {p : ℕ} [Fact p.Prime]
    {F G : MvPolynomial (Fin 2) (ZMod p)} {a b d e f : ZMod p}
    (hF : F = C a * X 0 ^ 2 + C b * X 0 * X 1 + C (1 : ZMod p) * X 1 ^ 2 + C d * X 0 + C e * X 1 + C f)
    (hirrF : Irreducible F) (hirrG : Irreducible G) (hdegG : G.totalDegree ≤ 3)
    (hneA : ¬ Associated F G) :
    (Finset.univ.filter fun z : Fin 2 → ZMod p => eval z F = 0 ∧ eval z G = 0).card ≤ 6 := by
  let a₁ : Polynomial (ZMod p) := Polynomial.C b * Polynomial.X + Polynomial.C e
  let b₁ : Polynomial (ZMod p) :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X + Polynomial.C f
  have hFy : toPolyYHom (ZMod p) F =
      Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁ := by
    have htoC : ∀ r : ZMod p, toPolyYHom (ZMod p) (C r) = Polynomial.C (Polynomial.C r) := fun r => by
      simp [toPolyYHom]
    have htoX0 : toPolyYHom (ZMod p) (X 0) = Polynomial.C Polynomial.X := by simp [toPolyYHom]
    have htoX1 : toPolyYHom (ZMod p) (X 1) = Polynomial.X := by simp [toPolyYHom]
    rw [hF]
    simp only [map_add, map_mul, map_pow, htoC, htoX0, htoX1, a₁, b₁, map_one]
    ring
  have ha₁_deg : a₁.natDegree ≤ 1 := by
    dsimp [a₁]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simpa using Polynomial.natDegree_C_mul_X_pow_le b 1) (by simp))
  have hb₁_deg : b₁.natDegree ≤ 2 := by
    dsimp [b₁]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_add_le _ _).trans
        (max_le (Polynomial.natDegree_C_mul_X_pow_le a 2)
          (Nat.le_trans (by simpa using Polynomial.natDegree_C_mul_X_pow_le d 1) (by omega))))
        (by simp))
  obtain ⟨hGy, hg0, hg1, hg2, hg3⟩ := toPolyY_cubic_expand hdegG
  set g0 := (toPolyYHom (ZMod p) G).coeff 0
  set g1 := (toPolyYHom (ZMod p) G).coeff 1
  set g2 := (toPolyYHom (ZMod p) G).coeff 2
  set g3 := (toPolyYHom (ZMod p) G).coeff 3
  let q0 := g2 - g3 * a₁
  let Q : Polynomial (Polynomial (ZMod p)) := Polynomial.C g3 * Polynomial.X + Polynomial.C q0
  let u : Polynomial (ZMod p) := g1 - g3 * b₁ - q0 * a₁
  let v : Polynomial (ZMod p) := g0 - q0 * b₁
  have hdiv : toPolyYHom (ZMod p) G =
      Q * toPolyYHom (ZMod p) F + (Polynomial.C u * Polynomial.X + Polynomial.C v) := by
    rw [hGy, hFy]
    dsimp only [Q, q0, u, v]
    simp only [Polynomial.C_sub, Polynomial.C_mul]
    ring
  have hq0_deg : q0.natDegree ≤ 1 := by
    dsimp [q0]
    have hmul : (g3 * a₁).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le (p := g3) (q := a₁)).trans (by omega)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hg2 hmul)
  have hu_deg : u.natDegree ≤ 2 := by
    dsimp [u]
    have hm1 : (g3 * b₁).natDegree ≤ 2 :=
      (Polynomial.natDegree_mul_le (p := g3) (q := b₁)).trans (by omega)
    have hm2 : (q0 * a₁).natDegree ≤ 2 :=
      (Polynomial.natDegree_mul_le (p := q0) (q := a₁)).trans (by omega)
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le hg1 hm1)) hm2)
  have hv_deg : v.natDegree ≤ 3 := by
    dsimp [v]
    have hm1 : (q0 * b₁).natDegree ≤ 3 :=
      (Polynomial.natDegree_mul_le (p := q0) (q := b₁)).trans (by omega)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hg0 hm1)
  let Res : Polynomial (ZMod p) := v ^ 2 - a₁ * u * v + b₁ * u ^ 2
  have hRes_deg : Res.natDegree ≤ 6 := by
    dsimp [Res]
    have h1 : (v ^ 2).natDegree ≤ 6 :=
      (Polynomial.natDegree_pow_le (p := v) (n := 2)).trans (by omega)
    have hau : (a₁ * u).natDegree ≤ 3 :=
      (Polynomial.natDegree_mul_le (p := a₁) (q := u)).trans (by omega)
    have h2 : (a₁ * u * v).natDegree ≤ 6 :=
      (Polynomial.natDegree_mul_le (p := a₁ * u) (q := v)).trans (by omega)
    have hu2 : (u ^ 2).natDegree ≤ 4 :=
      (Polynomial.natDegree_pow_le (p := u) (n := 2)).trans (by omega)
    have h3 : (b₁ * u ^ 2).natDegree ≤ 6 :=
      (Polynomial.natDegree_mul_le (p := b₁) (q := u ^ 2)).trans (by omega)
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)) h3)
  have hRes_ne : Res ≠ 0 := by
    intro hRes0
    by_cases hu0 : u = 0
    · have hv0 : v = 0 := by
        dsimp [Res] at hRes0; rw [hu0] at hRes0
        have : v ^ 2 = 0 := by linear_combination hRes0
        exact eq_zero_of_pow_eq_zero this
      have hdvd : F ∣ G := by
        refine ⟨fromPolyYHom (ZMod p) Q, ?_⟩
        apply toPolyY_injective
        rw [map_mul, toPolyY_fromPolyY, hdiv, hu0, hv0]
        simp [mul_comm]
      obtain ⟨M, hGM⟩ := hdvd
      rcases hirrG.isUnit_or_isUnit hGM with hFu | hMu
      · exact hirrF.not_isUnit hFu
      · exact hneA ⟨hMu.unit, by rw [hGM]; simp⟩
    · let d := EuclideanDomain.gcd u v
      have hd0 : d ≠ 0 := fun h => hu0 (by
        have h1 : d ∣ u := EuclideanDomain.gcd_dvd_left u v
        rw [h, zero_dvd_iff] at h1; exact h1)
      obtain ⟨u₀, hu_eq⟩ : d ∣ u := EuclideanDomain.gcd_dvd_left u v
      obtain ⟨v₀, hv_eq⟩ : d ∣ v := EuclideanDomain.gcd_dvd_right u v
      have hcop : IsCoprime u₀ v₀ := by
        have hbez : d = u * EuclideanDomain.gcdA u v + v * EuclideanDomain.gcdB u v :=
          EuclideanDomain.gcd_eq_gcd_ab u v
        refine ⟨EuclideanDomain.gcdA u v, EuclideanDomain.gcdB u v, ?_⟩
        apply mul_left_cancel₀ hd0
        linear_combination
          EuclideanDomain.gcdA u v * hu_eq.symm + EuclideanDomain.gcdB u v * hv_eq.symm - hbez
      have hquad0 : v₀ ^ 2 - a₁ * u₀ * v₀ + b₁ * u₀ ^ 2 = 0 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hd0)
        have h1 : (d * v₀) ^ 2 - a₁ * (d * u₀) * (d * v₀) + b₁ * (d * u₀) ^ 2 = 0 := by
          rw [← hu_eq, ← hv_eq]; exact hRes0
        linear_combination h1
      have hu₀_dvd : u₀ ∣ v₀ ^ 2 := ⟨a₁ * v₀ - b₁ * u₀, by linear_combination hquad0⟩
      have hu₀_unit : IsUnit u₀ := by
        obtain ⟨s, t, hst⟩ := hcop.pow_right (n := 2)
        obtain ⟨k, hk⟩ := hu₀_dvd
        exact isUnit_iff_exists_inv.mpr ⟨s + t * k, by linear_combination hst - t * hk⟩
      obtain ⟨c₀, hc₀⟩ := hu₀_unit
      let w : Polynomial (ZMod p) := (c₀⁻¹ : (Polynomial (ZMod p))ˣ) * v₀
      have hw_eq : w ^ 2 - a₁ * w + b₁ = 0 := by
        have hcu : (c₀ : Polynomial (ZMod p)) = u₀ := hc₀
        have hc0_ne : (c₀ : Polynomial (ZMod p)) ≠ 0 := c₀.ne_zero
        apply mul_left_cancel₀ (pow_ne_zero 2 hc0_ne)
        have hmul : (c₀ : Polynomial (ZMod p)) * w = v₀ := by
          dsimp [w]; rw [← mul_assoc]; simp
        have hq : ((c₀ : Polynomial (ZMod p)) * w) ^ 2 -
            a₁ * (c₀ : Polynomial (ZMod p)) * ((c₀ : Polynomial (ZMod p)) * w) +
            b₁ * (c₀ : Polynomial (ZMod p)) ^ 2 = 0 := by
          rw [hmul, hcu]; exact hquad0
        linear_combination hq
      let P1 : Polynomial (Polynomial (ZMod p)) := Polynomial.X + Polynomial.C w
      let P2 : Polynomial (Polynomial (ZMod p)) := Polynomial.X + Polynomial.C (a₁ - w)
      have hfacY : toPolyYHom (ZMod p) F = P1 * P2 := by
        rw [hFy]; dsimp [P1, P2]
        have hb₁_eq : b₁ = w * (a₁ - w) := by linear_combination hw_eq
        rw [hb₁_eq, Polynomial.C_mul, Polynomial.C_sub]
        ring
      have hfac : F = fromPolyYHom (ZMod p) P1 * fromPolyYHom (ZMod p) P2 := by
        apply toPolyY_injective
        rw [map_mul, toPolyY_fromPolyY, toPolyY_fromPolyY, hfacY]
      have hnotu : ∀ r : Polynomial (ZMod p), ¬ IsUnit (fromPolyYHom (ZMod p) (Polynomial.X + Polynomial.C r)) := by
        intro r hu
        have hu' : IsUnit (Polynomial.X + Polynomial.C r) := by
          have := hu.map (toPolyYHom (ZMod p))
          rwa [toPolyY_fromPolyY] at this
        have hnd := Polynomial.natDegree_eq_zero_of_isUnit hu'
        have h1 : (Polynomial.X + Polynomial.C r).natDegree = 1 := Polynomial.natDegree_X_add_C r
        omega
      rcases hirrF.isUnit_or_isUnit hfac with h1 | h2
      · exact hnotu w h1
      · exact hnotu (a₁ - w) h2
  -- Now bound common zeros by sum of root multiplicities of Res
  let S := Finset.univ.filter fun z : Fin 2 → ZMod p => eval z F = 0 ∧ eval z G = 0
  have hS_eq : S.card = ∑ x ∈ S.image (· 0), (S.filter fun z => z 0 = x).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun z : Fin 2 → ZMod p => z 0)
      (t := S.image (· 0)) (fun z hz => Finset.mem_image_of_mem _ hz)]
  have hres_zero : ∀ z ∈ S, Res.eval (z 0) = 0 := by
    intro z hz
    have hze := (Finset.mem_filter.mp hz).2
    have hFz : z 1 ^ 2 + a₁.eval (z 0) * z 1 + b₁.eval (z 0) = 0 := by
      have h1 := toPolyY_eval F (z 0) (z 1)
      have hz_eq : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
      rw [hz_eq, hze.1, hFy] at h1
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X] using h1
    have hRz : u.eval (z 0) * z 1 + v.eval (z 0) = 0 := by
      have h1 := toPolyY_eval G (z 0) (z 1)
      have hz_eq : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
      rw [hz_eq, hze.2, hdiv] at h1
      have hFy0 : ((toPolyYHom (ZMod p) F).eval (Polynomial.C (z 1))).eval (z 0) = 0 := by
        rw [toPolyY_eval, hz_eq, hze.1]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h1
      rw [hFy0, mul_zero, zero_add] at h1
      exact h1
    dsimp [Res]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]
    linear_combination
      (v.eval (z 0) - u.eval (z 0) * z 1 - a₁.eval (z 0) * u.eval (z 0)) * hRz +
      u.eval (z 0) ^ 2 * hFz
  have hqy_aux : ∀ αy βy : ZMod p,
      let qy : Polynomial (ZMod p) := Polynomial.X ^ 2 + Polynomial.C αy * Polynomial.X + Polynomial.C βy
      qy ≠ 0 ∧ qy.natDegree ≤ 2 := by
    intro αy βy qy
    refine ⟨fun h => ?_, ?_⟩
    · have h2 := congrArg (fun P : Polynomial (ZMod p) => P.coeff 2) h
      simp [qy] at h2
    · dsimp only [qy]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_add_le _ _).trans
          (max_le (by simp) (Nat.le_trans (by simpa using Polynomial.natDegree_C_mul_X_pow_le αy 1) (by omega))))
          (by simp))
  have hfib : ∀ x ∈ S.image (· 0), (S.filter fun z => z 0 = x).card ≤ Res.rootMultiplicity x := by
    intro x hx
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hx
    set fib := S.filter fun z => z 0 = z₀ 0
    by_cases hux : u.eval (z₀ 0) ≠ 0
    · have hcard1 : fib.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro z₁ hz₁ z₂ hz₂
        have h1 := Finset.mem_filter.mp hz₁
        have h2 := Finset.mem_filter.mp hz₂
        have hR1 : u.eval (z₀ 0) * z₁ 1 + v.eval (z₀ 0) = 0 := by
          have hz_eq : ![z₁ 0, z₁ 1] = z₁ := by ext i; fin_cases i <;> rfl
          have he := toPolyY_eval G (z₁ 0) (z₁ 1)
          rw [hz_eq, (Finset.mem_filter.mp h1.1).2.2, hdiv] at he
          have hF0 : ((toPolyYHom (ZMod p) F).eval (Polynomial.C (z₁ 1))).eval (z₁ 0) = 0 := by
            rw [toPolyY_eval, hz_eq, (Finset.mem_filter.mp h1.1).2.1]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at he
          rw [hF0, mul_zero, zero_add, h1.2] at he
          exact he
        have hR2 : u.eval (z₀ 0) * z₂ 1 + v.eval (z₀ 0) = 0 := by
          have hz_eq : ![z₂ 0, z₂ 1] = z₂ := by ext i; fin_cases i <;> rfl
          have he := toPolyY_eval G (z₂ 0) (z₂ 1)
          rw [hz_eq, (Finset.mem_filter.mp h2.1).2.2, hdiv] at he
          have hF0 : ((toPolyYHom (ZMod p) F).eval (Polynomial.C (z₂ 1))).eval (z₂ 0) = 0 := by
            rw [toPolyY_eval, hz_eq, (Finset.mem_filter.mp h2.1).2.1]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at he
          rw [hF0, mul_zero, zero_add, h2.2] at he
          exact he
        ext i; fin_cases i
        · exact h1.2.trans h2.2.symm
        · change z₁ 1 = z₂ 1; apply mul_left_cancel₀ hux; linear_combination hR1 - hR2
      have hpos : 0 < Res.rootMultiplicity (z₀ 0) :=
        (Polynomial.rootMultiplicity_pos hRes_ne).mpr (hres_zero z₀ hz₀)
      omega
    · push Not at hux
      have hvx : v.eval (z₀ 0) = 0 := by
        have hz_eq : ![z₀ 0, z₀ 1] = z₀ := by ext i; fin_cases i <;> rfl
        have he := toPolyY_eval G (z₀ 0) (z₀ 1)
        rw [hz_eq, (Finset.mem_filter.mp hz₀).2.2, hdiv] at he
        have hF0 : ((toPolyYHom (ZMod p) F).eval (Polynomial.C (z₀ 1))).eval (z₀ 0) = 0 := by
          rw [toPolyY_eval, hz_eq, (Finset.mem_filter.mp hz₀).2.1]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at he
        rw [hF0, mul_zero, zero_add, hux, zero_mul, zero_add] at he
        exact he
      have hdvd_u : Polynomial.X - Polynomial.C (z₀ 0) ∣ u := Polynomial.dvd_iff_isRoot.mpr hux
      have hdvd_v : Polynomial.X - Polynomial.C (z₀ 0) ∣ v := Polynomial.dvd_iff_isRoot.mpr hvx
      have hdvd_res : (Polynomial.X - Polynomial.C (z₀ 0)) ^ 2 ∣ Res := by
        obtain ⟨u', hu'⟩ := hdvd_u
        obtain ⟨v', hv'⟩ := hdvd_v
        refine ⟨v' ^ 2 - a₁ * u' * v' + b₁ * u' ^ 2, ?_⟩
        dsimp only [Res]
        rw [hu', hv']
        ring
      have hmult2 : 2 ≤ Res.rootMultiplicity (z₀ 0) :=
        (Polynomial.le_rootMultiplicity_iff hRes_ne).mpr hdvd_res
      let qy : Polynomial (ZMod p) :=
        Polynomial.X ^ 2 + Polynomial.C (a₁.eval (z₀ 0)) * Polynomial.X + Polynomial.C (b₁.eval (z₀ 0))
      have hqy_ne : qy ≠ 0 := (hqy_aux (a₁.eval (z₀ 0)) (b₁.eval (z₀ 0))).1
      have hqy_deg : qy.natDegree ≤ 2 := (hqy_aux (a₁.eval (z₀ 0)) (b₁.eval (z₀ 0))).2
      have hinj_y : Set.InjOn (fun z : Fin 2 → ZMod p => z 1) (fib : Set (Fin 2 → ZMod p)) := by
        intro z₁ hz₁ z₂ hz₂ heq
        ext i; fin_cases i
        · exact (Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm
        · exact heq
      have hsub_y : fib.image (fun z => z 1) ⊆ qy.roots.toFinset := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        have hzf := Finset.mem_filter.mp hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hqy_ne, Polynomial.IsRoot]
        have h1 := toPolyY_eval F (z 0) (z 1)
        have hz_eq : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
        rw [hz_eq, (Finset.mem_filter.mp hzf.1).2.1, hFy, hzf.2] at h1
        simpa only [qy, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X] using h1
      have hcard2 : fib.card ≤ 2 := by
        calc fib.card = (fib.image (fun z => z 1)).card := (Finset.card_image_of_injOn hinj_y).symm
          _ ≤ qy.roots.toFinset.card := Finset.card_le_card hsub_y
          _ ≤ qy.roots.card := Multiset.toFinset_card_le _
          _ ≤ qy.natDegree := Polynomial.card_roots' qy
          _ ≤ 2 := hqy_deg
      omega
  have himg_sub : S.image (· 0) ⊆ Res.roots.toFinset := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hRes_ne]
    exact hres_zero z hz
  calc S.card = ∑ x ∈ S.image (· 0), (S.filter fun z => z 0 = x).card := hS_eq
    _ ≤ ∑ x ∈ S.image (· 0), Res.rootMultiplicity x := Finset.sum_le_sum hfib
    _ ≤ ∑ x ∈ Res.roots.toFinset, Res.rootMultiplicity x :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => Nat.zero_le _)
    _ = ∑ x ∈ Res.roots.toFinset, Multiset.count x Res.roots := by
        refine Finset.sum_congr rfl fun x _ => (Polynomial.count_roots Res).symm
    _ = Res.roots.card := (Multiset.toFinset_sum_count_eq Res.roots)
    _ ≤ Res.natDegree := Polynomial.card_roots' Res
    _ ≤ 6 := hRes_deg

noncomputable def shearEquiv (K : Type) [Field K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X 0 + X 1, X 1])
    (MvPolynomial.aeval ![X 0 - X 1, X 1])
    (by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp)

lemma shearEquiv_eval {K : Type} [Field K] (P : MvPolynomial (Fin 2) K) (z : Fin 2 → K) :
    eval z (shearEquiv K P) = eval ![z 0 + z 1, z 1] P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [shearEquiv]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    fin_cases i <;> simp [shearEquiv]

lemma shearEquiv_totalDegree_le {K : Type} [Field K] (P : MvPolynomial (Fin 2) K) :
    (shearEquiv K P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro m hm
  have hm_eq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
    ext i; fin_cases i <;> simp
  have h1 : monomial m (P.coeff m) = C (P.coeff m) * X 0 ^ (m 0) * X 1 ^ (m 1) := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, mul_one, monomial_mul, mul_one, ← hm_eq]
  rw [h1, map_mul, map_mul, map_pow, map_pow]
  have h0 : (shearEquiv K (C (P.coeff m))).totalDegree ≤ 0 := by simp [shearEquiv, totalDegree_C]
  have hX0 : (shearEquiv K (X 0)).totalDegree ≤ 1 := by
    have : shearEquiv K (X 0) = X 0 + X 1 := by simp [shearEquiv]
    rw [this]
    exact (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_X]))
  have hX1 : (shearEquiv K (X 1)).totalDegree ≤ 1 := by
    have : shearEquiv K (X 1) = X 1 := by simp [shearEquiv]
    rw [this]; simp [totalDegree_X]
  have hmd : m 0 + m 1 ≤ P.totalDegree := by
    have := le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
  have hp0 : (shearEquiv K (X 0) ^ m 0).totalDegree ≤ m 0 :=
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (m 0) hX0).trans (by omega))
  have hp1 : (shearEquiv K (X 1) ^ m 1).totalDegree ≤ m 1 :=
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (m 1) hX1).trans (by omega))
  have hm0 : (shearEquiv K (C (P.coeff m)) * shearEquiv K (X 0) ^ m 0).totalDegree ≤ m 0 :=
    (totalDegree_mul _ _).trans (by omega)
  exact (totalDegree_mul _ _).trans (by omega)

lemma irreducible_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {x : R}
    (hx : Irreducible x) : Irreducible (e x) := by
  refine ⟨fun hu => hx.not_isUnit (by simpa using hu.map e.symm), fun a b hab => ?_⟩
  have h1 : x = e.symm a * e.symm b := by
    have := congrArg e.symm hab
    simpa [map_mul] using this
  rcases hx.isUnit_or_isUnit h1 with ha | hb
  · left; simpa using ha.map e
  · right; simpa using hb.map e

lemma bezout_le_six {p : ℕ} [Fact p.Prime]
    {F G : MvPolynomial (Fin 2) (ZMod p)} {a b c d e f : ZMod p}
    (hF : F = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C f)
    (hirrF : Irreducible F) (hirrG : Irreducible G)
    (hdegF : F.totalDegree = 2) (hdegG : G.totalDegree ≤ 3) (hneA : ¬ Associated F G) :
    (Finset.univ.filter fun z : Fin 2 → ZMod p => eval z F = 0 ∧ eval z G = 0).card ≤ 6 := by
  have hscaled : ∀ {F' G' : MvPolynomial (Fin 2) (ZMod p)} {a' b' c' d' e' f' : ZMod p},
      F' = C a' * X 0 ^ 2 + C b' * X 0 * X 1 + C c' * X 1 ^ 2 + C d' * X 0 + C e' * X 1 + C f' →
      c' ≠ 0 → Irreducible F' → Irreducible G' → G'.totalDegree ≤ 3 → ¬ Associated F' G' →
      (Finset.univ.filter fun z : Fin 2 → ZMod p => eval z F' = 0 ∧ eval z G' = 0).card ≤ 6 := by
    intro F' G' a' b' c' d' e' f' hF' hc' hiF' hiG' hdG' hne'
    let F'' := C c'⁻¹ * F'
    have hunit : IsUnit (C c'⁻¹ : MvPolynomial (Fin 2) (ZMod p)) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hc')).map C
    have hass : Associated F' F'' := ⟨hunit.unit, by simp [F'', mul_comm]⟩
    have hiF'' : Irreducible F'' := (hass.irreducible_iff).mp hiF'
    have hne'' : ¬ Associated F'' G' := fun h => hne' (hass.trans h)
    have hF'' : F'' = C (c'⁻¹ * a') * X 0 ^ 2 + C (c'⁻¹ * b') * X 0 * X 1 +
        C (1 : ZMod p) * X 1 ^ 2 + C (c'⁻¹ * d') * X 0 + C (c'⁻¹ * e') * X 1 + C (c'⁻¹ * f') := by
      dsimp [F'']; rw [hF']; simp only [map_mul, mul_add]
      have h1 : C c'⁻¹ * C c' = (1 : MvPolynomial (Fin 2) (ZMod p)) := by
        rw [← map_mul, inv_mul_cancel₀ hc', map_one]
      linear_combination (X 1 ^ 2) * h1
    have hset : (Finset.univ.filter fun z : Fin 2 → ZMod p => eval z F' = 0 ∧ eval z G' = 0) =
        (Finset.univ.filter fun z : Fin 2 → ZMod p => eval z F'' = 0 ∧ eval z G' = 0) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, F'', map_mul, eval_C,
        mul_eq_zero, inv_eq_zero, hc', false_or]
    rw [hset]
    exact bezout_monic_y hF'' hiF'' hiG' hdG' hne''
  by_cases hc : c ≠ 0
  · exact hscaled hF hc hirrF hirrG hdegG hneA
  · push Not at hc
    by_cases ha : a ≠ 0
    · let sw := MvPolynomial.renameEquiv (ZMod p) (Equiv.swap (0 : Fin 2) 1)
      have hF' : sw F = C c * X 0 ^ 2 + C b * X 0 * X 1 + C a * X 1 ^ 2 +
          C e * X 0 + C d * X 1 + C f := by
        rw [hF]; simp [sw, MvPolynomial.renameEquiv_apply, map_add, map_mul, map_pow]; ring
      have hiF' : Irreducible (sw F) := irreducible_map_ringEquiv sw.toRingEquiv hirrF
      have hiG' : Irreducible (sw G) := irreducible_map_ringEquiv sw.toRingEquiv hirrG
      have hne' : ¬ Associated (sw F) (sw G) := fun h => hneA (by
        obtain ⟨u, hu⟩ := h
        refine ⟨(u.isUnit.map sw.symm).unit, ?_⟩
        have := congrArg sw.symm hu
        simpa [map_mul] using this)
      have hdG' : (sw G).totalDegree ≤ 3 := by
        have hle : (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) G).totalDegree ≤ G.totalDegree :=
          MvPolynomial.totalDegree_rename_le _ _
        exact hle.trans hdegG
      have hbij : (Finset.univ.filter fun z : Fin 2 → ZMod p => eval z F = 0 ∧ eval z G = 0).card =
          (Finset.univ.filter fun z : Fin 2 → ZMod p => eval z (sw F) = 0 ∧ eval z (sw G) = 0).card := by
        apply Finset.card_bij (fun z _ => z ∘ Equiv.swap (0 : Fin 2) 1)
        · intro z hz
          have hze := (Finset.mem_filter.mp hz).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · dsimp [sw]; rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
            simpa [Function.comp_def] using hze.1
          · dsimp [sw]; rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
            simpa [Function.comp_def] using hze.2
        · intro z₁ _ z₂ _ heq
          ext i; have := congrFun heq (Equiv.swap (0 : Fin 2) 1 i); simpa using this
        · intro w hw
          refine ⟨w ∘ Equiv.swap (0 : Fin 2) 1, ?_, by ext i; simp⟩
          have hwe := (Finset.mem_filter.mp hw).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · have h1 := hwe.1
            dsimp [sw] at h1; rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename] at h1
            exact h1
          · have h2 := hwe.2
            dsimp [sw] at h2; rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename] at h2
            exact h2
      rw [hbij]
      exact hscaled hF' ha hiF' hiG' hdG' hne'
    · push Not at ha
      have hb : b ≠ 0 := by
        rcases quad_top_ne_zero hF hdegF with h | h | h
        · exact (h ha).elim
        · exact h
        · exact (h hc).elim
      let sh := shearEquiv (ZMod p)
      have hF' : sh F = C 0 * X 0 ^ 2 + C b * X 0 * X 1 + C b * X 1 ^ 2 +
          C d * X 0 + C (d + e) * X 1 + C f := by
        have hC : ∀ r : ZMod p, sh (C r) = C r := fun r => by simp [sh, shearEquiv]
        have hX0 : sh (X 0) = X 0 + X 1 := by simp [sh, shearEquiv]
        have hX1 : sh (X 1) = X 1 := by simp [sh, shearEquiv]
        rw [hF, ha, hc]
        simp only [map_add, map_mul, map_pow, hC, hX0, hX1, map_zero]
        ring
      have hiF' : Irreducible (sh F) := irreducible_map_ringEquiv sh.toRingEquiv hirrF
      have hiG' : Irreducible (sh G) := irreducible_map_ringEquiv sh.toRingEquiv hirrG
      have hne' : ¬ Associated (sh F) (sh G) := fun h => hneA (by
        obtain ⟨u, hu⟩ := h
        refine ⟨(u.isUnit.map sh.symm).unit, ?_⟩
        have := congrArg sh.symm hu
        simpa [map_mul] using this)
      have hdG' : (sh G).totalDegree ≤ 3 := (shearEquiv_totalDegree_le G).trans hdegG
      have hbij : (Finset.univ.filter fun z : Fin 2 → ZMod p => eval z F = 0 ∧ eval z G = 0).card =
          (Finset.univ.filter fun z : Fin 2 → ZMod p => eval z (sh F) = 0 ∧ eval z (sh G) = 0).card := by
        apply Finset.card_bij (fun z _ => ![z 0 - z 1, z 1])
        · intro z hz
          have hze := (Finset.mem_filter.mp hz).2
          have hz_eq : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · dsimp [sh]; rw [shearEquiv_eval]; simp [hz_eq, hze.1]
          · dsimp [sh]; rw [shearEquiv_eval]; simp [hz_eq, hze.2]
        · intro z₁ _ z₂ _ heq
          have h0 := congrFun heq 0; have h1 := congrFun heq 1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
          ext i; fin_cases i
          · change z₁ 0 = z₂ 0; linear_combination h0 + h1
          · exact h1
        · intro w hw
          have hwe := (Finset.mem_filter.mp hw).2
          refine ⟨![w 0 + w 1, w 1], ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · have h1 := hwe.1; dsimp [sh] at h1; rwa [shearEquiv_eval] at h1
            · have h2 := hwe.2; dsimp [sh] at h2; rwa [shearEquiv_eval] at h2
          · ext i; fin_cases i <;> simp
      rw [hbij]
      exact hscaled hF' hb hiF' hiG' hdG' hne'

/-! ### Section 4: Quadratic square-value bound and external secant count -/

lemma card_isSquare_zmod {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    2 * (Finset.univ.filter fun u : ZMod p => IsSquare u).card ≤ p + 1 := by
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  let S0 := Finset.univ.filter fun u : ZMod p => u ≠ 0 ∧ IsSquare u
  have hsub : (Finset.univ.filter fun u : ZMod p => IsSquare u) ⊆ insert 0 S0 := by
    intro u hu
    by_cases h0 : u = 0
    · simp [h0]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, (Finset.mem_filter.mp hu).2⟩)
  have hsq_card : 2 * S0.card ≤ p - 1 := by
    let NZ := (Finset.univ : Finset (ZMod p)).erase 0
    have hNZ : NZ.card = p - 1 := by simp [NZ, ZMod.card]
    have hfib : NZ.card = ∑ u ∈ S0, (NZ.filter fun y => y * y = u).card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun y : ZMod p => y * y) (t := S0)]
      intro y hy
      have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero hy0 hy0, ⟨y, rfl⟩⟩
    have hge2 : ∀ u ∈ S0, 2 ≤ (NZ.filter fun y => y * y = u).card := by
      intro u hu
      obtain ⟨hu0, y, rfl⟩ := (Finset.mem_filter.mp hu).2
      have hy0 : y ≠ 0 := fun h => hu0 (by simp [h])
      have hne : y ≠ -y := fun h => h2ne (by
        have : (2 : ZMod p) * y = 0 := by linear_combination h
        exact (mul_eq_zero.mp this).resolve_right hy0)
      have hpair : ({y, -y} : Finset (ZMod p)) ⊆ NZ.filter fun t => t * t = y * y := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hy0, Finset.mem_univ _⟩, by ring⟩
      calc 2 = ({y, -y} : Finset (ZMod p)).card := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hpair
    have hsum := Finset.sum_le_sum hge2
    rw [Finset.sum_const, smul_eq_mul, mul_comm, ← hfib, hNZ] at hsum
    exact hsum
  have hle1 : (Finset.univ.filter fun u : ZMod p => IsSquare u).card ≤ S0.card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  omega

lemma card_quad_curve_le {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α β γ : ZMod p} (_hα : α ≠ 0) (hdisc : β ^ 2 - 4 * α * γ ≠ 0) :
    (Finset.univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = α * q.1 ^ 2 + β * q.1 + γ).card ≤ p + 1 := by
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  set E := Finset.univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = α * q.1 ^ 2 + β * q.1 + γ
  by_cases hEe : E = ∅
  · rw [hEe]; simp
  obtain ⟨⟨m₀, y₀⟩, hm₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEe
  have hE0 : y₀ ^ 2 = α * m₀ ^ 2 + β * m₀ + γ := (Finset.mem_filter.mp hm₀).2
  let E_same := E.filter fun q => q.1 = m₀
  let E_diff := E.filter fun q => q.1 ≠ m₀
  have hsplit : E.card = E_same.card + E_diff.card :=
    (Finset.card_filter_add_card_filter_not (s := E) (fun q : ZMod p × ZMod p => q.1 = m₀)).symm
  let slope : ZMod p × ZMod p → ZMod p := fun q => (q.2 - y₀) / (q.1 - m₀)
  have hslope_eq : ∀ q ∈ E_diff,
      (slope q ^ 2 - α) * (q.1 - m₀) + (2 * y₀ * slope q - (2 * α * m₀ + β)) = 0 := by
    intro q hq
    have hqE : q.2 ^ 2 = α * q.1 ^ 2 + β * q.1 + γ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    have hqne : q.1 - m₀ ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hq).2
    have hq2 : q.2 = y₀ + slope q * (q.1 - m₀) := by
      dsimp [slope]; rw [div_mul_cancel₀ _ hqne]; ring
    apply mul_left_cancel₀ hqne
    have hsub : q.2 ^ 2 - y₀ ^ 2 = α * (q.1 ^ 2 - m₀ ^ 2) + β * (q.1 - m₀) := by
      linear_combination hqE - hE0
    rw [hq2] at hsub
    linear_combination hsub
  have hno_both : ∀ t : ZMod p, ¬ (t ^ 2 - α = 0 ∧ 2 * y₀ * t - (2 * α * m₀ + β) = 0) := by
    intro t ⟨ht1, ht2⟩
    apply hdisc
    have h1 : t ^ 2 = α := sub_eq_zero.mp ht1
    have h2 : 2 * y₀ * t = 2 * α * m₀ + β := sub_eq_zero.mp ht2
    linear_combination (2 * y₀ * t + (2 * α * m₀ + β)) * (h2.symm) +
      4 * y₀ ^ 2 * h1 + 4 * α * hE0
  have hinj : Set.InjOn slope (E_diff : Set (ZMod p × ZMod p)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h1 := hslope_eq q₁ hq₁
    have h2 := hslope_eq q₂ hq₂
    rw [heq] at h1
    have hden_ne : slope q₂ ^ 2 - α ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at h2
      exact hno_both (slope q₂) ⟨h0, h2⟩
    have hx : q₁.1 = q₂.1 := by
      have hdiff : (slope q₂ ^ 2 - α) * (q₁.1 - q₂.1) = 0 := by linear_combination h1 - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hden_ne)
    have hne2 : q₂.1 - m₀ ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hq₂).2
    have hy : q₁.2 = q₂.2 := by
      have hq1_2 : q₁.2 = y₀ + slope q₁ * (q₁.1 - m₀) := by
        dsimp [slope]; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (Finset.mem_filter.mp hq₁).2)]; ring
      have hq2_2 : q₂.2 = y₀ + slope q₂ * (q₂.1 - m₀) := by
        dsimp [slope]; rw [div_mul_cancel₀ _ hne2]; ring
      rw [hq1_2, hq2_2, heq, hx]
    exact Prod.ext hx hy
  by_cases hy0 : y₀ = 0
  · have hsame1 : E_same.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro q₁ hq₁ q₂ hq₂
      have h1E := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
      have h1m := (Finset.mem_filter.mp hq₁).2
      have h2E := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
      have h2m := (Finset.mem_filter.mp hq₂).2
      have h1y : q₁.2 = 0 := eq_zero_of_pow_eq_zero (n := 2) (by rw [h1m] at h1E; rw [hy0] at hE0; linear_combination h1E - hE0)
      have h2y : q₂.2 = 0 := eq_zero_of_pow_eq_zero (n := 2) (by rw [h2m] at h2E; rw [hy0] at hE0; linear_combination h2E - hE0)
      exact Prod.ext (h1m.trans h2m.symm) (h1y.trans h2y.symm)
    have hdiff_le : E_diff.card ≤ p := by
      calc E_diff.card = (E_diff.image slope).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
        _ = p := ZMod.card p
    omega
  · have hsame2 : E_same.card ≤ 2 := by
      have hsub : E_same ⊆ {(m₀, y₀), (m₀, -y₀)} := by
        intro q hq
        have hqE := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        have hqm := (Finset.mem_filter.mp hq).2
        rw [hqm] at hqE
        have hsq : (q.2 - y₀) * (q.2 + y₀) = 0 := by linear_combination hqE - hE0
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases mul_eq_zero.mp hsq with h | h
        · left; exact Prod.ext hqm (sub_eq_zero.mp h)
        · right; exact Prod.ext hqm (eq_neg_of_add_eq_zero_left h)
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    let t₀ : ZMod p := (2 * α * m₀ + β) / (2 * y₀)
    have hmiss : t₀ ∉ E_diff.image slope := by
      intro hmem
      obtain ⟨q, hq, hqt⟩ := Finset.mem_image.mp hmem
      have he := hslope_eq q hq
      rw [hqt] at he
      have hlin0 : 2 * y₀ * t₀ - (2 * α * m₀ + β) = 0 := by
        dsimp [t₀]; rw [mul_div_cancel₀ _ (mul_ne_zero h2ne hy0)]; ring
      have hden_ne : t₀ ^ 2 - α ≠ 0 := fun h0 => hno_both t₀ ⟨h0, hlin0⟩
      rw [hlin0, add_zero] at he
      exact (sub_ne_zero.mpr (Finset.mem_filter.mp hq).2) ((mul_eq_zero.mp he).resolve_left hden_ne)
    have hdiff_le : E_diff.card ≤ p - 1 := by
      have hsub : E_diff.image slope ⊆ (Finset.univ : Finset (ZMod p)).erase t₀ := fun t ht =>
        Finset.mem_erase.mpr ⟨fun he => hmiss (he ▸ ht), Finset.mem_univ _⟩
      calc E_diff.card = (E_diff.image slope).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.univ : Finset (ZMod p)).erase t₀).card := Finset.card_le_card hsub
        _ = p - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ t₀)]; simp [ZMod.card]
    omega

lemma card_quad_isSquare_le {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α β γ : ZMod p} (hdisc : β ^ 2 - 4 * α * γ ≠ 0) :
    2 * (Finset.univ.filter fun m : ZMod p => IsSquare (α * m ^ 2 + β * m + γ)).card ≤ p + 3 := by
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  by_cases hα : α = 0
  · subst hα
    have hβ : β ≠ 0 := fun h => hdisc (by simp [h])
    have hbij : (Finset.univ.filter fun m : ZMod p => IsSquare (0 * m ^ 2 + β * m + γ)).card =
        (Finset.univ.filter fun u : ZMod p => IsSquare u).card := by
      apply Finset.card_bij (fun m _ => β * m + γ)
      · intro m hm; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hm).2⟩
      · intro m₁ _ m₂ _ heq; apply mul_left_cancel₀ hβ; linear_combination heq
      · intro u hu
        refine ⟨(u - γ) / β, ?_, by rw [mul_div_cancel₀ _ hβ]; ring⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have heq : 0 * ((u - γ) / β) ^ 2 + β * ((u - γ) / β) + γ = u := by
          rw [zero_mul, zero_add, mul_div_cancel₀ _ hβ]; ring
        rw [heq]; exact (Finset.mem_filter.mp hu).2
    rw [hbij]
    have := card_isSquare_zmod hp
    omega
  · set E := Finset.univ.filter fun q : ZMod p × ZMod p => q.2 ^ 2 = α * q.1 ^ 2 + β * q.1 + γ
    set M := Finset.univ.filter fun m : ZMod p => IsSquare (α * m ^ 2 + β * m + γ)
    let M0 := M.filter fun m => α * m ^ 2 + β * m + γ = 0
    let M1 := M.filter fun m => α * m ^ 2 + β * m + γ ≠ 0
    have hM_split : M.card = M0.card + M1.card :=
      (Finset.card_filter_add_card_filter_not (s := M)
        (fun m : ZMod p => α * m ^ 2 + β * m + γ = 0)).symm
    have hM0_le : M0.card ≤ 2 := by
      let q : Polynomial (ZMod p) :=
        Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X + Polynomial.C γ
      have hq0 : q ≠ 0 := by
        intro h
        have h2 := congrArg (fun P : Polynomial (ZMod p) => P.coeff 2) h
        simp [q] at h2
        exact hα h2
      have hqdeg : q.natDegree ≤ 2 := by
        dsimp [q]
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_add_le _ _).trans
            (max_le (Polynomial.natDegree_C_mul_X_pow_le α 2)
              (Nat.le_trans (by simpa using Polynomial.natDegree_C_mul_X_pow_le β 1) (by omega))))
            (by simp))
      have hsub : M0 ⊆ q.roots.toFinset := by
        intro m hm
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot]
        simpa [q] using (Finset.mem_filter.mp hm).2
      calc M0.card ≤ q.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ q.roots.card := Multiset.toFinset_card_le _
        _ ≤ q.natDegree := Polynomial.card_roots' q
        _ ≤ 2 := hqdeg
    have hE_ge : M0.card + 2 * M1.card ≤ E.card := by
      have hfib : E.card = ∑ m ∈ M, (E.filter fun q => q.1 = m).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := M)]
        intro q hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q.2, by rw [← sq]; exact (Finset.mem_filter.mp hq).2.symm⟩⟩
      have hsplitE : ∑ m ∈ M, (E.filter fun q => q.1 = m).card =
          (∑ m ∈ M0, (E.filter fun q => q.1 = m).card) +
          (∑ m ∈ M1, (E.filter fun q => q.1 = m).card) :=
        (Finset.sum_filter_add_sum_filter_not M (fun m => α * m ^ 2 + β * m + γ = 0) _).symm
      have hge1 : M0.card ≤ ∑ m ∈ M0, (E.filter fun q => q.1 = m).card := by
        calc M0.card = ∑ _m ∈ M0, 1 := by simp
          _ ≤ ∑ m ∈ M0, (E.filter fun q => q.1 = m).card := Finset.sum_le_sum fun m hm => by
            have h0 : α * m ^ 2 + β * m + γ = 0 := (Finset.mem_filter.mp hm).2
            have hmem : (m, (0 : ZMod p)) ∈ E.filter fun q => q.1 = m := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              simp [h0]
            exact Finset.card_pos.mpr ⟨(m, (0 : ZMod p)), hmem⟩
      have hge2 : 2 * M1.card ≤ ∑ m ∈ M1, (E.filter fun q => q.1 = m).card := by
        calc 2 * M1.card = ∑ _m ∈ M1, 2 := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun m hm => by
            have hmM := (Finset.mem_filter.mp hm).1
            have hmne := (Finset.mem_filter.mp hm).2
            obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hmM).2
            have hy0 : y ≠ 0 := fun h => hmne (by rw [hy, h, mul_zero])
            have hne : (m, y) ≠ (m, -y) := fun h => by
              have hy' : y = -y := congrArg Prod.snd h
              have : (2 : ZMod p) * y = 0 := by linear_combination hy'
              exact h2ne ((mul_eq_zero.mp this).resolve_right hy0)
            have hpair : ({(m, y), (m, -y)} : Finset (ZMod p × ZMod p)) ⊆ E.filter fun q => q.1 = m := by
              intro q hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [sq, ← hy]⟩, rfl⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [neg_sq, sq, ← hy]⟩, rfl⟩
            calc 2 = ({(m, y), (m, -y)} : Finset (ZMod p × ZMod p)).card := (Finset.card_pair hne).symm
              _ ≤ _ := Finset.card_le_card hpair
      omega
    have hE_le : E.card ≤ p + 1 := card_quad_curve_le hp hα hdisc
    omega

lemma collinear_of_same_dir {K : Type} [Field K] {z x y : Fin 2 → K} {u : Option K}
    (hx : dir z x = u) (hy : dir z y = u) :
    Collinear K ({x, y, z} : Set (Fin 2 → K)) := by
  rw [collinear_iff_of_mem (show z ∈ ({x, y, z} : Set (Fin 2 → K)) by simp)]
  refine ⟨dirVec u, ?_⟩
  obtain ⟨tx, htx, _⟩ := eq_add_smul_dirVec hx
  obtain ⟨ty, hty, _⟩ := eq_add_smul_dirVec hy
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨tx, by rw [vadd_eq_add, add_comm, htx]⟩
  · exact ⟨ty, by rw [vadd_eq_add, add_comm, hty]⟩
  · exact ⟨0, by simp⟩

lemma external_secant_bound {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {F : MvPolynomial (Fin 2) (ZMod p)} {a b c d e f : ZMod p}
    (hF : F = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C f)
    (hirr : Irreducible F) (hdeg : F.totalDegree = 2)
    {B : Finset (Fin 2 → ZMod p)} (hB : ∀ x ∈ B, eval x F = 0)
    {z : Fin 2 → ZMod p} (hzF : eval z F ≠ 0) :
    2 * B.card ≤ p + 5 +
      ((B ×ˢ B).filter fun t => t.1 ≠ t.2 ∧ Collinear (ZMod p) {t.1, t.2, z}).card := by
  by_cases hB1 : B.card ≤ 1
  · omega
  have hB2 : 2 ≤ B.card := by omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  have hdet := det4_ne_zero h2ne hF hirr hdeg hne12 (hB x₁ hx₁) (hB x₂ hx₂)
  have hzB : z ∉ B := fun hz => hzF (hB z hz)
  set R := (B ×ˢ B).filter fun t => t.1 ≠ t.2 ∧ Collinear (ZMod p) {t.1, t.2, z}
  let Bdir (u : Option (ZMod p)) := B.filter fun x => dir z x = u
  let active := (Finset.univ : Finset (Option (ZMod p))).filter fun u => (Bdir u).Nonempty
  have hB_sum : B.card = ∑ u ∈ active, (Bdir u).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := dir z) (t := active)]
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩⟩
  have hR_ge : ∑ u ∈ active, (Bdir u).card * ((Bdir u).card - 1) ≤ R.card := by
    let P (u : Option (ZMod p)) := (Bdir u ×ˢ Bdir u).filter fun t => t.1 ≠ t.2
    have hP_card : ∀ u, (P u).card = (Bdir u).card * ((Bdir u).card - 1) := by
      intro u
      have hdiag : (Bdir u ×ˢ Bdir u).card =
          ((Bdir u ×ˢ Bdir u).filter fun t => t.1 = t.2).card + (P u).card :=
        (Finset.card_filter_add_card_filter_not (s := Bdir u ×ˢ Bdir u) _).symm
      have hd_eq : ((Bdir u ×ˢ Bdir u).filter fun t => t.1 = t.2).card = (Bdir u).card := by
        apply Finset.card_bij (fun t _ => t.1)
        · intro t ht; exact (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
        · intro t₁ ht₁ t₂ ht₂ heq
          have e1 := (Finset.mem_filter.mp ht₁).2
          have e2 := (Finset.mem_filter.mp ht₂).2
          exact Prod.ext heq (e1.symm.trans (heq.trans e2))
        · intro x hx
          exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
      rw [Finset.card_product, hd_eq] at hdiag
      rcases Nat.eq_zero_or_pos (Bdir u).card with h0 | hpos
      · rw [h0] at hdiag ⊢; omega
      · have : (Bdir u).card * (Bdir u).card = (Bdir u).card * ((Bdir u).card - 1) + (Bdir u).card := by
          cases h : (Bdir u).card with
          | zero => omega
          | succ k => simp [Nat.mul_succ]
        omega
    have hdisj : (active : Set (Option (ZMod p))).PairwiseDisjoint P := by
      intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht₁).1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht₂).1).1).2
      exact hne (h1.symm.trans h2)
    have hsub : active.biUnion P ⊆ R := by
      intro t ht
      obtain ⟨u, _, htu⟩ := Finset.mem_biUnion.mp ht
      have ht1 := Finset.mem_filter.mp htu
      have hp1 := Finset.mem_product.mp ht1.1
      have hb1 := Finset.mem_filter.mp hp1.1
      have hb2 := Finset.mem_filter.mp hp1.2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hb1.1, hb2.1⟩, ht1.2, collinear_of_same_dir hb1.2 hb2.2⟩
    calc ∑ u ∈ active, (Bdir u).card * ((Bdir u).card - 1)
        = ∑ u ∈ active, (P u).card := Finset.sum_congr rfl fun u _ => (hP_card u).symm
      _ = (active.biUnion P).card := (Finset.card_biUnion hdisj).symm
      _ ≤ R.card := Finset.card_le_card hsub
  have hstep : 2 * B.card ≤ 2 * active.card + R.card := by
    have hpt : ∀ u ∈ active, 2 * (Bdir u).card ≤ 2 + (Bdir u).card * ((Bdir u).card - 1) := by
      intro u _
      have hle2 := card_filter_dir_le_two hF hirr hdeg hB z hzB u
      interval_cases (Bdir u).card <;> omega
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, ← hB_sum] at hsum
    omega
  -- Now prove 2 * active.card ≤ p + 5 via quadratic discriminant
  let Fz : ZMod p := a * z 0 ^ 2 + b * z 0 * z 1 + c * z 1 ^ 2 + d * z 0 + e * z 1 + f
  have hFz_ne : Fz ≠ 0 := by
    intro h0; apply hzF; rw [hF]
    simpa only [map_add, map_mul, map_pow, eval_C, eval_X] using h0
  let B₀ : ZMod p := 2 * a * z 0 + b * z 1 + d
  let B₁ : ZMod p := b * z 0 + 2 * c * z 1 + e
  let α : ZMod p := B₁ ^ 2 - 4 * Fz * c
  let β : ZMod p := 2 * B₀ * B₁ - 4 * Fz * b
  let γ : ZMod p := B₀ ^ 2 - 4 * Fz * a
  have hdisc : β ^ 2 - 4 * α * γ ≠ 0 := by
    have hid : β ^ 2 - 4 * α * γ =
        -(16 : ZMod p) * Fz * (4 * a * c * f + b * d * e - a * e ^ 2 - c * d ^ 2 - f * b ^ 2) := by
      dsimp [α, β, γ, B₀, B₁, Fz]; ring
    rw [hid]
    have h16 : (16 : ZMod p) ≠ 0 := by
      have : (16 : ZMod p) = (2 : ZMod p) ^ 4 := by norm_num
      rw [this]; exact pow_ne_zero 4 h2ne
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h16) hFz_ne) hdet
  let active_m := Finset.univ.filter fun m : ZMod p => (Bdir (some m)).Nonempty
  have hactive_le : active.card ≤ active_m.card + 1 := by
    have hsub : active ⊆ insert none (active_m.image some) := by
      intro u hu
      cases u with
      | none => simp
      | some m =>
        exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem some (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩))
    calc active.card ≤ (insert none (active_m.image some)).card := Finset.card_le_card hsub
      _ ≤ (active_m.image some).card + 1 := Finset.card_insert_le _ _
      _ = active_m.card + 1 := by rw [Finset.card_image_of_injective _ (Option.some_injective (ZMod p))]
  have hactive_sq : active_m ⊆ Finset.univ.filter fun m : ZMod p => IsSquare (α * m ^ 2 + β * m + γ) := by
    intro m hm
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hm).2
    have hxB := (Finset.mem_filter.mp hx).1
    have hxd := (Finset.mem_filter.mp hx).2
    obtain ⟨t, htx, _⟩ := eq_add_smul_dirVec hxd
    have hev := linePoly_eval hF z (dirVec (some m)) t
    rw [← htx, hB x hxB] at hev
    simp only [linePoly, dirVec, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, mul_one] at hev
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine ⟨2 * (a + b * m + c * m ^ 2) * t + (B₀ + B₁ * m), ?_⟩
    dsimp [α, β, γ, B₀, B₁, Fz]
    linear_combination -4 * (a + b * m + c * m ^ 2) * hev
  have hsq_bound := card_quad_isSquare_le hp hdisc
  have hm_bound : 2 * active_m.card ≤ p + 3 :=
    (Nat.mul_le_mul_left 2 (Finset.card_le_card hactive_sq)).trans hsq_bound
  omega

/-! ### Section 5: Main Theorem -/

theorem main_theorem :
    ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      ∀ F G : MvPolynomial (Fin 2) (ZMod p), Irreducible F → Irreducible G →
      F.totalDegree = 2 → G.totalDegree ≤ 3 → ¬ Associated F G →
      ∀ B C : Finset (Fin 2 → ZMod p),
        (∀ x ∈ B, eval x F = 0) → (∀ x ∈ C, eval x G = 0) →
        B.card ≤ p + 1 ∧ ∃ T ⊆ C, C.card ≤ T.card + 6 ∧
          ∀ z ∈ T, 2 * B.card ≤ p + 5 + ((B ×ˢ B).filter fun t ↦
            t.1 ≠ t.2 ∧ Collinear (ZMod p) {t.1, t.2, z}).card := by
  intro p _ hp F G hirrF hirrG hdegF hdegG hneA B C hB hC
  obtain ⟨a, b, c, d, e, f, hF⟩ := quad_form hdegF.le
  refine ⟨conic_card_le hF hirrF hdegF hB, ?_⟩
  let T := C.filter fun z => eval z F ≠ 0
  refine ⟨T, Finset.filter_subset _ C, ?_, ?_⟩
  · have hsplit : (C.filter fun z => eval z F = 0).card + T.card = C.card :=
      Finset.card_filter_add_card_filter_not (s := C) _
    have hsub : (C.filter fun z => eval z F = 0) ⊆
        Finset.univ.filter fun z : Fin 2 → ZMod p => eval z F = 0 ∧ eval z G = 0 := by
      intro z hz
      have hzf := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzf.2, hC z hzf.1⟩
    have hbez := (Finset.card_le_card hsub).trans (bezout_le_six hF hirrF hirrG hdegF hdegG hneA)
    omega
  · intro z hz
    exact external_secant_bound hp hF hirrF hdegF hB (Finset.mem_filter.mp hz).2


end Green68H1Proof

theorem OMA.solution : OMA.R_Green68_green_68_R2_H3_R1_H1_R1.H1 :=
  Green68H1Proof.main_theorem
