import OMAReductions.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

-- Credit: @Pampasgras

/-! Reduction of the Cesaro-weighted von Mangoldt bound for the 3 non-principal
    Dirichlet characters modulo 5 at scale M >= 2^72.

    1. Unconditional conjugation symmetry reduces the 3 non-principal characters mod 5
       to just 2 explicit characters: the real quadratic character chi(2) = -1 and one
       quartic character chi(2) = I (since chi^{-1}(2) = I when chi(2) = -I, and
       ||psi_1(M, chi^{-1})|| = ||psi_1(M, chi)||).
    2. Starting from the Cesaro-Perron integral representation of psi_1(M, chi) / M on
       Re(s) = 1 (H1), Cauchy-Goursat on the closed rectangle [5/8, 1] x [-500000, 500000]
       inside the zero-free box (H2) shifts the finite segment [-500000, 500000] to
       Re(s) = 5/8, where ||M^(s-1)|| = M^(-3/8) <= 2^(-27).
    3. Combining M-independent bounds on the shifted box boundary (H3) and the vertical
       tails Re(s) = 1, |t| >= 500000 (H4) gives ||psi_1(M, chi)|| <= (1/20000) * M for
       all M >= 2^72. -/

namespace OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Complex MeasureTheory Set

private theorem mod5_char_cases (χ : DirichletCharacter ℂ 5) (hχ : χ ≠ 1) :
    χ (2 : ZMod 5) = -1 ∨ χ (2 : ZMod 5) = I ∨ χ (2 : ZMod 5) = -I := by
  have hpow4 : (χ (2 : ZMod 5)) ^ 4 = 1 := by
    rw [← map_pow]
    have h24 : (2 : ZMod 5) ^ 4 = 1 := by decide
    rw [h24, map_one]
  have hfac :
      (χ (2 : ZMod 5) - 1) * (χ (2 : ZMod 5) + 1) *
        (χ (2 : ZMod 5) - I) * (χ (2 : ZMod 5) + I) = 0 := by
    calc
      (χ (2 : ZMod 5) - 1) * (χ (2 : ZMod 5) + 1) *
          (χ (2 : ZMod 5) - I) * (χ (2 : ZMod 5) + I)
        = (χ (2 : ZMod 5)) ^ 4 - 1 - ((χ (2 : ZMod 5)) ^ 2 - 1) * (I ^ 2 + 1) := by ring
      _ = 0 := by rw [hpow4, I_sq]; ring
  have hne1 : χ (2 : ZMod 5) ≠ 1 := by
    intro h2
    apply hχ
    have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
    apply MulChar.ext
    intro u
    have h1u : (1 : DirichletCharacter ℂ 5) (u : ZMod 5) = 1 := MulChar.one_apply u.isUnit
    rw [h1u]
    have hu : (u : ZMod 5) = 1 ∨ (u : ZMod 5) = 2 ∨ (u : ZMod 5) = 3 ∨ (u : ZMod 5) = 4 := by
      have hne0 : (u : ZMod 5) ≠ 0 := u.ne_zero
      generalize (u : ZMod 5) = x at hne0 ⊢
      fin_cases x
      · exact absurd rfl hne0
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hu with h | h | h | h
    · rw [h, map_one]
    · rw [h, h2]
    · rw [h, show (3 : ZMod 5) = (2 : ZMod 5) ^ 3 by decide, map_pow, h2, one_pow]
    · rw [h, show (4 : ZMod 5) = (2 : ZMod 5) ^ 2 by decide, map_pow, h2, one_pow]
  rcases mul_eq_zero.mp hfac with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact absurd (sub_eq_zero.mp h1) hne1
      · exact Or.inl (eq_neg_of_add_eq_zero_left h2)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h4))

private theorem mod5_inv_apply (χ : DirichletCharacter ℂ 5) (a : ZMod 5) :
    χ⁻¹ a = starRingEnd ℂ (χ a) := by
  by_cases ha : a = 0
  · subst ha
    have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
    have h0 : ¬ IsUnit (0 : ZMod 5) := not_isUnit_zero
    rw [MulChar.map_nonunit _ h0, MulChar.map_nonunit _ h0, map_zero]
  · have ha4 : a ^ 4 = 1 := by
      fin_cases a
      · exact absurd rfl ha
      · decide
      · decide
      · decide
      · decide
    have hpow4 : (χ a) ^ 4 = 1 := by rw [← map_pow, ha4, map_one]
    have hnorm4 : ‖χ a‖ ^ 4 = 1 := by
      rw [← norm_pow, hpow4, norm_one]
    have hnorm1 : ‖χ a‖ = 1 := by
      have hnn : 0 ≤ ‖χ a‖ := norm_nonneg _
      have hsq : ‖χ a‖ ^ 2 = 1 := by nlinarith
      nlinarith
    have hnsq : Complex.normSq (χ a) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm1, one_pow]
    have hinv_eq : χ⁻¹ a = (χ a)⁻¹ := by
      rw [MulChar.inv_apply_eq_inv χ a, Ring.inverse_eq_inv']
    rw [hinv_eq, Complex.inv_def, hnsq]
    simp

private theorem norm_psi1_inv (χ : DirichletCharacter ℂ 5) (M : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 M,
      χ⁻¹ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / M) : ℝ) : ℂ)‖ =
    ‖∑ n ∈ Finset.Icc 1 M,
      χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / M) : ℝ) : ℂ)‖ := by
  have hsum :
      ∑ n ∈ Finset.Icc 1 M,
        χ⁻¹ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / M) : ℝ) : ℂ) =
      starRingEnd ℂ (∑ n ∈ Finset.Icc 1 M,
        χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / M) : ℝ) : ℂ)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, Complex.conj_ofReal, mod5_inv_apply]
  rw [hsum, Complex.norm_conj]

private noncomputable def perronIntegrand (χ : DirichletCharacter ℂ 5) (M : ℕ) (s : ℂ) : ℂ :=
  -(deriv χ.LFunction s / χ.LFunction s) * ((M : ℂ) ^ (s - 1) / (s * (s + 1)))

private theorem perronIntegrand_one_add_mul_I (χ : DirichletCharacter ℂ 5) (M : ℕ) (t : ℝ) :
    perronIntegrand χ M (1 + (t : ℂ) * I) =
      -(deriv χ.LFunction (1 + (t : ℂ) * I) / χ.LFunction (1 + (t : ℂ) * I)) *
        ((M : ℂ) ^ ((t : ℂ) * I) / ((1 + (t : ℂ) * I) * (2 + (t : ℂ) * I))) := by
  unfold perronIntegrand
  have h1 : (1 + (t : ℂ) * I) - 1 = (t : ℂ) * I := by ring
  have h2 : (1 + (t : ℂ) * I) + 1 = 2 + (t : ℂ) * I := by ring
  rw [h1, h2]

private theorem norm_perronIntegrand (χ : DirichletCharacter ℂ 5) {M : ℕ} (hM : 0 < M) (s : ℂ) :
    ‖perronIntegrand χ M s‖ =
      (M : ℝ) ^ (s.re - 1) *
        (‖deriv χ.LFunction s / χ.LFunction s‖ / ‖s * (s + 1)‖) := by
  unfold perronIntegrand
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hcpow : ‖(M : ℂ) ^ (s - 1)‖ = (M : ℝ) ^ (s.re - 1) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hMpos]
    simp
  rw [norm_mul, norm_neg, norm_div, norm_div, hcpow]
  ring

private theorem norm_M_rpow_neg_three_eighths {M : ℕ} (hM : 2 ^ 72 ≤ M) :
    (M : ℝ) ^ (-(3 : ℝ) / 8) ≤ 1 / (2 ^ 27 : ℝ) := by
  have h272_pos : (0 : ℝ) < (2 ^ 72 : ℝ) := by positivity
  have hM_ge : (2 ^ 72 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hstep : (M : ℝ) ^ (-(3 : ℝ) / 8) ≤ ((2 ^ 72 : ℝ)) ^ (-(3 : ℝ) / 8) :=
    Real.rpow_le_rpow_of_nonpos h272_pos hM_ge (by norm_num)
  have heq : ((2 ^ 72 : ℝ)) ^ (-(3 : ℝ) / 8) = 1 / (2 ^ 27 : ℝ) := by
    rw [show (2 ^ 72 : ℝ) = (2 : ℝ) ^ (72 : ℝ) by norm_cast]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (72 : ℝ) * (-(3 : ℝ) / 8) = -(27 : ℝ) by norm_num]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
    norm_cast
  linarith

private theorem differentiableOn_perronIntegrand
    {χ : DirichletCharacter ℂ 5} (hχ : χ ≠ 1) {M : ℕ} (hM : 0 < M)
    (hzero : ∀ s : ℂ, (5 / 8 : ℝ) ≤ s.re → s.re ≤ 1 → |s.im| ≤ 500000 → χ.LFunction s ≠ 0) :
    DifferentiableOn ℂ (perronIntegrand χ M)
      (uIcc (5 / 8 : ℝ) 1 ×ℂ uIcc (-500000 : ℝ) 500000) := by
  have hL_diff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  have hdL_diff : Differentiable ℂ (deriv χ.LFunction) := fun s =>
    (hL_diff.analyticAt s).deriv.differentiableAt
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  intro s hs
  have hre : s.re ∈ Icc (5 / 8 : ℝ) 1 := by
    simpa [Set.uIcc_of_le (by norm_num : (5 / 8 : ℝ) ≤ 1)] using hs.1
  have him : s.im ∈ Icc (-500000 : ℝ) 500000 := by
    simpa [Set.uIcc_of_le (by norm_num : (-500000 : ℝ) ≤ 500000)] using hs.2
  have hL_ne : χ.LFunction s ≠ 0 := hzero s hre.1 hre.2 (abs_le.mpr him)
  have hs_ne : s ≠ 0 := by
    intro h0
    have : s.re = 0 := by rw [h0]; simp
    linarith [hre.1]
  have hs1_ne : s + 1 ≠ 0 := by
    intro h0
    have : (s + 1).re = 0 := by rw [h0]; simp
    simp at this
    linarith [hre.1]
  have hdiff1 : DifferentiableAt ℂ (fun z => -(deriv χ.LFunction z / χ.LFunction z)) s :=
    ((hdL_diff s).div (hL_diff s) hL_ne).neg
  have hdiff2 : DifferentiableAt ℂ (fun z => (M : ℂ) ^ (z - 1)) s :=
    (differentiableAt_id.sub (differentiableAt_const 1)).const_cpow (Or.inl hM_ne)
  have hdiff3 : DifferentiableAt ℂ (fun z => z * (z + 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))
  exact (hdiff1.mul (hdiff2.div hdiff3 (mul_ne_zero hs_ne hs1_ne))).differentiableWithinAt

/-- Cesaro-Perron integral representation on Re(s) = 1 for the 2 representative
    non-principal Dirichlet characters mod 5 at scale M >= 2^72. -/
def H1 : Prop := ∀ χ : DirichletCharacter ℂ 5,
  (χ (2 : ZMod 5) = -1 ∨ χ (2 : ZMod 5) = I) →
  ∀ M : ℕ, 2 ^ 72 ≤ M →
    Integrable (fun t : ℝ =>
      -(deriv χ.LFunction (1 + (t : ℂ) * I) / χ.LFunction (1 + (t : ℂ) * I)) *
        ((M : ℂ) ^ ((t : ℂ) * I) / ((1 + (t : ℂ) * I) * (2 + (t : ℂ) * I)))) ∧
    (∑ n ∈ Finset.Icc 1 M,
      χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / M) : ℝ) : ℂ)) / (M : ℂ) =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
        ∫ t : ℝ, -(deriv χ.LFunction (1 + (t : ℂ) * I) / χ.LFunction (1 + (t : ℂ) * I)) *
          ((M : ℂ) ^ ((t : ℂ) * I) / ((1 + (t : ℂ) * I) * (2 + (t : ℂ) * I)))

/-- Finite zero-free box Re(s) in [5/8, 1], |Im(s)| <= 500000 for L(s, chi) mod 5. -/
def H2 : Prop := ∀ χ : DirichletCharacter ℂ 5,
  (χ (2 : ZMod 5) = -1 ∨ χ (2 : ZMod 5) = I) →
  ∀ s : ℂ, (5 / 8 : ℝ) ≤ s.re → s.re ≤ 1 → |s.im| ≤ 500000 → χ.LFunction s ≠ 0

/-- M-independent bounds on the shifted left vertical segment Re(s) = 5/8, |t| <= 500000
    and the horizontal segments Im(s) = +500000 and -500000, Re(s) in [5/8, 1]. -/
def H3 : Prop := ∀ χ : DirichletCharacter ℂ 5,
  (χ (2 : ZMod 5) = -1 ∨ χ (2 : ZMod 5) = I) →
    (∫ t : ℝ in (-500000 : ℝ)..(500000 : ℝ),
      ‖deriv χ.LFunction ((5 / 8 : ℂ) + (t : ℂ) * I) /
          χ.LFunction ((5 / 8 : ℂ) + (t : ℂ) * I)‖ /
        ‖((5 / 8 : ℂ) + (t : ℂ) * I) * ((13 / 8 : ℂ) + (t : ℂ) * I)‖ ≤ 1000) ∧
    (∀ σ ∈ Icc (5 / 8 : ℝ) 1,
      ‖deriv χ.LFunction ((σ : ℂ) + 500000 * I) /
          χ.LFunction ((σ : ℂ) + 500000 * I)‖ ≤ 10 ^ 5 ∧
      ‖deriv χ.LFunction ((σ : ℂ) - 500000 * I) /
          χ.LFunction ((σ : ℂ) - 500000 * I)‖ ≤ 10 ^ 5)

/-- M-independent vertical tail integral bound on Re(s) = 1, |t| >= 500000. -/
def H4 : Prop := ∀ χ : DirichletCharacter ℂ 5,
  (χ (2 : ZMod 5) = -1 ∨ χ (2 : ZMod 5) = I) →
    ∫ t : ℝ in {t : ℝ | (500000 : ℝ) ≤ |t|},
      ‖deriv χ.LFunction (1 + (t : ℂ) * I) / χ.LFunction (1 + (t : ℂ) * I)‖ /
        ‖(1 + (t : ℂ) * I) * (2 + (t : ℂ) * I)‖ ≤ 3 / 10000

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  have bound_for_rep :
      ∀ {χ : DirichletCharacter ℂ 5},
        (χ (2 : ZMod 5) = -1 ∨ χ (2 : ZMod 5) = I) →
      ∀ {M : ℕ}, 2 ^ 72 ≤ M →
        ‖∑ n ∈ Finset.Icc 1 M,
          χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / M) : ℝ) : ℂ)‖ ≤
          (1 / 20000 : ℝ) * M := by
    intro χ hχ_rep M hM
    have hχ_ne1 : χ ≠ 1 := by
      intro h
      subst h
      have hu : IsUnit (2 : ZMod 5) := (ZMod.isUnit_iff_coprime 2 5).mpr (by decide)
      have h1val : (1 : DirichletCharacter ℂ 5) (2 : ZMod 5) = 1 := MulChar.one_apply hu
      rcases hχ_rep with h | h
      · rw [h1val] at h
        have : (1 : ℝ) = -1 := by simpa using congrArg Complex.re h
        norm_num at this
      · rw [h1val] at h
        have : (1 : ℝ) = 0 := by simpa using congrArg Complex.re h
        norm_num at this
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    obtain ⟨hInt_raw, hPerron_raw⟩ := h1 χ hχ_rep M hM
    have hF_eq : (fun t : ℝ => perronIntegrand χ M (1 + (t : ℂ) * I)) =
        (fun t : ℝ =>
          -(deriv χ.LFunction (1 + (t : ℂ) * I) / χ.LFunction (1 + (t : ℂ) * I)) *
            ((M : ℂ) ^ ((t : ℂ) * I) / ((1 + (t : ℂ) * I) * (2 + (t : ℂ) * I)))) := by
      funext t
      exact perronIntegrand_one_add_mul_I χ M t
    have hInt : Integrable (fun t : ℝ => perronIntegrand χ M (1 + (t : ℂ) * I)) := by
      rwa [hF_eq]
    have hPerron :
        (∑ n ∈ Finset.Icc 1 M,
          χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / M) : ℝ) : ℂ)) / (M : ℂ) =
        (((2 * Real.pi : ℝ) : ℂ)⁻¹) * ∫ t : ℝ, perronIntegrand χ M (1 + (t : ℂ) * I) := by
      rw [hF_eq]
      exact hPerron_raw
    have hdiff : DifferentiableOn ℂ (perronIntegrand χ M)
        (uIcc (5 / 8 : ℝ) 1 ×ℂ uIcc (-500000 : ℝ) 500000) :=
      differentiableOn_perronIntegrand hχ_ne1 hM_pos (h2 χ hχ_rep)
    let z0 : ℂ := (5 / 8 : ℝ) + (-500000 : ℝ) * I
    let w0 : ℂ := (1 : ℝ) + (500000 : ℝ) * I
    have hz0_re : z0.re = 5 / 8 := by simp [z0]
    have hz0_im : z0.im = -500000 := by simp [z0]
    have hw0_re : w0.re = 1 := by simp [w0]
    have hw0_im : w0.im = 500000 := by simp [w0]
    have hcauchy :
        (∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M (x + (-500000 : ℝ) * I)) -
        (∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M (x + (500000 : ℝ) * I)) +
        I • (∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ), perronIntegrand χ M ((1 : ℝ) + y * I)) -
        I • (∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ), perronIntegrand χ M ((5 / 8 : ℝ) + y * I)) = 0 := by
      have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (perronIntegrand χ M) z0 w0 (by simpa [hz0_re, hz0_im, hw0_re, hw0_im] using hdiff)
      simpa [hz0_re, hz0_im, hw0_re, hw0_im] using hrect
    have hshift :
        (∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ), perronIntegrand χ M (1 + (y : ℂ) * I)) =
        (∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ), perronIntegrand χ M ((5 / 8 : ℂ) + (y : ℂ) * I)) +
        I * ((∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - 500000 * I)) -
             (∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + 500000 * I))) := by
      have hc2 :
          (∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - 500000 * I)) -
          (∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + 500000 * I)) +
          I * (∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ), perronIntegrand χ M (1 + (y : ℂ) * I)) -
          I * (∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ), perronIntegrand χ M ((5 / 8 : ℂ) + (y : ℂ) * I)) = 0 := by
        convert hcauchy using 1
        simp only [smul_eq_mul, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_ofNat,
          Complex.ofReal_div, neg_mul, sub_eq_add_neg]
      have hmulI :
          I * ((∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ), perronIntegrand χ M (1 + (y : ℂ) * I)) -
            (∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ), perronIntegrand χ M ((5 / 8 : ℂ) + (y : ℂ) * I)) -
            I * ((∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - 500000 * I)) -
                 (∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + 500000 * I)))) = 0 := by
        calc
          I * ((∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ), perronIntegrand χ M (1 + (y : ℂ) * I)) -
              (∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ), perronIntegrand χ M ((5 / 8 : ℂ) + (y : ℂ) * I)) -
              I * ((∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - 500000 * I)) -
                   (∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + 500000 * I))))
            = I * (∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ), perronIntegrand χ M (1 + (y : ℂ) * I)) -
              I * (∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ), perronIntegrand χ M ((5 / 8 : ℂ) + (y : ℂ) * I)) -
              I ^ 2 * ((∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - 500000 * I)) -
                       (∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + 500000 * I))) := by ring
          _ = (∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - 500000 * I)) -
              (∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + 500000 * I)) +
              I * (∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ), perronIntegrand χ M (1 + (y : ℂ) * I)) -
              I * (∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ), perronIntegrand χ M ((5 / 8 : ℂ) + (y : ℂ) * I)) := by
                rw [I_sq]; ring
          _ = 0 := hc2
      have hzero_sub := (mul_eq_zero.mp hmulI).resolve_left Complex.I_ne_zero
      linear_combination hzero_sub
    have hae_tail :
        ((Ioc (-500000 : ℝ) 500000)ᶜ : Set ℝ) =ᵐ[volume] {t : ℝ | (500000 : ℝ) ≤ |t|} := by
      rw [MeasureTheory.ae_eq_set]
      constructor
      · refine measure_mono_null (t := (∅ : Set ℝ)) ?_ measure_empty
        intro t ht
        simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_Ioc, Set.mem_ofPred_eq,
          not_and_or, not_lt, not_le, le_abs] at ht
        rcases ht.1 with hle | hgt
        · exact ht.2 (Or.inr (by linarith))
        · exact ht.2 (Or.inl (le_of_lt hgt))
      · refine measure_mono_null (t := ({500000} : Set ℝ)) ?_ (measure_singleton _)
        intro t ht
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Ioc,
          not_not, le_abs, Set.mem_singleton_iff] at ht ⊢
        rcases ht.1 with hge | hle <;> linarith [ht.2.1, ht.2.2]
    have hsplit_int :
        ∫ t : ℝ, perronIntegrand χ M (1 + (t : ℂ) * I) =
        (∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ), perronIntegrand χ M (1 + (y : ℂ) * I)) +
        ∫ t : ℝ in {t : ℝ | (500000 : ℝ) ≤ |t|}, perronIntegrand χ M (1 + (t : ℂ) * I) := by
      rw [← MeasureTheory.integral_add_compl measurableSet_Ioc hInt]
      rw [intervalIntegral.integral_of_le (by norm_num : (-500000 : ℝ) ≤ 500000)]
      rw [MeasureTheory.setIntegral_congr_set hae_tail]
    have hVleft_bound :
        ‖∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ),
          perronIntegrand χ M ((5 / 8 : ℂ) + (y : ℂ) * I)‖ ≤
        1000 / (2 ^ 27 : ℝ) := by
      have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
        (μ := volume)
        (f := fun y : ℝ => perronIntegrand χ M ((5 / 8 : ℂ) + (y : ℂ) * I))
        (by norm_num : (-500000 : ℝ) ≤ 500000)
      have hpt :
          (fun y : ℝ => ‖perronIntegrand χ M ((5 / 8 : ℂ) + (y : ℂ) * I)‖) =
          (fun y : ℝ => (M : ℝ) ^ (-(3 : ℝ) / 8) *
            (‖deriv χ.LFunction ((5 / 8 : ℂ) + (y : ℂ) * I) /
                χ.LFunction ((5 / 8 : ℂ) + (y : ℂ) * I)‖ /
              ‖((5 / 8 : ℂ) + (y : ℂ) * I) * ((13 / 8 : ℂ) + (y : ℂ) * I)‖)) := by
        funext y
        rw [norm_perronIntegrand χ hM_pos]
        have hre : ((5 / 8 : ℂ) + (y : ℂ) * I).re - 1 = -(3 : ℝ) / 8 := by
          simp; norm_num
        have hadd1 : ((5 / 8 : ℂ) + (y : ℂ) * I) + 1 = (13 / 8 : ℂ) + (y : ℂ) * I := by ring
        rw [hre, hadd1]
      rw [hpt, intervalIntegral.integral_const_mul] at hnorm_le
      have hint_nn :
          0 ≤ ∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ),
            ‖deriv χ.LFunction ((5 / 8 : ℂ) + (y : ℂ) * I) /
                χ.LFunction ((5 / 8 : ℂ) + (y : ℂ) * I)‖ /
              ‖((5 / 8 : ℂ) + (y : ℂ) * I) * ((13 / 8 : ℂ) + (y : ℂ) * I)‖ :=
        intervalIntegral.integral_nonneg (by norm_num) fun y _ => by positivity
      have h1 := mul_le_mul (norm_M_rpow_neg_three_eighths hM) (h3 χ hχ_rep).1 hint_nn (by positivity)
      linarith
    have hH_bound : ∀ sgn : ℝ, sgn = 500000 ∨ sgn = -500000 →
        ‖∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ),
          perronIntegrand χ M ((x : ℂ) + (sgn : ℂ) * I)‖ ≤
        (3 / 8 : ℝ) * (10 ^ 5 / (500000 * 500000 : ℝ)) := by
      intro sgn hsgn
      have hC := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x : ℝ => perronIntegrand χ M ((x : ℂ) + (sgn : ℂ) * I))
        (C := 10 ^ 5 / (500000 * 500000 : ℝ)) (a := (5 / 8 : ℝ)) (b := (1 : ℝ))
      have hpt : ∀ x ∈ uIoc (5 / 8 : ℝ) 1,
          ‖perronIntegrand χ M ((x : ℂ) + (sgn : ℂ) * I)‖ ≤
            10 ^ 5 / (500000 * 500000 : ℝ) := by
        intro x hx
        rw [Set.uIoc_of_le (by norm_num : (5 / 8 : ℝ) ≤ 1)] at hx
        have hx_icc : x ∈ Icc (5 / 8 : ℝ) 1 := ⟨le_of_lt hx.1, hx.2⟩
        rw [norm_perronIntegrand χ hM_pos]
        have hre : ((x : ℂ) + (sgn : ℂ) * I).re - 1 = x - 1 := by simp
        rw [hre]
        have hMrpow : (M : ℝ) ^ (x - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hM_ge1 (by linarith [hx.2])
        have hnum : ‖deriv χ.LFunction ((x : ℂ) + (sgn : ℂ) * I) /
            χ.LFunction ((x : ℂ) + (sgn : ℂ) * I)‖ ≤ 10 ^ 5 := by
          rcases hsgn with rfl | rfl
          · simpa using ((h3 χ hχ_rep).2 x hx_icc).1
          · simpa [sub_eq_add_neg] using ((h3 χ hχ_rep).2 x hx_icc).2
        have habs_sgn : |sgn| = 500000 := by rcases hsgn with rfl | rfl <;> norm_num
        have hden1 : (500000 : ℝ) ≤ ‖(x : ℂ) + (sgn : ℂ) * I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + (sgn : ℂ) * I)
          simpa [habs_sgn] using this
        have hden2 : (500000 : ℝ) ≤ ‖((x : ℂ) + (sgn : ℂ) * I) + 1‖ := by
          have := Complex.abs_im_le_norm (((x : ℂ) + (sgn : ℂ) * I) + 1)
          simpa [habs_sgn] using this
        have hden : (500000 * 500000 : ℝ) ≤
            ‖((x : ℂ) + (sgn : ℂ) * I) * (((x : ℂ) + (sgn : ℂ) * I) + 1)‖ := by
          rw [norm_mul]
          exact mul_le_mul hden1 hden2 (by norm_num) (norm_nonneg _)
        have hdiv :
            ‖deriv χ.LFunction ((x : ℂ) + (sgn : ℂ) * I) /
                χ.LFunction ((x : ℂ) + (sgn : ℂ) * I)‖ /
              ‖((x : ℂ) + (sgn : ℂ) * I) * (((x : ℂ) + (sgn : ℂ) * I) + 1)‖ ≤
            10 ^ 5 / (500000 * 500000 : ℝ) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
        calc
          (M : ℝ) ^ (x - 1) *
              (‖deriv χ.LFunction ((x : ℂ) + (sgn : ℂ) * I) /
                  χ.LFunction ((x : ℂ) + (sgn : ℂ) * I)‖ /
                ‖((x : ℂ) + (sgn : ℂ) * I) * (((x : ℂ) + (sgn : ℂ) * I) + 1)‖)
            ≤ 1 * (10 ^ 5 / (500000 * 500000 : ℝ)) :=
              mul_le_mul hMrpow hdiv (by positivity) (by positivity)
          _ = 10 ^ 5 / (500000 * 500000 : ℝ) := one_mul _
      have hres := hC hpt
      have habs : |(1 : ℝ) - 5 / 8| = 3 / 8 := by norm_num
      rw [habs] at hres
      linarith
    have hH_top :
        ‖∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + 500000 * I)‖ ≤
        (3 / 8 : ℝ) * (10 ^ 5 / (500000 * 500000 : ℝ)) := by
      simpa using hH_bound 500000 (Or.inl rfl)
    have hH_bot :
        ‖∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - 500000 * I)‖ ≤
        (3 / 8 : ℝ) * (10 ^ 5 / (500000 * 500000 : ℝ)) := by
      simpa [sub_eq_add_neg] using hH_bound (-500000) (Or.inr rfl)
    have hTail_bound :
        ‖∫ t : ℝ in {t : ℝ | (500000 : ℝ) ≤ |t|}, perronIntegrand χ M (1 + (t : ℂ) * I)‖ ≤
        3 / 10000 := by
      have hnorm_le := MeasureTheory.norm_integral_le_integral_norm
        (f := fun t : ℝ => perronIntegrand χ M (1 + (t : ℂ) * I))
        (μ := volume.restrict {t : ℝ | (500000 : ℝ) ≤ |t|})
      have hpt :
          (fun t : ℝ => ‖perronIntegrand χ M (1 + (t : ℂ) * I)‖) =
          (fun t : ℝ =>
            ‖deriv χ.LFunction (1 + (t : ℂ) * I) / χ.LFunction (1 + (t : ℂ) * I)‖ /
              ‖(1 + (t : ℂ) * I) * (2 + (t : ℂ) * I)‖) := by
        funext t
        rw [norm_perronIntegrand χ hM_pos]
        have hre : (1 + (t : ℂ) * I).re - 1 = 0 := by simp
        have hadd1 : (1 + (t : ℂ) * I) + 1 = 2 + (t : ℂ) * I := by ring
        rw [hre, Real.rpow_zero, one_mul, hadd1]
      rw [hpt] at hnorm_le
      exact le_trans hnorm_le (h4 χ hχ_rep)
    have hInt_norm :
        ‖∫ t : ℝ, perronIntegrand χ M (1 + (t : ℂ) * I)‖ ≤
        1000 / (2 ^ 27 : ℝ) + 2 * ((3 / 8 : ℝ) * (10 ^ 5 / (500000 * 500000 : ℝ))) + 3 / 10000 := by
      rw [hsplit_int, hshift]
      have h1 := norm_add_le
        ((∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ), perronIntegrand χ M ((5 / 8 : ℂ) + (y : ℂ) * I)) +
          I * ((∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - 500000 * I)) -
               (∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + 500000 * I))))
        (∫ t : ℝ in {t : ℝ | (500000 : ℝ) ≤ |t|}, perronIntegrand χ M (1 + (t : ℂ) * I))
      have h2 := norm_add_le
        (∫ y : ℝ in (-500000 : ℝ)..(500000 : ℝ), perronIntegrand χ M ((5 / 8 : ℂ) + (y : ℂ) * I))
        (I * ((∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - 500000 * I)) -
              (∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + 500000 * I))))
      have h3' :
          ‖I * ((∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - 500000 * I)) -
                (∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + 500000 * I)))‖ ≤
          ‖∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - 500000 * I)‖ +
          ‖∫ x : ℝ in (5 / 8 : ℝ)..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + 500000 * I)‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact norm_sub_le _ _
      linarith
    have hdiv_norm :
        ‖(∑ n ∈ Finset.Icc 1 M,
          χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / M) : ℝ) : ℂ)) / (M : ℂ)‖ ≤
        (1 / 20000 : ℝ) := by
      rw [hPerron, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by linarith
      have hinv_le : (2 * Real.pi)⁻¹ ≤ (2 * 3.1415 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith)
      have hnum_le :
          (2 * 3.1415 : ℝ)⁻¹ *
            (1000 / (2 ^ 27 : ℝ) + 2 * ((3 / 8 : ℝ) * (10 ^ 5 / (500000 * 500000 : ℝ))) + 3 / 10000) ≤
          (1 / 20000 : ℝ) := by norm_num
      have hmul := mul_le_mul hinv_le hInt_norm (norm_nonneg _) (by positivity)
      linarith
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hM_rpos] at hdiv_norm
    exact hdiv_norm
  intro χ hχ M hM
  rcases mod5_char_cases χ hχ with hneg1 | hI | hnegI
  · exact bound_for_rep (Or.inl hneg1) hM
  · exact bound_for_rep (Or.inr hI) hM
  · have hinvI : χ⁻¹ (2 : ZMod 5) = I := by
      rw [mod5_inv_apply χ 2, hnegI]
      simp
    rw [← norm_psi1_inv χ M]
    exact bound_for_rep (Or.inr hinvI) hM

end OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
