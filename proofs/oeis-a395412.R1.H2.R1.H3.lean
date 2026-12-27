import OMAReductions.R_oeis_a395412_R1_H2_R1
import Mathlib

-- Step oeis-a395412.R1.H2.R1.H3
-- Credit: @kumagi

/-!
# The normalization for the A395412 primorial model

For the (k+1)-st prime p and its primorial P, log P equals theta(p).
Euler's formula expresses phi(P)/P as the finite Mertens product at p.
Thus the model factor is exp(gamma) times the normalized Mertens
expression divided by theta(p)/p. The two limits are both one.

The two analytic inputs below are proved in this file using the cited
LTS Wiki sources. The final section identifies their cutoffs with the
ones in @Zihanbubu's reduction. The prime-counting error of that
reduction is a separate question.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/Erdos288.erdos_288.R3.H1.R1.H1.lean#L11-L1585 (via LTS Wiki)
-- Credit: @mjkang-estrella
-- The following analytic proof of the prime number theorem through the
-- theta asymptotic is adapted from @artnoage's solution of mo-334161.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/mo-334161.lean#L4-L1573 (via LTS Wiki)
section
open Filter Topology MeasureTheory Complex Set
open scoped Chebyshev ArithmeticFunction.vonMangoldt Nat.Prime

namespace OMA.P_mo_334161

private lemma hasDerivAt_arctan_div (a : ℝ) (ha : 0 < a) (y : ℝ) :
    HasDerivAt (fun t : ℝ => Real.arctan (t / a)) (a / (y ^ 2 + a ^ 2)) y := by
  have hpos : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
  have h1 := ((hasDerivAt_id y).div_const a).arctan
  refine h1.congr_deriv ?_
  simp only [id_eq]
  have e1 : 1 + (y / a) ^ 2 = (y ^ 2 + a ^ 2) / a ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 ha.ne'), add_mul, one_mul,
      div_mul_cancel₀ _ (pow_ne_zero 2 ha.ne')]
    ring
  rw [e1, one_div_div, div_mul_div_comm, mul_one,
    div_eq_div_iff (mul_ne_zero hpos.ne' ha.ne') hpos.ne']
  ring

private lemma inv_aux (A Y D : ℂ) (hD : D ≠ 0) (h : Y ^ 2 + A ^ 2 = D) :
    (A + Y * I) * (A / D + -Y / D * I) = 1 := by
  have e : (A + Y * I) * (A / D + -Y / D * I) = (Y ^ 2 + A ^ 2 - Y ^ 2 * (I ^ 2 + 1)) / D := by
    ring
  rw [e, Complex.I_sq, neg_add_cancel, mul_zero, sub_zero, h, div_self hD]

/-! ### Part 1: Rectangular Newman Tauberian Theorem -/

private lemma integral_inv_rect (δ R : ℝ) (hδ : 0 < δ) (hR : 0 < R) :
    (∫ x : ℝ in (-δ)..R, ((x : ℂ) - R * I)⁻¹) -
      (∫ x : ℝ in (-δ)..R, ((x : ℂ) + R * I)⁻¹) +
      I * (∫ y : ℝ in (-R)..R, ((R : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-R)..R, ((-δ : ℂ) + y * I)⁻¹) =
      2 * Real.pi * I := by
  have h_bot_top :
      (∫ x : ℝ in (-δ)..R, ((x : ℂ) - R * I)⁻¹) -
        (∫ x : ℝ in (-δ)..R, ((x : ℂ) + R * I)⁻¹) =
        ((2 * (Real.arctan 1 + Real.arctan (δ / R)) : ℝ) : ℂ) * I := by
    rw [← intervalIntegral.integral_sub]
    · have h_eq : ∀ x : ℝ, ((x : ℂ) - R * I)⁻¹ - ((x : ℂ) + R * I)⁻¹ =
          ((2 * R / (x ^ 2 + R ^ 2) : ℝ) : ℂ) * I := by
        intro x
        have h1 : (x : ℂ) - R * I ≠ 0 := by
          intro h
          have := congr_arg Complex.im h
          simp at this
          linarith
        have h2 : (x : ℂ) + R * I ≠ 0 := by
          intro h
          have := congr_arg Complex.im h
          simp at this
          linarith
        have h3 : (x : ℂ) ^ 2 + (R : ℂ) ^ 2 ≠ 0 := by
          have : ((x ^ 2 + R ^ 2 : ℝ) : ℂ) ≠ 0 := by
            exact_mod_cast (by positivity : (0 : ℝ) < x ^ 2 + R ^ 2).ne'
          simpa using this
        rw [inv_sub_inv h1 h2]
        push_cast
        rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero h1 h2) h3]
        linear_combination (2 * (R : ℂ) ^ 3 * I) * Complex.I_sq
      simp_rw [h_eq]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
      congr 1
      norm_cast
      have hderiv : ∀ x ∈ Set.uIcc (-δ) R,
          HasDerivAt (fun t : ℝ => 2 * Real.arctan (t / R)) (2 * R / (x ^ 2 + R ^ 2)) x := by
        intro x _
        have h2 := (hasDerivAt_arctan_div R hR x).const_mul 2
        refine h2.congr_deriv ?_
        ring
      have hint : IntervalIntegrable (fun x : ℝ => 2 * R / (x ^ 2 + R ^ 2)) volume (-δ) R := by
        refine ContinuousOn.intervalIntegrable ?_
        refine Continuous.continuousOn ?_
        exact continuous_const.div (by fun_prop) (fun x => by positivity)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      rw [div_self hR.ne', neg_div, Real.arctan_neg]
      ring
    · refine ContinuousOn.intervalIntegrable ?_
      refine Continuous.continuousOn ?_
      refine Continuous.inv₀ (by fun_prop) (fun x => ?_)
      intro h
      have := congr_arg Complex.im h
      simp at this
      linarith
    · refine ContinuousOn.intervalIntegrable ?_
      refine Continuous.continuousOn ?_
      refine Continuous.inv₀ (by fun_prop) (fun x => ?_)
      intro h
      have := congr_arg Complex.im h
      simp at this
      linarith
  have h_vert : ∀ a : ℝ, 0 < a →
      I * (∫ y : ℝ in (-R)..R, ((a : ℂ) + y * I)⁻¹) =
        ((2 * Real.arctan (R / a) : ℝ) : ℂ) * I := by
    intro a ha
    have h_eq : ∀ y : ℝ, ((a : ℂ) + y * I)⁻¹ =
        ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) + ((-y / (y ^ 2 + a ^ 2) : ℝ) : ℂ) * I := by
      intro y
      have h1 : (a : ℂ) + y * I ≠ 0 := by
        intro h
        have := congr_arg Complex.re h
        simp at this
        linarith
      have h2 : (y : ℂ) ^ 2 + (a : ℂ) ^ 2 ≠ 0 := by
        have : ((y ^ 2 + a ^ 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (by positivity : (0 : ℝ) < y ^ 2 + a ^ 2).ne'
        simpa using this
      apply inv_eq_of_mul_eq_one_right
      push_cast
      exact inv_aux _ _ _ h2 rfl
    simp_rw [h_eq]
    rw [intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal]
      have h_odd : ∫ y : ℝ in (-R)..R, (-y / (y ^ 2 + a ^ 2)) = 0 := by
        have hd : ∀ y ∈ Set.uIcc (-R) R,
            HasDerivAt (fun t : ℝ => -(1 / 2) * Real.log (t ^ 2 + a ^ 2))
              (-y / (y ^ 2 + a ^ 2)) y := by
          intro y _
          have hpos : y ^ 2 + a ^ 2 ≠ 0 := by positivity
          have h1 := ((hasDerivAt_pow 2 y).add_const (a ^ 2)).log hpos
          have h2 := h1.const_mul (-(1 / 2 : ℝ))
          refine h2.congr_deriv ?_
          have e : ((2 : ℕ) : ℝ) * y ^ (2 - 1) = 2 * y := by norm_num
          first | (rw [e]; ring) | (norm_num <;> ring)
        have hint : IntervalIntegrable (fun y : ℝ => -y / (y ^ 2 + a ^ 2)) volume (-R) R :=
          (Continuous.div (by fun_prop) (by fun_prop) (fun y => by positivity)).continuousOn.intervalIntegrable
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        simp
      rw [h_odd]
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      have h_even : ∫ y : ℝ in (-R)..R, (a / (y ^ 2 + a ^ 2)) = 2 * Real.arctan (R / a) := by
        have hd : ∀ y ∈ Set.uIcc (-R) R,
            HasDerivAt (fun t : ℝ => Real.arctan (t / a)) (a / (y ^ 2 + a ^ 2)) y := by
          intro y _
          exact hasDerivAt_arctan_div a ha y
        have hint : IntervalIntegrable (fun y : ℝ => a / (y ^ 2 + a ^ 2)) volume (-R) R :=
          (Continuous.div (by fun_prop) (by fun_prop) (fun y => by positivity)).continuousOn.intervalIntegrable
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        rw [neg_div, Real.arctan_neg]
        ring
      rw [h_even]
      ring
    · exact (Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) (fun y => by positivity))).continuousOn.intervalIntegrable
    · exact ((Complex.continuous_ofReal.comp
        ((by fun_prop : Continuous fun y : ℝ => -y).div (by fun_prop) (fun y => by positivity))).mul
        continuous_const).continuousOn.intervalIntegrable
  have h_right := h_vert R hR
  have h_left : - (I * (∫ y : ℝ in (-R)..R, ((-δ : ℂ) + y * I)⁻¹)) =
      ((2 * Real.arctan (R / δ) : ℝ) : ℂ) * I := by
    have h_neg : ∀ y : ℝ, ((-δ : ℂ) + y * I)⁻¹ = - (((δ : ℂ) + (-y : ℝ) * I)⁻¹) := by
      intro y
      have : (-δ : ℂ) + (y : ℂ) * I = - ((δ : ℂ) + ((-y : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [this, inv_neg]
    simp_rw [h_neg]
    rw [intervalIntegral.integral_neg, mul_neg, neg_neg]
    have h_sub := intervalIntegral.integral_comp_neg (f := fun y : ℝ => ((δ : ℂ) + y * I)⁻¹)
      (a := -R) (b := R)
    simp only [neg_neg] at h_sub
    rw [h_sub]
    exact h_vert δ hδ
  have h_sum :
      (∫ x : ℝ in (-δ)..R, ((x : ℂ) - R * I)⁻¹) -
        (∫ x : ℝ in (-δ)..R, ((x : ℂ) + R * I)⁻¹) +
        I * (∫ y : ℝ in (-R)..R, ((R : ℂ) + y * I)⁻¹) -
        I * (∫ y : ℝ in (-R)..R, ((-δ : ℂ) + y * I)⁻¹) =
      ((∫ x : ℝ in (-δ)..R, ((x : ℂ) - R * I)⁻¹) -
        (∫ x : ℝ in (-δ)..R, ((x : ℂ) + R * I)⁻¹)) +
        (I * (∫ y : ℝ in (-R)..R, ((R : ℂ) + y * I)⁻¹)) +
        (- (I * (∫ y : ℝ in (-R)..R, ((-δ : ℂ) + y * I)⁻¹))) := by ring
  rw [h_sum, h_bot_top, h_right, h_left, div_self hR.ne']
  have harctan : Real.arctan (δ / R) + Real.arctan (R / δ) = Real.pi / 2 := by
    have h1 : δ / R = (R / δ)⁻¹ := by field_simp [hδ.ne', hR.ne']
    rw [h1, Real.arctan_inv_of_pos (div_pos hR hδ)]
    ring
  have h1 : Real.arctan 1 = Real.pi / 4 := Real.arctan_one
  have hreal : (2 * (Real.arctan 1 + Real.arctan (δ / R)) +
      2 * Real.arctan 1 + 2 * Real.arctan (R / δ) : ℝ) = 2 * Real.pi := by
    linarith
  calc ((2 * (Real.arctan 1 + Real.arctan (δ / R)) : ℝ) : ℂ) * I +
        ((2 * Real.arctan 1 : ℝ) : ℂ) * I +
        ((2 * Real.arctan (R / δ) : ℝ) : ℂ) * I
      = (((2 * (Real.arctan 1 + Real.arctan (δ / R)) +
          2 * Real.arctan 1 + 2 * Real.arctan (R / δ) : ℝ) : ℂ)) * I := by
        push_cast; ring
    _ = ((2 * Real.pi : ℝ) : ℂ) * I := by rw [hreal]
    _ = 2 * Real.pi * I := by push_cast; ring

private lemma cauchy_rect_origin {F : ℂ → ℂ} {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    {U : Set ℂ} (hU : IsOpen U) (hrect : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ⊆ U)
    (hF : DifferentiableOn ℂ F U) :
    2 * Real.pi * I * F 0 =
      (∫ x : ℝ in (-δ)..R, F (x - R * I) / (x - R * I)) -
      (∫ x : ℝ in (-δ)..R, F (x + R * I) / (x + R * I)) +
      I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
      I * (∫ y : ℝ in (-R)..R, F (-δ + y * I) / (-δ + y * I)) := by
  have h0_mem : (0 : ℂ) ∈ U := hrect ⟨by simp; first | linarith | (constructor <;> linarith), by simp; first | linarith | (constructor <;> linarith)⟩
  have hdslope : DifferentiableOn ℂ (dslope F 0) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h0_mem)).mpr hF
  have hrect' : Set.uIcc (-δ) R ×ℂ Set.uIcc (-R) R ⊆ U := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact hrect
  have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope F 0)
    ((-δ : ℝ) + (-R : ℝ) * I) ((R : ℝ) + (R : ℝ) * I) (by
      simpa using hdslope.mono hrect')
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, smul_eq_mul] at hcg
  simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at hcg
  have h_on_nz : ∀ z : ℂ, z ≠ 0 → dslope F 0 z = F z / z - F 0 * z⁻¹ := by
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field, sub_zero, sub_div, div_eq_mul_inv (F 0)]
  have hcont_F : ContinuousOn F U := hF.continuousOn
  have h_bot : ∫ x : ℝ in (-δ)..R, dslope F 0 ((x : ℂ) - R * I) =
      (∫ x : ℝ in (-δ)..R, F (x - R * I) / (x - R * I)) -
        F 0 * (∫ x : ℝ in (-δ)..R, ((x : ℂ) - R * I)⁻¹) := by
    have heq : ∀ x : ℝ, dslope F 0 ((x : ℂ) - R * I) =
        F (x - R * I) / (x - R * I) - F 0 * ((x : ℂ) - R * I)⁻¹ := fun x =>
      h_on_nz _ (fun h => by have := congr_arg Complex.im h; simp at this; linarith)
    simp_rw [heq]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      have hmap : MapsTo (fun x : ℝ => (x : ℂ) - R * I) (Set.uIcc (-δ) R) U := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        exact hrect ⟨by simpa using hx, by simp; first | linarith | (constructor <;> linarith)⟩
      exact (hcont_F.comp (by fun_prop) hmap).div (by fun_prop)
        (fun x _ h => by have := congr_arg Complex.im h; simp at this; linarith)
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul ((Continuous.inv₀ (by fun_prop)
        (fun x h => by have := congr_arg Complex.im h; simp at this; linarith)).continuousOn)
  have h_top : ∫ x : ℝ in (-δ)..R, dslope F 0 ((x : ℂ) + R * I) =
      (∫ x : ℝ in (-δ)..R, F (x + R * I) / (x + R * I)) -
        F 0 * (∫ x : ℝ in (-δ)..R, ((x : ℂ) + R * I)⁻¹) := by
    have heq : ∀ x : ℝ, dslope F 0 ((x : ℂ) + R * I) =
        F (x + R * I) / (x + R * I) - F 0 * ((x : ℂ) + R * I)⁻¹ := fun x =>
      h_on_nz _ (fun h => by have := congr_arg Complex.im h; simp at this; linarith)
    simp_rw [heq]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      have hmap : MapsTo (fun x : ℝ => (x : ℂ) + R * I) (Set.uIcc (-δ) R) U := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        exact hrect ⟨by simpa using hx, by simp; first | linarith | (constructor <;> linarith)⟩
      exact (hcont_F.comp (by fun_prop) hmap).div (by fun_prop)
        (fun x _ h => by have := congr_arg Complex.im h; simp at this; linarith)
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul ((Continuous.inv₀ (by fun_prop)
        (fun x h => by have := congr_arg Complex.im h; simp at this; linarith)).continuousOn)
  have h_right : ∫ y : ℝ in (-R)..R, dslope F 0 ((R : ℂ) + y * I) =
      (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
        F 0 * (∫ y : ℝ in (-R)..R, ((R : ℂ) + y * I)⁻¹) := by
    have heq : ∀ y : ℝ, dslope F 0 ((R : ℂ) + y * I) =
        F (R + y * I) / (R + y * I) - F 0 * ((R : ℂ) + y * I)⁻¹ := fun y =>
      h_on_nz _ (fun h => by have := congr_arg Complex.re h; simp at this; linarith)
    simp_rw [heq]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      have hmap : MapsTo (fun y : ℝ => (R : ℂ) + y * I) (Set.uIcc (-R) R) U := by
        intro y hy
        rw [Set.uIcc_of_le (by linarith)] at hy
        exact hrect ⟨by simp; first | linarith | (constructor <;> linarith), by simpa using hy⟩
      exact (hcont_F.comp (by fun_prop) hmap).div (by fun_prop)
        (fun y _ h => by have := congr_arg Complex.re h; simp at this; linarith)
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul ((Continuous.inv₀ (by fun_prop)
        (fun y h => by have := congr_arg Complex.re h; simp at this; linarith)).continuousOn)
  have h_left : ∫ y : ℝ in (-R)..R, dslope F 0 ((-δ : ℂ) + y * I) =
      (∫ y : ℝ in (-R)..R, F (-δ + y * I) / (-δ + y * I)) -
        F 0 * (∫ y : ℝ in (-R)..R, ((-δ : ℂ) + y * I)⁻¹) := by
    have heq : ∀ y : ℝ, dslope F 0 ((-δ : ℂ) + y * I) =
        F (-δ + y * I) / (-δ + y * I) - F 0 * ((-δ : ℂ) + y * I)⁻¹ := fun y =>
      h_on_nz _ (fun h => by have := congr_arg Complex.re h; simp at this; linarith)
    simp_rw [heq]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      have hmap : MapsTo (fun y : ℝ => (-δ : ℂ) + y * I) (Set.uIcc (-R) R) U := by
        intro y hy
        rw [Set.uIcc_of_le (by linarith)] at hy
        exact hrect ⟨by simp; first | linarith | (constructor <;> linarith), by simpa using hy⟩
      exact (hcont_F.comp (by fun_prop) hmap).div (by fun_prop)
        (fun y _ h => by have := congr_arg Complex.re h; simp at this; linarith)
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul ((Continuous.inv₀ (by fun_prop)
        (fun y h => by have := congr_arg Complex.re h; simp at this; linarith)).continuousOn)
  have hcg' :
      (∫ x : ℝ in (-δ)..R, dslope F 0 ((x : ℂ) - R * I)) -
      (∫ x : ℝ in (-δ)..R, dslope F 0 ((x : ℂ) + R * I)) +
      I * (∫ y : ℝ in (-R)..R, dslope F 0 ((R : ℂ) + y * I)) -
      I * (∫ y : ℝ in (-R)..R, dslope F 0 ((-δ : ℂ) + y * I)) = 0 := by
    first
      | exact hcg
      | simpa [sub_eq_add_neg] using hcg
  rw [h_bot, h_top, h_right, h_left] at hcg'
  have hinv := integral_inv_rect δ R hδ hR
  linear_combination -hcg' - F 0 * hinv

private lemma differentiable_laplace_trunc {f : ℝ → ℝ} {B : ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_bound : ∀ t ≥ 0, |f t| ≤ B) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (fun z : ℂ => ∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * t)) := by
  intro z₀
  let s : Set ℂ := Metric.ball z₀ 1
  have hs : s ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ one_pos
  let F : ℂ → ℝ → ℂ := fun z t => (f t : ℂ) * Complex.exp (-z * t)
  let F' : ℂ → ℝ → ℂ := fun z t => -(t : ℂ) * (f t : ℂ) * Complex.exp (-z * t)
  let M : ℝ := (|B| + 1) * (T + 1) * Real.exp ((‖z₀‖ + 1) * T)
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Set.uIoc 0 T)) := by
    intro z
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas.restrict).mul
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (-z * t)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z₀) volume 0 T := by
    rw [intervalIntegrable_iff]
    refine Integrable.mono' (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)) (hF_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hT] at ht
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z₀ * (t : ℂ)).re ≤ ‖z₀‖ * T := by
      have h1 : (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp
      rw [h1]
      have h2 : -z₀.re ≤ ‖z₀‖ := le_trans (neg_le_abs _) (Complex.abs_re_le_norm z₀)
      calc -z₀.re * t ≤ ‖z₀‖ * t := mul_le_mul_of_nonneg_right h2 ht.1.le
        _ ≤ ‖z₀‖ * T := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hf_bound t ht.1.le)
    calc |f t| * Real.exp (-z₀ * (t : ℂ)).re
        ≤ B * Real.exp (‖z₀‖ * T) :=
          mul_le_mul (hf_bound t ht.1.le) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hB0
      _ ≤ (|B| + 1) * (T + 1) * Real.exp ((‖z₀‖ + 1) * T) := by
          have hB1 : B ≤ (|B| + 1) * (T + 1) := by
            nlinarith [mul_nonneg (abs_nonneg B) hT, le_abs_self B, abs_nonneg B]
          have hexp : Real.exp (‖z₀‖ * T) ≤ Real.exp ((‖z₀‖ + 1) * T) :=
            Real.exp_le_exp.mpr (by nlinarith [norm_nonneg z₀])
          exact mul_le_mul hB1 hexp (Real.exp_pos _).le (by positivity)
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.uIoc 0 T)) := by
    exact ((by fun_prop : Continuous fun t : ℝ => -(t : ℂ)).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas.restrict)).mul
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (-z₀ * t)).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → ∀ z ∈ s, ‖F' z t‖ ≤ M := by
    filter_upwards with t ht z hz
    rw [Set.uIoc_of_le hT] at ht
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := Metric.mem_ball.mp hz
      have htri := norm_sub_norm_le z z₀
      rw [dist_eq_norm] at this
      linarith
    simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
      have h1 : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [h1]
      have h2 : -z.re ≤ ‖z₀‖ + 1 :=
        le_trans (le_trans (neg_le_abs _) (Complex.abs_re_le_norm z)) hz_norm
      calc -z.re * t ≤ (‖z₀‖ + 1) * t := mul_le_mul_of_nonneg_right h2 ht.1.le
        _ ≤ (‖z₀‖ + 1) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have hft : |f t| ≤ |B| + 1 := le_trans (hf_bound t ht.1.le) (by linarith [le_abs_self B])
    have ht_abs : |t| ≤ T + 1 := by rw [abs_of_pos ht.1]; linarith [ht.2]
    calc |t| * |f t| * Real.exp (-z * (t : ℂ)).re
        ≤ (T + 1) * (|B| + 1) * Real.exp ((‖z₀‖ + 1) * T) := by
          gcongr
      _ = M := by ring
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → ∀ z ∈ s,
      HasDerivAt (fun w => F w t) (F' z t) z := by
    filter_upwards with t _ z _
    have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
      have h0 := (hasDerivAt_id z).neg.mul_const (t : ℂ)
      refine h0.congr_deriv ?_
      ring
    have h2 := (h1.cexp).const_mul (f t : ℂ)
    refine h2.congr_deriv ?_
    show _ = -(t : ℂ) * (f t : ℂ) * Complex.exp (-z * t)
    ring
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound intervalIntegrable_const h_diff
  exact hres.2.differentiableAt

private lemma norm_quad_factor_horiz {x R : ℝ} (hR : 0 < R) (hx : |x| ≤ R) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    ‖1 + ((x : ℂ) + (s * R : ℝ) * I) ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |x| / R := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have heq : 1 + ((x : ℂ) + (s * R : ℝ) * I) ^ 2 / (R : ℂ) ^ 2 =
      ((x : ℂ) / (R : ℂ) ^ 2) * ((x : ℂ) + 2 * (s * R : ℝ) * I) := by
    field_simp [hR_ne]
    push_cast
    have : ((s : ℂ) ^ 2) = 1 := by exact_mod_cast hs2
    ring_nf
    simp [Complex.I_sq, this]
  rw [heq, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR]
  have hnorm : ‖(x : ℂ) + 2 * (s * R : ℝ) * I‖ ≤ 3 * R := by
    calc ‖(x : ℂ) + 2 * (s * R : ℝ) * I‖
        ≤ ‖(x : ℂ)‖ + ‖2 * (s * R : ℝ) * I‖ := norm_add_le _ _
      _ = |x| + 2 * |s * R| := by
          simp [Complex.norm_real, Real.norm_eq_abs, norm_mul]
      _ = |x| + 2 * R := by
          rw [abs_mul, abs_of_pos hR]
          have : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
          rw [this, one_mul]
      _ ≤ R + 2 * R := by linarith
      _ = 3 * R := by ring
  calc |x| / R ^ 2 * ‖(x : ℂ) + 2 * (s * R : ℝ) * I‖
      ≤ |x| / R ^ 2 * (3 * R) := by gcongr
    _ = 3 * |x| / R := by field_simp [hR.ne']

private lemma norm_quad_factor_vert {y R : ℝ} (hR : 0 < R) (hy : |y| ≤ R) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    ‖1 + ((s * R : ℝ) + y * I) ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 := by
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hnorm_z : ‖((s * R : ℝ) : ℂ) + y * I‖ ≤ 2 * R := by
    calc ‖((s * R : ℝ) : ℂ) + y * I‖
        ≤ ‖((s * R : ℝ) : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ = |s * R| + |y| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ = R + |y| := by rw [abs_mul, hs_abs, one_mul, abs_of_pos hR]
      _ ≤ 2 * R := by linarith
  have hsq : ‖((s * R : ℝ) : ℂ) + y * I‖ ^ 2 ≤ 2 * R ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have h1 : (s * R) * (s * R) = R ^ 2 := by
      rcases hs with rfl | rfl <;> ring
    have h2 : y * y ≤ R ^ 2 := by nlinarith [abs_le.mp hy]
    linarith
  calc ‖1 + (((s * R : ℝ) : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2‖
      ≤ ‖(1 : ℂ)‖ + ‖(((s * R : ℝ) : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖((s * R : ℝ) : ℂ) + y * I‖ ^ 2 / R ^ 2 := by
        simp [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    _ ≤ 1 + (2 * R ^ 2) / R ^ 2 := by gcongr
    _ = 3 := by field_simp [hR.ne']; ring

set_option maxHeartbeats 4000000 in
private lemma newman_tauberian {f : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_bound : ∀ t ≥ 0, |f t| ≤ B)
    {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hU_half : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hg_diff : DifferentiableOn ℂ g U)
    (hg_eq : ∀ z : ℂ, 0 < z.re →
      g z = ∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * t)) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (f t : ℂ)) atTop (𝓝 (g 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := max 1 (24 * B / (Real.pi * ε))
  have hR_ge_one : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  -- Compact vertical segment {0} x [-R, R] lies in open U, so some [-δ, 0] x [-R, R] ⊆ U
  have hK_compact : IsCompact (Set.Icc (0 : ℝ) 0 ×ℂ Set.Icc (-R) R) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : Set.Icc (0 : ℝ) 0 ×ℂ Set.Icc (-R) R ⊆ U := by
    intro z hz
    exact hU_half (by simpa using hz.1.1)
  obtain ⟨r, hr_pos, hr_sub⟩ := hK_compact.exists_thickening_subset_open hU hK_sub
  let δ : ℝ := min (r / 2) R
  have hδ_pos : 0 < δ := lt_min (by positivity) hR_pos
  have hδ_le_R : δ ≤ R := min_le_right _ _
  have hrect_sub : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ⊆ U := by
    intro z hz
    by_cases hre : 0 ≤ z.re
    · exact hU_half hre
    · push Not at hre
      apply hr_sub
      rw [Metric.mem_thickening_iff]
      refine ⟨(0 : ℝ) + z.im * I, ⟨by simp, by simpa using hz.2⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub : z - ((0 : ℝ) + z.im * I) = (z.re : ℂ) := by
        apply Complex.ext <;> simp
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hre]
      have h1 : -δ ≤ z.re := hz.1.1
      have h2 : δ ≤ r / 2 := min_le_left _ _
      linarith
  -- Bound |g(z) * (1 + z^2 / R^2) / z| on the 3 left edges of [-δ, 0] x [-R, R]
  let Q : ℂ → ℂ := fun z => g z * (1 + z ^ 2 / (R : ℂ) ^ 2) / z
  have hQ_cont : ContinuousOn Q ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) := by
    refine ((hg_diff.continuousOn.mono (diff_subset.trans hrect_sub)).mul
      (by fun_prop : Continuous fun z : ℂ => 1 + z ^ 2 / (R : ℂ) ^ 2).continuousOn).div
      continuousOn_id (fun z hz => hz.2)
  have h_edge_bound : ∃ M : ℝ, 0 < M ∧
      (∀ y ∈ Set.Icc (-R) R, ‖Q ((-δ : ℂ) + y * I)‖ ≤ M) ∧
      (∀ x ∈ Set.Icc (-δ) 0, ‖Q ((x : ℂ) + R * I)‖ ≤ M) ∧
      (∀ x ∈ Set.Icc (-δ) 0, ‖Q ((x : ℂ) - R * I)‖ ≤ M) := by
    have h1 : IsCompact ((fun y : ℝ => ‖Q ((-δ : ℂ) + y * I)‖) '' Set.Icc (-R) R) := by
      refine isCompact_Icc.image_of_continuousOn ?_
      refine (hQ_cont.comp (by fun_prop) ?_).norm
      intro y hy
      refine ⟨⟨by simp; first | linarith | (constructor <;> linarith), by simpa using hy⟩, ?_⟩
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have h2 : IsCompact ((fun x : ℝ => ‖Q ((x : ℂ) + R * I)‖) '' Set.Icc (-δ) 0) := by
      refine isCompact_Icc.image_of_continuousOn ?_
      refine (hQ_cont.comp (by fun_prop) ?_).norm
      intro x hx
      refine ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]),
        by simp; first | linarith | (constructor <;> linarith)⟩, ?_⟩
      intro h; have := congr_arg Complex.im h; simp at this; linarith
    have h3 : IsCompact ((fun x : ℝ => ‖Q ((x : ℂ) - R * I)‖) '' Set.Icc (-δ) 0) := by
      refine isCompact_Icc.image_of_continuousOn ?_
      refine (hQ_cont.comp (by fun_prop) ?_).norm
      intro x hx
      refine ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]),
        by simp; first | linarith | (constructor <;> linarith)⟩, ?_⟩
      intro h; have := congr_arg Complex.im h; simp at this; linarith
    obtain ⟨M1, hM1⟩ := h1.isBounded.subset_closedBall 0
    obtain ⟨M2, hM2⟩ := h2.isBounded.subset_closedBall 0
    obtain ⟨M3, hM3⟩ := h3.isBounded.subset_closedBall 0
    refine ⟨max 1 (max M1 (max M2 M3)), by positivity, ?_, ?_, ?_⟩
    · intro y hy
      have := hM1 (mem_image_of_mem _ hy)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact le_trans this (le_trans (le_max_left _ _) (le_max_right _ _))
    · intro x hx
      have := hM2 (mem_image_of_mem _ hx)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact le_trans this (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    · intro x hx
      have := hM3 (mem_image_of_mem _ hx)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact le_trans this (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  obtain ⟨M, hM_pos, hM_left, hM_top, hM_bot⟩ := h_edge_bound
  -- Choose T₀ large enough so 2 R M exp(-T δ) + 2 M / T < π ε
  have h_small : ∀ᶠ T : ℝ in atTop, 2 * R * M * Real.exp (-T * δ) + 2 * M / T < Real.pi * ε := by
    have h1 : Tendsto (fun T : ℝ => 2 * R * M * Real.exp (-T * δ)) atTop (𝓝 0) := by
      have ht : Tendsto (fun T : ℝ => -T * δ) atTop atBot := by
        have h0 : Tendsto (fun T : ℝ => T * δ) atTop atTop :=
          tendsto_id.atTop_mul_const hδ_pos
        refine (tendsto_neg_atTop_atBot.comp h0).congr (fun T => ?_)
        simp
      simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (2 * R * M)
    have h2 : Tendsto (fun T : ℝ => 2 * M / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Tendsto (fun T : ℝ => 2 * R * M * Real.exp (-T * δ) + 2 * M / T) atTop (𝓝 0) := by
      simpa using h1.add h2
    exact h3.eventually (gt_mem_nhds (by positivity))
  rw [eventually_atTop] at h_small
  obtain ⟨T₀, hT₀⟩ := h_small
  refine ⟨max 1 T₀, fun T hT => ?_⟩
  have hT_pos : 0 < T := by linarith [le_max_left 1 T₀]
  have hT_ge : T₀ ≤ T := le_trans (le_max_right 1 T₀) hT
  have hT_small := hT₀ T hT_ge
  let gT : ℂ → ℂ := fun z => ∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * t)
  have hgT_diff : Differentiable ℂ gT := differentiable_laplace_trunc hf_meas hf_bound hT_pos.le
  let F : ℂ → ℂ := fun z => (g z - gT z) * Complex.exp (T * z) * (1 + z ^ 2 / (R : ℂ) ^ 2)
  have hF_diff : DifferentiableOn ℂ F U := by
    refine ((hg_diff.sub hgT_diff.differentiableOn).mul ?_).mul ?_
    · exact (Complex.differentiable_exp.comp (differentiable_id.const_mul (T : ℂ))).differentiableOn
    · exact (by fun_prop : Differentiable ℂ fun z : ℂ => 1 + z ^ 2 / (R : ℂ) ^ 2).differentiableOn
  have hF0 : F 0 = g 0 - ∫ t in (0 : ℝ)..T, (f t : ℂ) := by
    simp [F, gT]
  -- Bound on tail integral for Re(z) > 0
  have h_tail_bound : ∀ z : ℂ, 0 < z.re → ‖(g z - gT z) * Complex.exp (T * z)‖ ≤ B / z.re := by
    intro z hz
    have hint_Ioi : IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * t)) (Set.Ioi 0) volume := by
      have hexp_int : IntegrableOn (fun t : ℝ => B * Real.exp (-z.re * t)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul B
      refine hexp_int.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas.restrict).mul
        (by fun_prop : Continuous fun t : ℝ => Complex.exp (-z * t)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [hre]
      gcongr
      exact hf_bound t ht.le
    have hsplit : g z - gT z = ∫ t in Set.Ioi T, (f t : ℂ) * Complex.exp (-z * t) := by
      rw [hg_eq z hz]
      have h1 : gT z = ∫ t in Set.Ioc 0 T, (f t : ℂ) * Complex.exp (-z * t) :=
        intervalIntegral.integral_of_le hT_pos.le
      rw [h1]
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT_pos.le).symm
      rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_Ioi.mono_set (Set.Ioc_subset_Ioi_self))
        (hint_Ioi.mono_set (Set.Ioi_subset_Ioi hT_pos.le))]
      ring
    rw [hsplit, norm_mul, Complex.norm_exp]
    have hre_Tz : ((T : ℂ) * z).re = T * z.re := by simp
    rw [hre_Tz]
    have hint_norm : ‖∫ t in Set.Ioi T, (f t : ℂ) * Complex.exp (-z * t)‖ ≤
        ∫ t in Set.Ioi T, B * Real.exp (-z.re * t) := by
      calc ‖∫ t in Set.Ioi T, (f t : ℂ) * Complex.exp (-z * t)‖
          ≤ ∫ t in Set.Ioi T, ‖(f t : ℂ) * Complex.exp (-z * t)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioi T, B * Real.exp (-z.re * t) := by
            refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi ?_
            · exact (hint_Ioi.mono_set (Set.Ioi_subset_Ioi hT_pos.le)).norm
            · exact (integrableOn_exp_mul_Ioi (by linarith) T).const_mul B
            · intro t ht
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
              have : (-z * (t : ℂ)).re = -z.re * t := by simp
              rw [this]
              gcongr
              exact hf_bound t (le_trans hT_pos.le ht.le)
    have heval : ∫ t in Set.Ioi T, B * Real.exp (-z.re * t) = B * Real.exp (-z.re * T) / z.re := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) T]
      ring
    calc ‖∫ t in Set.Ioi T, (f t : ℂ) * Complex.exp (-z * t)‖ * Real.exp (T * z.re)
        ≤ (B * Real.exp (-z.re * T) / z.re) * Real.exp (T * z.re) := by
          gcongr
          rw [← heval]; exact hint_norm
      _ = B / z.re * (Real.exp (-z.re * T) * Real.exp (T * z.re)) := by ring
      _ = B / z.re := by
          rw [← Real.exp_add, show -z.re * T + T * z.re = 0 by ring, Real.exp_zero, mul_one]
  -- Bound on gT(z) * exp(T z) for Re(z) < 0
  have h_head_bound : ∀ z : ℂ, z.re < 0 → ‖gT z * Complex.exp (T * z)‖ ≤ B / (-z.re) := by
    intro z hz
    rw [norm_mul, Complex.norm_exp]
    have hre_Tz : ((T : ℂ) * z).re = T * z.re := by simp
    rw [hre_Tz]
    have h1 : ‖gT z‖ ≤ ∫ t in (0 : ℝ)..T, B * Real.exp (-z.re * t) := by
      have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hT_pos.le
        (f := fun t : ℝ => (f t : ℂ) * Complex.exp (-z * t))
      refine le_trans hle ?_
      refine intervalIntegral.integral_mono_on hT_pos.le ?_ ?_ ?_
      · exact (intervalIntegrable_iff.mpr (by
          rw [Set.uIoc_of_le hT_pos.le]
          refine (Integrable.norm ?_)
          refine Integrable.mono' (integrableOn_const (C := B * Real.exp (-z.re * T)) (hs := measure_Ioc_lt_top.ne))
            ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas.restrict).mul
              (by fun_prop : Continuous fun t : ℝ => Complex.exp (-z * t)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          have : (-z * (t : ℂ)).re = -z.re * t := by simp
          rw [this]
          calc |f t| * Real.exp (-z.re * t) ≤ B * Real.exp (-z.re * T) :=
                mul_le_mul (hf_bound t ht.1.le)
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith)))
                  (Real.exp_pos _).le hB.le))
      · exact (Continuous.const_mul (by fun_prop) B).continuousOn.intervalIntegrable
      · intro t ht
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have : (-z * (t : ℂ)).re = -z.re * t := by simp
        rw [this]
        gcongr
        exact hf_bound t ht.1
    have heval : ∫ t in (0 : ℝ)..T, B * Real.exp (-z.re * t) =
        B * (Real.exp (-z.re * T) - 1) / (-z.re) := by
      rw [intervalIntegral.integral_const_mul]
      have hd : ∀ t ∈ Set.uIcc 0 T,
          HasDerivAt (fun u : ℝ => Real.exp (-z.re * u) / (-z.re)) (Real.exp (-z.re * t)) t := by
        intro t _
        have hpos : -z.re ≠ 0 := by linarith
        have h0 := ((hasDerivAt_id t).const_mul (-z.re)).exp.div_const (-z.re)
        refine h0.congr_deriv ?_
        simp only [id_eq, mul_one]
        first | exact mul_div_cancel_right₀ _ hpos | field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by fun_prop : Continuous fun t : ℝ => Real.exp (-z.re * t)).continuousOn.intervalIntegrable]
      simp [sub_div, mul_div_assoc]
    have hpos : 0 < -z.re := by linarith
    calc ‖gT z‖ * Real.exp (T * z.re)
        ≤ (B * (Real.exp (-z.re * T) - 1) / (-z.re)) * Real.exp (T * z.re) := by
          gcongr
          rw [← heval]; exact h1
      _ ≤ (B * Real.exp (-z.re * T) / (-z.re)) * Real.exp (T * z.re) := by
          gcongr
          linarith
      _ = B / (-z.re) * (Real.exp (-z.re * T) * Real.exp (T * z.re)) := by ring
      _ = B / (-z.re) := by
          rw [← Real.exp_add, show -z.re * T + T * z.re = 0 by ring, Real.exp_zero, mul_one]
  -- Apply Cauchy rectangle formula at 0 on [-δ, R] x [-R, R]
  have hcauchy := cauchy_rect_origin hδ_pos hR_pos hU hrect_sub hF_diff
  -- Also apply Cauchy-Goursat to HT(z) = gT(z) * exp(T z) * (1 + z^2 / R^2) / z on [-R, -δ] x [-R, R]
  let HT : ℂ → ℂ := fun z => gT z * Complex.exp (T * z) * (1 + z ^ 2 / (R : ℂ) ^ 2) / z
  have hHT_diff : DifferentiableOn ℂ HT (Set.uIcc (-R) (-δ) ×ℂ Set.uIcc (-R) R) := by
    refine (((hgT_diff.differentiableOn.mul
      (Complex.differentiable_exp.comp (differentiable_id.const_mul (T : ℂ))).differentiableOn).mul
      (by fun_prop : Differentiable ℂ fun z : ℂ => 1 + z ^ 2 / (R : ℂ) ^ 2).differentiableOn).div
      differentiableOn_id ?_)
    intro z hz h0
    rw [h0] at hz
    have hre : (0 : ℝ) ∈ Set.uIcc (-R) (-δ) := hz.1
    rw [Set.uIcc_of_le (by linarith)] at hre
    linarith [hre.2]
  have hHT_rect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn HT
    ((-R : ℝ) + (-R : ℝ) * I) ((-δ : ℝ) + (R : ℝ) * I) (by simpa using hHT_diff)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, smul_eq_mul] at hHT_rect
  simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at hHT_rect
  have hHT_rect' :
      (∫ x : ℝ in (-R)..(-δ), HT ((x : ℂ) - R * I)) -
      (∫ x : ℝ in (-R)..(-δ), HT ((x : ℂ) + R * I)) +
      I * (∫ y : ℝ in (-R)..R, HT ((-δ : ℂ) + y * I)) -
      I * (∫ y : ℝ in (-R)..R, HT ((-R : ℂ) + y * I)) = 0 := by
    first
      | exact hHT_rect
      | simpa [sub_eq_add_neg] using hHT_rect
  -- Split integrals along [-δ, R] into [-δ, 0] and [0, R], and split F/z = Q*exp(Tz) - HT on left
  have hF_split : ∀ z : ℂ, F z / z = Q z * Complex.exp (T * z) - HT z := by
    intro z; simp only [F, Q, HT]; ring
  have h_cont_Fdiv : ContinuousOn (fun z : ℂ => F z / z) ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) :=
    (hF_diff.continuousOn.mono (diff_subset.trans hrect_sub)).div continuousOn_id (fun z hz => hz.2)
  have h_cont_HT : ContinuousOn HT ({0}ᶜ) := by
    refine (((hgT_diff.continuous.continuousOn.mul
      (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (by fun_prop : Continuous fun z : ℂ => 1 + z ^ 2 / (R : ℂ) ^ 2).continuousOn).div
      continuousOn_id (fun z hz => hz))
  have h_bot_split :
      ∫ x : ℝ in (-δ)..R, F (x - R * I) / (x - R * I) =
      (∫ x : ℝ in (-δ)..0, Q (x - R * I) * Complex.exp (T * (x - R * I))) -
      (∫ x : ℝ in (-δ)..0, HT (x - R * I)) +
      (∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)]
    · congr 1
      simp_rw [hF_split]
      rw [intervalIntegral.integral_sub]
      · refine ContinuousOn.intervalIntegrable ?_
        refine (hQ_cont.comp (by fun_prop) ?_).mul (by fun_prop)
        intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
        exact ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), by simp; first | linarith | (constructor <;> linarith)⟩,
          fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
      · refine ContinuousOn.intervalIntegrable ?_
        exact h_cont_HT.comp (by fun_prop) (fun x _ h => by
          have := congr_arg Complex.im h; simp at this; linarith)
    · refine ContinuousOn.intervalIntegrable ?_
      refine h_cont_Fdiv.comp (by fun_prop) ?_
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      exact ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), by simp; first | linarith | (constructor <;> linarith)⟩,
        fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
    · refine ContinuousOn.intervalIntegrable ?_
      refine h_cont_Fdiv.comp (by fun_prop) ?_
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      exact ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), by simp; first | linarith | (constructor <;> linarith)⟩,
        fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
  have h_top_split :
      ∫ x : ℝ in (-δ)..R, F (x + R * I) / (x + R * I) =
      (∫ x : ℝ in (-δ)..0, Q (x + R * I) * Complex.exp (T * (x + R * I))) -
      (∫ x : ℝ in (-δ)..0, HT (x + R * I)) +
      (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)]
    · congr 1
      simp_rw [hF_split]
      rw [intervalIntegral.integral_sub]
      · refine ContinuousOn.intervalIntegrable ?_
        refine (hQ_cont.comp (by fun_prop) ?_).mul (by fun_prop)
        intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
        exact ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), by simp; first | linarith | (constructor <;> linarith)⟩,
          fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
      · refine ContinuousOn.intervalIntegrable ?_
        exact h_cont_HT.comp (by fun_prop) (fun x _ h => by
          have := congr_arg Complex.im h; simp at this; linarith)
    · refine ContinuousOn.intervalIntegrable ?_
      refine h_cont_Fdiv.comp (by fun_prop) ?_
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      exact ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), by simp; first | linarith | (constructor <;> linarith)⟩,
        fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
    · refine ContinuousOn.intervalIntegrable ?_
      refine h_cont_Fdiv.comp (by fun_prop) ?_
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      exact ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), by simp; first | linarith | (constructor <;> linarith)⟩,
        fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
  have h_left_split :
      ∫ y : ℝ in (-R)..R, F (-δ + y * I) / (-δ + y * I) =
      (∫ y : ℝ in (-R)..R, Q (-δ + y * I) * Complex.exp (T * (-δ + y * I))) -
      (∫ y : ℝ in (-R)..R, HT (-δ + y * I)) := by
    simp_rw [hF_split]
    rw [intervalIntegral.integral_sub]
    · refine ContinuousOn.intervalIntegrable ?_
      refine (hQ_cont.comp (by fun_prop) ?_).mul (by fun_prop)
      intro y hy; rw [Set.uIcc_of_le (by linarith)] at hy
      exact ⟨⟨by simp; first | linarith | (constructor <;> linarith), by simpa using hy⟩,
        fun h => by have := congr_arg Complex.re h; simp at this; linarith⟩
    · refine ContinuousOn.intervalIntegrable ?_
      exact h_cont_HT.comp (by fun_prop) (fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith)
  -- Combine [-R, -δ] and [-δ, 0] for HT
  have hHT_bot_merge :
      (∫ x : ℝ in (-R)..(-δ), HT (x - R * I)) + (∫ x : ℝ in (-δ)..0, HT (x - R * I)) =
      ∫ x : ℝ in (-R)..0, HT (x - R * I) :=
    intervalIntegral.integral_add_adjacent_intervals
      (h_cont_HT.comp (by fun_prop) (fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith)).intervalIntegrable
      (h_cont_HT.comp (by fun_prop) (fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith)).intervalIntegrable
  have hHT_top_merge :
      (∫ x : ℝ in (-R)..(-δ), HT (x + R * I)) + (∫ x : ℝ in (-δ)..0, HT (x + R * I)) =
      ∫ x : ℝ in (-R)..0, HT (x + R * I) :=
    intervalIntegral.integral_add_adjacent_intervals
      (h_cont_HT.comp (by fun_prop) (fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith)).intervalIntegrable
      (h_cont_HT.comp (by fun_prop) (fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith)).intervalIntegrable
  -- Assemble the identity for 2 * pi * I * F 0
  have h_id : 2 * Real.pi * I * F 0 =
      (∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
      (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
      I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
      (∫ x : ℝ in (-R)..0, HT (x - R * I)) +
      (∫ x : ℝ in (-R)..0, HT (x + R * I)) +
      I * (∫ y : ℝ in (-R)..R, HT (-R + y * I)) +
      (∫ x : ℝ in (-δ)..0, Q (x - R * I) * Complex.exp (T * (x - R * I))) -
      (∫ x : ℝ in (-δ)..0, Q (x + R * I) * Complex.exp (T * (x + R * I))) -
      I * (∫ y : ℝ in (-R)..R, Q (-δ + y * I) * Complex.exp (T * (-δ + y * I))) := by
    rw [h_bot_split, h_top_split, h_left_split] at hcauchy
    linear_combination hcauchy + hHT_rect' - hHT_bot_merge + hHT_top_merge
  -- Now bound each of the 9 terms!
  -- 1 & 2: F on [0, R] ± iR: each ≤ 3 B / R
  have h_F_horiz : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ‖∫ x : ℝ in (0 : ℝ)..R, F (x + (s * R : ℝ) * I) / (x + (s * R : ℝ) * I)‖ ≤ 3 * B / R := by
    intro s hs
    have hnorm : ∀ x ∈ Set.Ioc (0 : ℝ) R,
        ‖F (x + (s * R : ℝ) * I) / (x + (s * R : ℝ) * I)‖ ≤ 3 * B / R ^ 2 := by
      intro x hx
      have hz_re : ((x : ℂ) + (s * R : ℝ) * I).re = x := by simp
      have hz_norm : R ≤ ‖(x : ℂ) + (s * R : ℝ) * I‖ := by
        have him : |((x : ℂ) + (s * R : ℝ) * I).im| = R := by
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          rw [abs_mul, abs_of_pos hR_pos]
          rcases hs with rfl | rfl <;> simp
        linarith [Complex.abs_im_le_norm ((x : ℂ) + (s * R : ℝ) * I)]
      simp only [F, norm_div, norm_mul]
      have h1 := h_tail_bound ((x : ℂ) + (s * R : ℝ) * I) (by rw [hz_re]; exact hx.1)
      rw [hz_re] at h1
      have h2 := norm_quad_factor_horiz hR_pos (by rw [abs_of_pos hx.1]; exact hx.2) s hs
      rw [abs_of_pos hx.1] at h2
      calc ‖g ((x : ℂ) + (s * R : ℝ) * I) - gT ((x : ℂ) + (s * R : ℝ) * I)‖ *
            ‖Complex.exp (T * ((x : ℂ) + (s * R : ℝ) * I))‖ *
            ‖1 + ((x : ℂ) + (s * R : ℝ) * I) ^ 2 / (R : ℂ) ^ 2‖ /
            ‖(x : ℂ) + (s * R : ℝ) * I‖
          ≤ (B / x) * (3 * x / R) / R := by
            rw [norm_mul] at h1
            gcongr
            all_goals first
              | exact div_nonneg hB.le hx.1.le
              | exact mul_nonneg (div_nonneg hB.le hx.1.le)
                  (div_nonneg (mul_nonneg (by norm_num) hx.1.le) hR_pos.le)
        _ = 3 * B / R ^ 2 := by field_simp [hx.1.ne', hR_pos.ne']
    calc ‖∫ x : ℝ in (0 : ℝ)..R, F (x + (s * R : ℝ) * I) / (x + (s * R : ℝ) * I)‖
        ≤ (3 * B / R ^ 2) * |R - 0| := intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => by
          rw [Set.uIoc_of_le hR_pos.le] at hx; exact hnorm x hx)
      _ = 3 * B / R := by rw [sub_zero, abs_of_pos hR_pos]; field_simp [hR_pos.ne']
  -- 3: F on R + iy: ≤ 6 B / R
  have h_F_right : ‖I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I))‖ ≤ 6 * B / R := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hnorm : ∀ y ∈ Set.Ioc (-R) R, ‖F (R + y * I) / (R + y * I)‖ ≤ 3 * B / R ^ 2 := by
      intro y hy
      have hz_re : ((R : ℂ) + y * I).re = R := by simp
      have hz_norm : R ≤ ‖(R : ℂ) + y * I‖ := by
        have := Complex.abs_re_le_norm ((R : ℂ) + y * I)
        rw [hz_re, abs_of_pos hR_pos] at this; exact this
      simp only [F, norm_div, norm_mul]
      have h1 := h_tail_bound ((R : ℂ) + y * I) (by rw [hz_re]; exact hR_pos)
      rw [hz_re, norm_mul] at h1
      have h2 := norm_quad_factor_vert hR_pos (abs_le.mpr ⟨hy.1.le, hy.2⟩) 1 (Or.inl rfl)
      simp only [one_mul] at h2
      calc ‖g ((R : ℂ) + y * I) - gT ((R : ℂ) + y * I)‖ *
            ‖Complex.exp (T * ((R : ℂ) + y * I))‖ *
            ‖1 + ((R : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2‖ / ‖(R : ℂ) + y * I‖
          ≤ (B / R) * 3 / R := by gcongr
        _ = 3 * B / R ^ 2 := by ring
    calc ‖∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)‖
        ≤ (3 * B / R ^ 2) * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => by
          rw [Set.uIoc_of_le (by linarith)] at hy; exact hnorm y hy)
      _ = 6 * B / R := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity)]
          field_simp [hR_pos.ne']; ring
  -- 4 & 5: HT on [-R, 0] ± iR: each ≤ 3 B / R
  have h_HT_horiz : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ‖∫ x : ℝ in (-R)..0, HT (x + (s * R : ℝ) * I)‖ ≤ 3 * B / R := by
    intro s hs
    have h_ae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (-R) 0 →
        ‖HT (x + (s * R : ℝ) * I)‖ ≤ 3 * B / R ^ 2 := by
      have hne : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hne] with x hx0 hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hx_neg : x < 0 := lt_of_le_of_ne hx.2 hx0
      have hz_re : ((x : ℂ) + (s * R : ℝ) * I).re = x := by simp
      have hz_norm : R ≤ ‖(x : ℂ) + (s * R : ℝ) * I‖ := by
        have him : |((x : ℂ) + (s * R : ℝ) * I).im| = R := by
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          rw [abs_mul, abs_of_pos hR_pos]
          rcases hs with rfl | rfl <;> simp
        linarith [Complex.abs_im_le_norm ((x : ℂ) + (s * R : ℝ) * I)]
      simp only [HT, norm_div, norm_mul]
      have h1 := h_head_bound ((x : ℂ) + (s * R : ℝ) * I) (by rw [hz_re]; exact hx_neg)
      rw [hz_re, norm_mul] at h1
      have h2 := norm_quad_factor_horiz hR_pos (abs_le.mpr ⟨hx.1.le, by linarith⟩) s hs
      rw [abs_of_neg hx_neg] at h2
      calc ‖gT ((x : ℂ) + (s * R : ℝ) * I)‖ *
            ‖Complex.exp (T * ((x : ℂ) + (s * R : ℝ) * I))‖ *
            ‖1 + ((x : ℂ) + (s * R : ℝ) * I) ^ 2 / (R : ℂ) ^ 2‖ /
            ‖(x : ℂ) + (s * R : ℝ) * I‖
          ≤ (B / (-x)) * (3 * (-x) / R) / R := by
            gcongr
            all_goals first
              | exact div_nonneg hB.le (neg_nonneg.mpr hx_neg.le)
              | exact mul_nonneg (div_nonneg hB.le (neg_nonneg.mpr hx_neg.le))
                  (div_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr hx_neg.le)) hR_pos.le)
        _ = 3 * B / R ^ 2 := by field_simp [(neg_pos.mpr hx_neg).ne', hR_pos.ne']
    calc ‖∫ x : ℝ in (-R)..0, HT (x + (s * R : ℝ) * I)‖
        ≤ (3 * B / R ^ 2) * |0 - (-R)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const_ae h_ae
      _ = 3 * B / R := by rw [sub_neg_eq_add, zero_add, abs_of_pos hR_pos]; field_simp [hR_pos.ne']
  -- 6: HT on -R + iy: ≤ 6 B / R
  have h_HT_left : ‖I * (∫ y : ℝ in (-R)..R, HT (-R + y * I))‖ ≤ 6 * B / R := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hnorm : ∀ y ∈ Set.Ioc (-R) R, ‖HT (-R + y * I)‖ ≤ 3 * B / R ^ 2 := by
      intro y hy
      have hz_re : ((-R : ℂ) + y * I).re = -R := by simp
      have hz_norm : R ≤ ‖(-R : ℂ) + y * I‖ := by
        have := Complex.abs_re_le_norm ((-R : ℂ) + y * I)
        rw [hz_re, abs_neg, abs_of_pos hR_pos] at this; exact this
      simp only [HT, norm_div, norm_mul]
      have h1 := h_head_bound ((-R : ℂ) + y * I) (by rw [hz_re]; linarith)
      rw [hz_re, neg_neg, norm_mul] at h1
      have h2 := norm_quad_factor_vert hR_pos (abs_le.mpr ⟨hy.1.le, hy.2⟩) (-1) (Or.inr rfl)
      simp only [neg_one_mul, Complex.ofReal_neg] at h2
      calc ‖gT ((-R : ℂ) + y * I)‖ *
            ‖Complex.exp (T * ((-R : ℂ) + y * I))‖ *
            ‖1 + ((-R : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2‖ / ‖(-R : ℂ) + y * I‖
          ≤ (B / R) * 3 / R := by gcongr
        _ = 3 * B / R ^ 2 := by ring
    calc ‖∫ y : ℝ in (-R)..R, HT (-R + y * I)‖
        ≤ (3 * B / R ^ 2) * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => by
          rw [Set.uIoc_of_le (by linarith)] at hy; exact hnorm y hy)
      _ = 6 * B / R := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity)]
          field_simp [hR_pos.ne']; ring
  -- 7 & 8: Q * exp(Tz) on [-δ, 0] ± iR: each ≤ M / T
  have h_Q_horiz : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ‖∫ x : ℝ in (-δ)..0, Q (x + (s * R : ℝ) * I) * Complex.exp (T * (x + (s * R : ℝ) * I))‖ ≤
        M / T := by
    intro s hs
    have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := -δ) (b := 0) (by linarith)
      (f := fun x : ℝ => Q (x + (s * R : ℝ) * I) * Complex.exp (T * (x + (s * R : ℝ) * I)))
    have hint1 : IntervalIntegrable (fun x : ℝ =>
        ‖Q (x + (s * R : ℝ) * I) * Complex.exp (T * (x + (s * R : ℝ) * I))‖) volume (-δ) 0 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ((hQ_cont.comp (by fun_prop) ?_).mul (by fun_prop)).norm
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      refine ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), ?_⟩, ?_⟩
      · rcases hs with rfl | rfl <;> simp <;> first | linarith | (constructor <;> linarith)
      · intro h; have := congr_arg Complex.im h
        rcases hs with rfl | rfl <;> simp at this <;> linarith
    have hint2 : IntervalIntegrable (fun x : ℝ => M * Real.exp (T * x)) volume (-δ) 0 :=
      (Continuous.const_mul (by fun_prop) M).continuousOn.intervalIntegrable
    have hmono : ∫ x : ℝ in (-δ)..0,
        ‖Q (x + (s * R : ℝ) * I) * Complex.exp (T * (x + (s * R : ℝ) * I))‖ ≤
        ∫ x : ℝ in (-δ)..0, M * Real.exp (T * x) := by
      refine intervalIntegral.integral_mono_on (by linarith) hint1 hint2 ?_
      intro x hx
      rw [norm_mul, Complex.norm_exp]
      have hre : ((T : ℂ) * ((x : ℂ) + (s * R : ℝ) * I)).re = T * x := by simp
      rw [hre]
      gcongr
      rcases hs with rfl | rfl
      · simpa using hM_top x hx
      · have : (x : ℂ) + ((-1 * R : ℝ) : ℂ) * I = (x : ℂ) - R * I := by push_cast; ring
        rw [this]; exact hM_bot x hx
    have heval : ∫ x : ℝ in (-δ)..0, M * Real.exp (T * x) = M * (1 - Real.exp (T * (-δ))) / T := by
      rw [intervalIntegral.integral_const_mul]
      have hd : ∀ x ∈ Set.uIcc (-δ) 0,
          HasDerivAt (fun u : ℝ => Real.exp (T * u) / T) (Real.exp (T * x)) x := by
        intro x _
        have h0 := ((hasDerivAt_id x).const_mul T).exp.div_const T
        refine h0.congr_deriv ?_
        simp only [id_eq, mul_one]
        first | exact mul_div_cancel_right₀ _ hT_pos.ne' | field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by fun_prop : Continuous fun x : ℝ => Real.exp (T * x)).continuousOn.intervalIntegrable]
      simp [sub_div, mul_div_assoc]
    calc ‖∫ x : ℝ in (-δ)..0, Q (x + (s * R : ℝ) * I) * Complex.exp (T * (x + (s * R : ℝ) * I))‖
        ≤ M * (1 - Real.exp (T * (-δ))) / T := by rw [← heval]; exact le_trans hle hmono
      _ ≤ M / T := by
          have : 0 < Real.exp (T * (-δ)) := Real.exp_pos _
          have h1 : M * (1 - Real.exp (T * (-δ))) ≤ M := by nlinarith [mul_pos hM_pos this]
          exact div_le_div_of_nonneg_right h1 hT_pos.le
  -- 9: Q * exp(Tz) on -δ + iy: ≤ 2 R M exp(-T δ)
  have h_Q_left : ‖I * (∫ y : ℝ in (-R)..R, Q (-δ + y * I) * Complex.exp (T * (-δ + y * I)))‖ ≤
      2 * R * M * Real.exp (-T * δ) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖∫ y : ℝ in (-R)..R, Q (-δ + y * I) * Complex.exp (T * (-δ + y * I))‖
        ≤ (M * Real.exp (-T * δ)) * |R - (-R)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => by
            rw [Set.uIoc_of_le (by linarith)] at hy
            rw [norm_mul, Complex.norm_exp]
            have hre : ((T : ℂ) * ((-δ : ℂ) + y * I)).re = -T * δ := by simp
            rw [hre]
            gcongr
            exact hM_left y ⟨hy.1.le, hy.2⟩)
      _ = 2 * R * M * Real.exp (-T * δ) := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity)]; ring
  -- Combine all 9 bounds!
  have h_F_bot : ‖∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)‖ ≤ 3 * B / R := by
    have heq : (fun x : ℝ => F ((x : ℂ) - R * I) / ((x : ℂ) - R * I)) =
        (fun x : ℝ => F ((x : ℂ) + ((-1 * R : ℝ) : ℂ) * I) / ((x : ℂ) + ((-1 * R : ℝ) : ℂ) * I)) := by
      ext x; congr 1 <;> (push_cast; ring)
    rw [heq]; exact h_F_horiz (-1) (Or.inr rfl)
  have h_F_top : ‖∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)‖ ≤ 3 * B / R := by
    have heq : (fun x : ℝ => F ((x : ℂ) + R * I) / ((x : ℂ) + R * I)) =
        (fun x : ℝ => F ((x : ℂ) + ((1 * R : ℝ) : ℂ) * I) / ((x : ℂ) + ((1 * R : ℝ) : ℂ) * I)) := by
      ext x; congr 1 <;> (push_cast; ring)
    rw [heq]; exact h_F_horiz 1 (Or.inl rfl)
  have h_HT_bot : ‖∫ x : ℝ in (-R)..0, HT (x - R * I)‖ ≤ 3 * B / R := by
    have heq : (fun x : ℝ => HT ((x : ℂ) - R * I)) =
        (fun x : ℝ => HT ((x : ℂ) + ((-1 * R : ℝ) : ℂ) * I)) := by
      ext x; congr 1; push_cast; ring
    rw [heq]; exact h_HT_horiz (-1) (Or.inr rfl)
  have h_HT_top : ‖∫ x : ℝ in (-R)..0, HT (x + R * I)‖ ≤ 3 * B / R := by
    have heq : (fun x : ℝ => HT ((x : ℂ) + R * I)) =
        (fun x : ℝ => HT ((x : ℂ) + ((1 * R : ℝ) : ℂ) * I)) := by
      ext x; congr 1; push_cast; ring
    rw [heq]; exact h_HT_horiz 1 (Or.inl rfl)
  have h_Q_bot : ‖∫ x : ℝ in (-δ)..0, Q (x - R * I) * Complex.exp (T * (x - R * I))‖ ≤ M / T := by
    have heq : (fun x : ℝ => Q ((x : ℂ) - R * I) * Complex.exp (T * ((x : ℂ) - R * I))) =
        (fun x : ℝ => Q ((x : ℂ) + ((-1 * R : ℝ) : ℂ) * I) * Complex.exp (T * ((x : ℂ) + ((-1 * R : ℝ) : ℂ) * I))) := by
      ext x; congr 1 <;> (congr 1; push_cast; ring)
    rw [heq]; exact h_Q_horiz (-1) (Or.inr rfl)
  have h_Q_top : ‖∫ x : ℝ in (-δ)..0, Q (x + R * I) * Complex.exp (T * (x + R * I))‖ ≤ M / T := by
    have heq : (fun x : ℝ => Q ((x : ℂ) + R * I) * Complex.exp (T * ((x : ℂ) + R * I))) =
        (fun x : ℝ => Q ((x : ℂ) + ((1 * R : ℝ) : ℂ) * I) * Complex.exp (T * ((x : ℂ) + ((1 * R : ℝ) : ℂ) * I))) := by
      ext x; congr 1 <;> (congr 1; push_cast; ring)
    rw [heq]; exact h_Q_horiz 1 (Or.inl rfl)
  have h_total : ‖2 * Real.pi * I * F 0‖ ≤ 24 * B / R + (2 * R * M * Real.exp (-T * δ) + 2 * M / T) := by
    rw [h_id]
    have htri := norm_sub_le
      ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
      (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
      I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
      (∫ x : ℝ in (-R)..0, HT (x - R * I)) +
      (∫ x : ℝ in (-R)..0, HT (x + R * I)) +
      I * (∫ y : ℝ in (-R)..R, HT (-R + y * I)) +
      (∫ x : ℝ in (-δ)..0, Q (x - R * I) * Complex.exp (T * (x - R * I))) -
      (∫ x : ℝ in (-δ)..0, Q (x + R * I) * Complex.exp (T * (x + R * I))))
      (I * (∫ y : ℝ in (-R)..R, Q (-δ + y * I) * Complex.exp (T * (-δ + y * I))))
    linarith [htri,
      norm_sub_le
        ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
        (∫ x : ℝ in (-R)..0, HT (x - R * I)) +
        (∫ x : ℝ in (-R)..0, HT (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, HT (-R + y * I)) +
        (∫ x : ℝ in (-δ)..0, Q (x - R * I) * Complex.exp (T * (x - R * I))))
        (∫ x : ℝ in (-δ)..0, Q (x + R * I) * Complex.exp (T * (x + R * I))),
      norm_add_le
        ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
        (∫ x : ℝ in (-R)..0, HT (x - R * I)) +
        (∫ x : ℝ in (-R)..0, HT (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, HT (-R + y * I)))
        (∫ x : ℝ in (-δ)..0, Q (x - R * I) * Complex.exp (T * (x - R * I))),
      norm_add_le
        ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
        (∫ x : ℝ in (-R)..0, HT (x - R * I)) +
        (∫ x : ℝ in (-R)..0, HT (x + R * I)))
        (I * (∫ y : ℝ in (-R)..R, HT (-R + y * I))),
      norm_add_le
        ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
        (∫ x : ℝ in (-R)..0, HT (x - R * I)))
        (∫ x : ℝ in (-R)..0, HT (x + R * I)),
      norm_sub_le
        ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)))
        (∫ x : ℝ in (-R)..0, HT (x - R * I)),
      norm_add_le
        ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)))
        (I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I))),
      norm_sub_le
        (∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I))
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)),
      h_F_bot, h_F_top, h_F_right, h_HT_bot, h_HT_top, h_HT_left, h_Q_bot, h_Q_top, h_Q_left,
      (by ring : 24 * B / R = 24 * (B / R)), (by ring : 3 * B / R = 3 * (B / R)),
      (by ring : 6 * B / R = 6 * (B / R)), (by ring : 2 * M / T = 2 * (M / T))]
  have h24 : 24 * B / R ≤ Real.pi * ε := by
    rw [div_le_iff₀ hR_pos]
    have hR2 : 24 * B / (Real.pi * ε) ≤ R := le_max_right _ _
    have hpi : 0 < Real.pi * ε := by positivity
    calc 24 * B = (Real.pi * ε) * (24 * B / (Real.pi * ε)) := by field_simp [hpi.ne']
      _ ≤ (Real.pi * ε) * R := by gcongr
  have hlhs : ‖2 * Real.pi * I * F 0‖ = 2 * Real.pi * dist (∫ t in (0 : ℝ)..T, (f t : ℂ)) (g 0) := by
    rw [hF0, dist_eq_norm, norm_sub_rev, norm_mul, norm_mul, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hlhs] at h_total
  nlinarith [Real.pi_pos]

/-! ### Part 2: Prime Number Theorem via Newman Tauberian Theorem -/

private lemma riemannZeta_mul_sub_one_differentiable :
    Differentiable ℂ (Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1) := by
  intro s
  by_cases hs : s = 1
  · subst hs
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : t ≠ 1 := ht
      have h_eq : Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 =ᶠ[𝓝 t]
          (fun s : ℂ => (s - 1) * riemannZeta s) := by
        filter_upwards [isOpen_ne.mem_nhds hne] with u hu
        exact Function.update_of_ne hu _ _
      exact (((differentiableAt_id.sub (differentiableAt_const 1)).mul
        (differentiableAt_riemannZeta hne)).congr_of_eventuallyEq h_eq)
    · simpa [continuousAt_update_same] using riemannZeta_residue_one
  · have h_eq : Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 =ᶠ[𝓝 s]
        (fun s : ℂ => (s - 1) * riemannZeta s) := by
      filter_upwards [isOpen_ne.mem_nhds hs] with u hu
      exact Function.update_of_ne hu _ _
    exact (((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq h_eq)

private lemma exists_analytic_continuation_psi_laplace :
    ∃ (g : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ {z : ℂ | 0 ≤ z.re} ⊆ U ∧
      DifferentiableOn ℂ g U ∧
      ∀ z : ℂ, 0 < z.re →
        g z = (-deriv riemannZeta (z + 1) / riemannZeta (z + 1)) / (z + 1) - 1 / z := by
  let h : ℂ → ℂ := fun z => Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 (z + 1)
  have hh_diff : Differentiable ℂ h :=
    riemannZeta_mul_sub_one_differentiable.comp (differentiable_id.add (differentiable_const 1))
  have hh_ne : ∀ z : ℂ, 0 ≤ z.re → h z ≠ 0 := by
    intro z hz
    by_cases h0 : z = 0
    · subst h0; simp [h]
    · have h1 : z + 1 ≠ 1 := by intro he; apply h0; linear_combination he
      simp only [h, Function.update_of_ne h1, add_sub_cancel_right]
      exact mul_ne_zero h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  let U : Set ℂ := {z : ℂ | h z ≠ 0 ∧ z + 1 ≠ 0}
  have hU_open : IsOpen U :=
    (isOpen_ne.preimage hh_diff.continuous).inter
      (isOpen_ne.preimage (continuous_id.add continuous_const))
  have hU_half : {z : ℂ | 0 ≤ z.re} ⊆ U := by
    intro z hz
    refine ⟨hh_ne z hz, ?_⟩
    intro h0
    have := congr_arg Complex.re h0
    simp at this
    have hz' : 0 ≤ z.re := hz
    linarith
  let g : ℂ → ℂ := fun z => -1 / (z + 1) - deriv h z / (h z * (z + 1))
  have hg_diff : DifferentiableOn ℂ g U := by
    have hh'_diff : Differentiable ℂ (deriv h) := hh_diff.deriv
    refine ((differentiableOn_const (-1 : ℂ)).div
      (differentiableOn_id.add (differentiableOn_const 1)) (fun z hz => hz.2)).sub ?_
    exact hh'_diff.differentiableOn.div
      (hh_diff.differentiableOn.mul (differentiableOn_id.add (differentiableOn_const 1)))
      (fun z hz => mul_ne_zero hz.1 hz.2)
  refine ⟨g, U, hU_open, hU_half, hg_diff, ?_⟩
  intro z hz
  have hz_ne : z ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
  have hz1_ne : z + 1 ≠ 0 := by
    intro h0; have := congr_arg Complex.re h0; simp at this; linarith
  have hζ_ne : riemannZeta (z + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  have h_eq_nhds : h =ᶠ[𝓝 z] (fun w : ℂ => w * riemannZeta (w + 1)) := by
    filter_upwards [isOpen_ne.mem_nhds hz_ne] with w hw
    have hw1 : w + 1 ≠ 1 := by intro he; apply hw; linear_combination he
    simp [h, Function.update_of_ne hw1]
  have h_val : h z = z * riemannZeta (z + 1) := h_eq_nhds.eq_of_nhds
  have h_deriv : deriv h z = riemannZeta (z + 1) + z * deriv riemannZeta (z + 1) := by
    rw [h_eq_nhds.deriv_eq]
    have hd1 : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id z
    have hz1 : z + 1 ≠ 1 := by intro he; apply hz_ne; linear_combination he
    have hd2 : HasDerivAt (fun w : ℂ => riemannZeta (w + 1)) (deriv riemannZeta (z + 1)) z :=
      HasDerivAt.comp_add_const z 1 (differentiableAt_riemannZeta hz1).hasDerivAt
    have hd3 : HasDerivAt (fun w : ℂ => w * riemannZeta (w + 1))
        (1 * riemannZeta (z + 1) + z * deriv riemannZeta (z + 1)) z := hd1.mul hd2
    rw [hd3.deriv, one_mul]
  simp only [g, h_val, h_deriv]
  field_simp [hz_ne, hz1_ne, hζ_ne]
  ring

private lemma psi_laplace_eq {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0 : ℝ),
      (((Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1 : ℝ) : ℂ) * Complex.exp (-z * t)) =
      (-deriv riemannZeta (z + 1) / riemannZeta (z + 1)) / (z + 1) - 1 / z := by
  let s : ℂ := z + 1
  have hs : 1 < s.re := by simp [s]; linarith
  have hs_ne : s ≠ 0 := by
    intro h0
    have h1 : s.re = 0 := by rw [h0, Complex.zero_re]
    linarith
  -- Split into ∫ ψ(e^t) e^{-st} dt - ∫ e^{-zt} dt
  have h_exp_int : IntegrableOn (fun t : ℝ => Complex.exp (-z * t)) (Set.Ioi 0) volume := by
    have := integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0
    refine this.mono' (by fun_prop : Continuous fun t : ℝ => Complex.exp (-z * t)).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Complex.norm_exp]; simp
  have h_exp_val : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * t) = 1 / z := by
    rw [integral_exp_mul_complex_Ioi (by simp; linarith) 0]
    simp [div_neg, neg_div]
  -- Define F n t = Λ(n) * 1_{log n ≤ t} * e^{-st} (for n ≥ 1)
  let F : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0 else Set.indicator (Set.Ici (Real.log n))
      (fun u => (Λ n : ℂ) * Complex.exp (-s * u)) t
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioi 0) volume := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn]
    · have h_log_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      have h_int_s : IntegrableOn (fun u : ℝ => (Λ n : ℂ) * Complex.exp (-s * u)) (Set.Ioi 0) volume := by
        have := (integrableOn_exp_mul_Ioi (a := -s.re) (by linarith) 0).const_mul (Λ n)
        refine this.mono' (by fun_prop : Continuous fun u : ℝ => (Λ n : ℂ) * Complex.exp (-s * u)).aestronglyMeasurable ?_
        filter_upwards with u
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_exp]
        simp
      simp only [F, hn, ↓reduceIte]
      exact h_int_s.indicator measurableSet_Ici
  have hF_norm_eval : ∀ n : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ =
        if n = 0 then 0 else Λ n * (n : ℝ) ^ (-s.re) / s.re := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn]
    · simp only [F, hn, ↓reduceIte]
      have h_log_nonneg : 0 ≤ Real.log n :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      have heq : ∀ t : ℝ, ‖Set.indicator (Set.Ici (Real.log n))
          (fun u => (Λ n : ℂ) * Complex.exp (-s * u)) t‖ =
          Set.indicator (Set.Ici (Real.log n)) (fun u => Λ n * Real.exp (-s.re * u)) t := by
        intro t
        by_cases ht : t ∈ Set.Ici (Real.log n)
        · simp [Set.indicator_of_mem ht, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_exp]
        · simp [Set.indicator_of_notMem ht]
      simp_rw [heq]
      rw [setIntegral_indicator measurableSet_Ici]
      have hset : (Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) : Set ℝ) =ᵐ[volume] (Set.Ioi (Real.log n) : Set ℝ) := by
        have hsub : Set.Ioi (Real.log n) ⊆ Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) :=
          fun t ht => ⟨Set.mem_Ioi.mpr (lt_of_le_of_lt h_log_nonneg (Set.mem_Ioi.mp ht)),
            Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp ht))⟩
        have hdiff : (Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n)) \ Set.Ioi (Real.log n) ⊆ {Real.log n} := by
          intro t ⟨⟨_, hge⟩, hnot⟩
          simp only [Set.mem_Ioi, not_lt] at hnot
          exact Set.mem_singleton_iff.mpr (le_antisymm hnot (Set.mem_Ici.mp hge))
        exact EventuallyEq.symm (ae_eq_set.mpr ⟨by simp [Set.diff_eq_empty.mpr hsub],
          measure_mono_null hdiff (measure_singleton _)⟩)
      rw [setIntegral_congr_set hset, integral_const_mul, integral_exp_mul_Ioi (by linarith) (Real.log n)]
      have hpow : Real.exp (-s.re * Real.log n) = (n : ℝ) ^ (-s.re) := by
        rw [Real.rpow_def_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn), mul_comm]
      rw [hpow]
      ring
  have hF_sum : Summable (fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) := by
    simp_rw [hF_norm_eval]
    have hL : LSeriesSummable (fun n => (Λ n : ℂ)) s :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    have hL' : Summable (fun n : ℕ => ‖LSeries.term (fun m => (Λ m : ℂ)) s n‖ / s.re) :=
      hL.norm.div_const s.re
    refine hL'.congr (fun n => ?_)
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hF_eval : ∀ n : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), F n t = LSeries.term (fun m => (Λ m : ℂ)) s n / s := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn]
    · simp only [F, hn, ↓reduceIte, LSeries.term_of_ne_zero hn]
      have h_log_nonneg : 0 ≤ Real.log n :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      rw [setIntegral_indicator measurableSet_Ici]
      have hset : (Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) : Set ℝ) =ᵐ[volume] (Set.Ioi (Real.log n) : Set ℝ) := by
        have hsub : Set.Ioi (Real.log n) ⊆ Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) :=
          fun t ht => ⟨Set.mem_Ioi.mpr (lt_of_le_of_lt h_log_nonneg (Set.mem_Ioi.mp ht)),
            Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp ht))⟩
        have hdiff : (Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n)) \ Set.Ioi (Real.log n) ⊆ {Real.log n} := by
          intro t ⟨⟨_, hge⟩, hnot⟩
          simp only [Set.mem_Ioi, not_lt] at hnot
          exact Set.mem_singleton_iff.mpr (le_antisymm hnot (Set.mem_Ici.mp hge))
        exact EventuallyEq.symm (ae_eq_set.mpr ⟨by simp [Set.diff_eq_empty.mpr hsub],
          measure_mono_null hdiff (measure_singleton _)⟩)
      rw [setIntegral_congr_set hset, integral_const_mul,
        integral_exp_mul_complex_Ioi (by simp; linarith) (Real.log n)]
      have hpow : Complex.exp (-s * (Real.log n : ℂ)) = ((n : ℂ) ^ s)⁻¹ := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← Complex.exp_neg]
        congr 1
        rw [Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast]
        ring
      rw [hpow]
      field_simp [hs_ne]
  have htsum_eq : ∀ t : ℝ, 0 < t →
      ∑' n : ℕ, F n t = (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * t) := by
    intro t ht
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊Real.exp t⌋₊)]
    · rw [Chebyshev.psi, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hle : Real.log n ≤ t := by
        rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))]
        exact (Nat.le_floor_iff (Real.exp_pos t).le).mp (Finset.mem_Ioc.mp hn).2
      simp [F, hn0, Set.indicator_of_mem (Set.mem_Ici.mpr hle)]
    · intro n hn
      by_cases hn0 : n = 0
      · simp [F, hn0]
      · simp only [Finset.mem_Ioc, not_and, not_le] at hn
        have hgt : ⌊Real.exp t⌋₊ < n := hn (Nat.pos_of_ne_zero hn0)
        have hlt : Real.exp t < n := (Nat.floor_lt (Real.exp_pos t).le).mp hgt
        have hnot : ¬ (Real.log n ≤ t) := by
          rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))]
          linarith
        simp only [F, hn0, ↓reduceIte, Set.indicator_of_notMem (show t ∉ Set.Ici (Real.log n) from hnot)]
  have h_psi_int_eq :
      ∫ t in Set.Ioi (0 : ℝ), (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * t) =
        (-deriv riemannZeta s / riemannZeta s) / s := by
    have h1 := integral_tsum_of_summable_integral_norm hF_int hF_sum
    have h2 : ∫ t in Set.Ioi (0 : ℝ), ∑' n : ℕ, F n t =
        ∫ t in Set.Ioi (0 : ℝ), (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * t) :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => htsum_eq t ht)
    rw [← h2, ← h1]
    simp_rw [hF_eval]
    rw [tsum_div_const, ← LSeries, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  have h_psi_integrable :
      IntegrableOn (fun t : ℝ => (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * t))
        (Set.Ioi 0) volume := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * t))
        (volume.restrict (Set.Ioi 0)) := by
      have hpsi_mono : Monotone (fun t : ℝ => Chebyshev.psi (Real.exp t)) :=
        fun a b hab => Chebyshev.psi_mono (Real.exp_le_exp.mpr hab)
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hpsi_mono.measurable.aestronglyMeasurable.restrict).mul
        (by fun_prop : Continuous fun t : ℝ => Complex.exp (-s * t)).aestronglyMeasurable
    have hdom : IntegrableOn (fun t : ℝ => (Real.log 4 + 4) * Real.exp (-z.re * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0).const_mul _
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.psi_nonneg _),
      Complex.norm_exp]
    have hre : (-s * (t : ℂ)).re = -z.re * t - t := by simp [s]; ring
    rw [hre, sub_eq_add_neg, Real.exp_add]
    calc Chebyshev.psi (Real.exp t) * (Real.exp (-z.re * t) * Real.exp (-t))
        ≤ ((Real.log 4 + 4) * Real.exp t) * (Real.exp (-z.re * t) * Real.exp (-t)) := by
          gcongr
          exact Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le
      _ = (Real.log 4 + 4) * Real.exp (-z.re * t) * (Real.exp t * Real.exp (-t)) := by ring
      _ = (Real.log 4 + 4) * Real.exp (-z.re * t) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have h_integrand : ∀ t : ℝ,
      (((Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1 : ℝ) : ℂ) * Complex.exp (-z * t)) =
        (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * t) - Complex.exp (-z * t) := by
    intro t
    push_cast
    rw [sub_mul, one_mul]
    congr 1
    have : Complex.exp (-s * (t : ℂ)) = (Real.exp (-t) : ℂ) * Complex.exp (-z * (t : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [s]
      push_cast; ring
    rw [this, Complex.ofReal_exp]; push_cast; ring
  simp_rw [h_integrand]
  rw [integral_sub h_psi_integrable h_exp_int, h_psi_int_eq, h_exp_val]

private lemma psi_asymptotic :
    Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1) := by
  let f : ℝ → ℝ := fun t => Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1
  have hf_meas : AEStronglyMeasurable f volume := by
    have hmono : Monotone (fun t : ℝ => Chebyshev.psi (Real.exp t)) :=
      fun a b hab => Chebyshev.psi_mono (Real.exp_le_exp.mpr hab)
    exact ((Real.continuous_exp.comp continuous_neg).measurable.mul
      hmono.measurable).sub measurable_const |>.aestronglyMeasurable
  have hf_bound : ∀ t ≥ 0, |f t| ≤ Real.log 4 + 5 := by
    intro t _
    have h1 : 0 ≤ Real.exp (-t) * Chebyshev.psi (Real.exp t) :=
      mul_nonneg (Real.exp_pos _).le (Chebyshev.psi_nonneg _)
    have h2 : Real.exp (-t) * Chebyshev.psi (Real.exp t) ≤ Real.log 4 + 4 := by
      calc Real.exp (-t) * Chebyshev.psi (Real.exp t)
          ≤ Real.exp (-t) * ((Real.log 4 + 4) * Real.exp t) := by
            gcongr; exact Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le
        _ = (Real.log 4 + 4) * (Real.exp (-t) * Real.exp t) := by ring
        _ = Real.log 4 + 4 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨g, U, hU, hU_half, hg_diff, hg_eq⟩ := exists_analytic_continuation_psi_laplace
  have hconv_c := newman_tauberian (B := Real.log 4 + 5) (by positivity) hf_meas hf_bound
    hU hU_half hg_diff (fun z hz => by rw [hg_eq z hz, psi_laplace_eq hz])
  have hconv : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (g 0).re) := by
    have := Complex.continuous_re.continuousAt.tendsto.comp hconv_c
    refine this.congr (fun T => ?_)
    simp [intervalIntegral.integral_ofReal]
  have hf_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff]
    refine Integrable.mono' (integrableOn_const (C := Real.log 4 + 5) (hs := measure_Ioc_lt_top.ne)) hf_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hab] at ht
    rw [Real.norm_eq_abs]
    exact hf_bound t (le_trans ha ht.1.le)
  -- Deduce ψ(x)/x → 1 from convergence of ∫_0^T f(t) dt
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- Cauchy condition on ∫_0^T f(t) dt
  have hcauchy := Metric.tendsto_atTop.mp hconv (δ ^ 2 / 8) (by positivity)
  obtain ⟨T₀, hT₀⟩ := hcauchy
  have h_int_small : ∀ A B : ℝ, max 0 T₀ ≤ A → A ≤ B →
      |∫ t in A..B, f t| < δ ^ 2 / 4 := by
    intro A B hA hAB
    have hA0 : 0 ≤ A := le_trans (le_max_left 0 T₀) hA
    have hAT : T₀ ≤ A := le_trans (le_max_right 0 T₀) hA
    have hBT : T₀ ≤ B := le_trans hAT hAB
    have hsub : ∫ t in A..B, f t = (∫ t in (0 : ℝ)..B, f t) - (∫ t in (0 : ℝ)..A, f t) := by
      have := intervalIntegral.integral_add_adjacent_intervals (hf_int 0 A le_rfl hA0) (hf_int A B hA0 hAB)
      linarith
    rw [hsub]
    have h1 := hT₀ B hBT
    have h2 := hT₀ A hAT
    rw [Real.dist_eq] at h1 h2
    have htri := abs_sub_le (∫ t in (0 : ℝ)..B, f t) (g 0).re (∫ t in (0 : ℝ)..A, f t)
    rw [abs_sub_comm (g 0).re] at htri
    linarith
  refine ⟨Real.exp (max 0 T₀ + 1), fun x hx => ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : max 0 T₀ + 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx_pos]; exact hx
  rw [Real.dist_eq, abs_lt]
  constructor
  · -- Lower bound: 1 - ε < ψ(x) / x
    by_contra hle
    push Not at hle
    have hψ_le : Chebyshev.psi x ≤ (1 - δ) * x := by
      have : Chebyshev.psi x / x ≤ 1 - δ := by linarith
      exact (div_le_iff₀ hx_pos).mp this
    let A : ℝ := Real.log x - δ
    let B : ℝ := Real.log x
    have hA_ge : max 0 T₀ ≤ A := by linarith
    have hAB : A ≤ B := by linarith
    have hA0 : 0 ≤ A := le_trans (le_max_left 0 T₀) hA_ge
    -- On [A, B], e^{-t} ψ(e^t) - 1 ≤ e^{-t} (1 - δ) e^B - 1 = (1 - δ) e^{B - t} - 1
    have hupper : ∫ t in A..B, f t ≤
        ∫ t in A..B, ((1 - δ) * Real.exp (B - t) - 1) := by
      refine intervalIntegral.integral_mono_on hAB (hf_int A B hA0 hAB)
        (by fun_prop : Continuous fun t : ℝ => (1 - δ) * Real.exp (B - t) - 1).continuousOn.intervalIntegrable ?_
      intro t ht
      simp only [f]
      have hmono : Chebyshev.psi (Real.exp t) ≤ Chebyshev.psi x := by
        apply Chebyshev.psi_mono
        calc Real.exp t ≤ Real.exp B := Real.exp_le_exp.mpr ht.2
          _ = x := Real.exp_log hx_pos
      calc Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1
          ≤ Real.exp (-t) * ((1 - δ) * x) - 1 := by
            gcongr; exact le_trans hmono hψ_le
        _ = (1 - δ) * (Real.exp (-t) * Real.exp B) - 1 := by rw [Real.exp_log hx_pos]; ring
        _ = (1 - δ) * Real.exp (B - t) - 1 := by rw [← Real.exp_add, show -t + B = B - t by ring]
    have heval : ∫ t in A..B, ((1 - δ) * Real.exp (B - t) - 1) =
        (1 - δ) * (Real.exp δ - 1) - δ := by
      have hd : ∀ t ∈ Set.uIcc A B,
          HasDerivAt (fun u : ℝ => -(1 - δ) * Real.exp (B - u) - u)
            ((1 - δ) * Real.exp (B - t) - 1) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ => B - u) (0 - 1) t :=
          (hasDerivAt_const t B).sub (hasDerivAt_id t)
        have h2 : HasDerivAt (fun u : ℝ => -(1 - δ) * Real.exp (B - u) - u)
            (-(1 - δ) * (Real.exp (B - t) * (0 - 1)) - 1) t :=
          (h1.exp.const_mul (-(1 - δ))).sub (hasDerivAt_id t)
        convert h2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by fun_prop : Continuous fun t : ℝ => (1 - δ) * Real.exp (B - t) - 1).continuousOn.intervalIntegrable]
      have hBA : B - A = δ := by simp [A, B]
      rw [sub_self, Real.exp_zero, hBA]
      ring
    -- Use exp(δ) ≤ 1 + δ + 5/8 * δ^2 for 0 < δ ≤ 1/2
    have hexp_ub : Real.exp δ ≤ 1 + δ + (5 / 8) * δ ^ 2 := by
      have h1 := Real.exp_bound (x := δ) (n := 3) (by rw [abs_of_pos hδ_pos]; linarith) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add, Nat.factorial_two,
        Nat.cast_ofNat] at h1
      rw [abs_of_pos hδ_pos] at h1
      have h2 := (abs_le.mp h1).2
      norm_num [Nat.factorial] at h2
      nlinarith [sq_nonneg δ]
    have hneg : (1 - δ) * (Real.exp δ - 1) - δ ≤ -(3 / 8) * δ ^ 2 := by
      nlinarith [sq_nonneg δ]
    have hsm := (abs_lt.mp (h_int_small A B hA_ge hAB)).1
    nlinarith [sq_pos_of_pos hδ_pos]
  · -- Upper bound: ψ(x) / x < 1 + ε
    by_contra hge
    push Not at hge
    have hψ_ge : (1 + δ) * x ≤ Chebyshev.psi x := by
      have : 1 + δ ≤ Chebyshev.psi x / x := by linarith
      exact (le_div_iff₀ hx_pos).mp this
    let A : ℝ := Real.log x
    let B : ℝ := Real.log x + δ
    have hA_ge : max 0 T₀ ≤ A := by linarith
    have hAB : A ≤ B := by linarith
    have hA0 : 0 ≤ A := le_trans (le_max_left 0 T₀) hA_ge
    have hlower : ∫ t in A..B, ((1 + δ) * Real.exp (A - t) - 1) ≤ ∫ t in A..B, f t := by
      refine intervalIntegral.integral_mono_on hAB
        (by fun_prop : Continuous fun t : ℝ => (1 + δ) * Real.exp (A - t) - 1).continuousOn.intervalIntegrable
        (hf_int A B hA0 hAB) ?_
      intro t ht
      simp only [f]
      have hmono : Chebyshev.psi x ≤ Chebyshev.psi (Real.exp t) := by
        apply Chebyshev.psi_mono
        calc x = Real.exp A := (Real.exp_log hx_pos).symm
          _ ≤ Real.exp t := Real.exp_le_exp.mpr ht.1
      calc (1 + δ) * Real.exp (A - t) - 1
          = Real.exp (-t) * ((1 + δ) * x) - 1 := by
            rw [← Real.exp_log hx_pos, show A - t = -t + Real.log x by simp [A]; ring, Real.exp_add]
            ring
        _ ≤ Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1 := by
            gcongr; exact le_trans hψ_ge hmono
    have heval : ∫ t in A..B, ((1 + δ) * Real.exp (A - t) - 1) =
        (1 + δ) * (1 - Real.exp (-δ)) - δ := by
      have hd : ∀ t ∈ Set.uIcc A B,
          HasDerivAt (fun u : ℝ => -(1 + δ) * Real.exp (A - u) - u)
            ((1 + δ) * Real.exp (A - t) - 1) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ => A - u) (0 - 1) t :=
          (hasDerivAt_const t A).sub (hasDerivAt_id t)
        have h2 : HasDerivAt (fun u : ℝ => -(1 + δ) * Real.exp (A - u) - u)
            (-(1 + δ) * (Real.exp (A - t) * (0 - 1)) - 1) t :=
          (h1.exp.const_mul (-(1 + δ))).sub (hasDerivAt_id t)
        convert h2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by fun_prop : Continuous fun t : ℝ => (1 + δ) * Real.exp (A - t) - 1).continuousOn.intervalIntegrable]
      have hAB' : A - B = -δ := by simp [A, B]
      rw [sub_self, Real.exp_zero, hAB']
      ring
    -- Use exp(-δ) ≤ 1 - δ + δ^2 / 2 (since 1 - δ + δ^2/2 - exp(-δ) ≥ 0, or Taylor bound)
    have hexp_ub : Real.exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 := by
      have h1 := Real.exp_bound (x := -δ) (n := 2) (by rw [abs_neg, abs_of_pos hδ_pos]; linarith) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add] at h1
      rw [abs_neg, abs_of_pos hδ_pos] at h1
      have h2 := (abs_le.mp h1).2
      norm_num at h2
      -- Actually n=2 gives error ≤ δ^2 * 3 / 4; use exp(-δ) = 1 / exp(δ) and exp(δ) ≥ 1 + δ + δ^2/2!
      have h3 : 1 + δ + δ ^ 2 / 2 ≤ Real.exp δ := by
        have := Real.sum_le_exp_of_nonneg hδ_pos.le 3
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      have h4 : Real.exp (-δ) = (Real.exp δ)⁻¹ := Real.exp_neg δ
      rw [h4]
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos δ)]
      calc (1 : ℝ) ≤ (1 - δ + δ ^ 2 / 2) * (1 + δ + δ ^ 2 / 2) := by
            have : (1 - δ + δ ^ 2 / 2) * (1 + δ + δ ^ 2 / 2) - 1 = δ ^ 4 / 4 := by ring
            nlinarith [sq_nonneg (δ ^ 2)]
        _ ≤ (1 - δ + δ ^ 2 / 2) * Real.exp δ := by
            gcongr; nlinarith [sq_nonneg δ]
    have hpos : δ ^ 2 / 4 ≤ (1 + δ) * (1 - Real.exp (-δ)) - δ := by
      nlinarith [sq_nonneg δ]
    have hsm := (abs_lt.mp (h_int_small A B hA_ge hAB)).2
    linarith

private lemma theta_asymptotic : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) := by
    have hdiff : Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (show Tendsto (fun x : ℝ => 2 * Real.log x / Real.sqrt x) atTop (𝓝 0) from ?_)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hxpos : 0 < x := by linarith
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hxpos]
        calc |Chebyshev.psi x - Chebyshev.theta x| / x
            ≤ (2 * Real.sqrt x * Real.log x) / x := by
              gcongr; exact Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx
          _ = 2 * Real.log x / Real.sqrt x := by
              field_simp [Real.sqrt_ne_zero'.mpr hxpos]
              rw [Real.sq_sqrt hxpos.le]; ring
      · have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
        have h2 := h1.tendsto_div_nhds_zero.const_mul (2 : ℝ)
        simp only [mul_zero] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [Real.sqrt_eq_rpow]
        ring
    have h := psi_asymptotic.sub hdiff
    simp only [sub_zero] at h
    refine h.congr (fun x => by ring)

end OMA.P_mo_334161
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/mo-416579.lean#L12-L1701 (via LTS Wiki)
-- Credit: @ptc-prover-bot, HilbertDB.MertensThird and the PrimeNumberTheoremAnd authors.
-- The Mertens section below is the DB module HilbertDB.MertensThird, extracted from PrimeNumberTheoremAnd
-- (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd, Apache-2.0), files EulerMaclaurin.lean and
-- IEANTN/Mertens.lean; proofs unchanged.
-- source: PrimeNumberTheoremAnd (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd, commit c39a751132c88b6e8080b74c74023fd95b3d8be0, Apache-2.0), files PrimeNumberTheoremAnd/EulerMaclaurin.lean and PrimeNumberTheoremAnd/IEANTN/Mertens.lean; extracted 2026-11-29 by agent J970 (study/J970/make_db.py): blueprint attributes and comments removed, `private` removed, wrapped in namespace HilbertDB.MertensThird; proofs unchanged. Compiled on the site toolchain (Lean v4.33.1, formal-conjectures Mathlib).

/-
ATTRIBUTION / LICENSE NOTICE.
EulerMaclaurin.lean and IEANTN/Mertens.lean are from the PrimeNumberTheoremAnd project,
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd , commit c39a751132c88b6e8080b74c74023fd95b3d8be0,
used under the Apache License 2.0. Modifications: mechanical (see the source line above).
-/

namespace HilbertDB.MertensThird
section
open Finset Interval MeasureTheory
variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}
end
namespace RealAux
open _root_.Real
open Filter Asymptotics
theorem inv_log_eq_o_one : (fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)) := by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp
end RealAux
section Issue1584
open MeasureTheory Set Filter Topology
lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun v : ℝ => Real.log v * Real.exp (-v)) (Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  ·
    have hlog : IntegrableOn (fun v : ℝ => Real.log v) (Ioc 0 1) volume := by
      have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)] at this
    apply Integrable.mono' hlog.norm
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      have h2 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv.1])
      rw [h1]
      nlinarith [abs_nonneg (Real.log v), Real.exp_pos (-v)]
  ·
    have hexp : IntegrableOn (fun v : ℝ => (2 : ℝ) * Real.exp ((-1/2) * v)) (Ioi 1) volume := by
      exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 1).const_mul 2
    apply Integrable.mono' hexp
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1 : (1 : ℝ) ≤ v := le_of_lt hv
      have hvpos : (0 : ℝ) < v := by linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hlogabs : |Real.log v| = Real.log v :=
        abs_of_nonneg (Real.log_nonneg hv1)
      have hexpabs : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      rw [hlogabs, hexpabs]
      have hlogv : Real.log v ≤ v := (Real.log_le_sub_one_of_pos hvpos).trans (by linarith)
      have hvexp : v ≤ 2 * Real.exp (v/2) := by
        have := Real.add_one_le_exp (v/2)
        nlinarith [Real.exp_pos (v/2)]
      have hstep : Real.log v * Real.exp (-v) ≤ 2 * Real.exp (v/2) * Real.exp (-v) := by
        apply mul_le_mul_of_nonneg_right (hlogv.trans hvexp) (le_of_lt (Real.exp_pos _))
      have heq : 2 * Real.exp (v/2) * Real.exp (-v) = 2 * Real.exp ((-1/2) * v) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      rw [heq] at hstep
      exact hstep
lemma integral_log_mul_exp_neg_eq_deriv_Gamma :
    ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) = deriv Real.Gamma 1 := by
  set I : ℝ := ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) with hI
  have h1 := Complex.hasDerivAt_GammaIntegral (s := (1 : ℂ)) (by norm_num)
  have hval : (∫ t : ℝ in Ioi 0, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t))))
      = (I : ℂ) := by
    have key : ∀ t : ℝ, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t)))
        = ((Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
      intro t
      rw [sub_self, Complex.cpow_zero, one_mul, Complex.ofReal_mul]
    simp_rw [key]
    rw [integral_complex_ofReal, hI]
  rw [hval] at h1
  have h2 : HasDerivAt Complex.Gamma (I : ℂ) 1 := by
    apply h1.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by norm_num)] with z hz
    exact Complex.Gamma_eq_integral hz
  have h3 := h2.real_of_complex
  have h4 : HasDerivAt Real.Gamma I 1 := by
    have hcongr : (fun x : ℝ => (Complex.Gamma ↑x).re) = Real.Gamma := by
      funext x
      rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    rw [hcongr, Complex.ofReal_re] at h3
    exact h3
  rw [← h4.deriv]
theorem mul_integ_log_log_eq_aux (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) =
      - Real.log (s - 1) + deriv Real.Gamma 1 := by
  have hs0 : 0 < s - 1 := by linarith
  set f : ℝ → ℝ := fun x => (s - 1) * Real.log x with hf_def
  set f' : ℝ → ℝ := fun x => (s - 1) / x with hf'_def
  set g : ℝ → ℝ := fun u => (Real.log u - Real.log (s - 1)) * Real.exp (-u) with hg_def
  have hf1 : f 1 = 0 := by simp [hf_def]
  have hf_cont : ContinuousOn f (Ici 1) := by
    apply ContinuousOn.mul continuousOn_const
    apply Real.continuousOn_log.mono
    intro x hx
    simp only [mem_Ici] at hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith
  have hft : Tendsto f atTop atTop := by
    apply Filter.Tendsto.const_mul_atTop hs0
    exact Real.tendsto_log_atTop
  have hff' : ∀ x ∈ Ioi (1:ℝ), HasDerivWithinAt f (f' x) (Ioi x) x := by
    intro x hx
    simp only [mem_Ioi] at hx
    have hxne : x ≠ 0 := by linarith
    have := (Real.hasDerivAt_log hxne).const_mul (s - 1)
    have h2 : HasDerivAt f ((s - 1) * x⁻¹) x := this
    have : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
    rw [this] at h2
    exact h2.hasDerivWithinAt
  have hmono : StrictMonoOn f (Ici 1) := by
    intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    apply mul_lt_mul_of_pos_left _ hs0
    exact Real.log_lt_log (by linarith) hab
  have himg_Ioi : f '' Ioi 1 = Ioi 0 := by
    ext y
    simp only [Set.mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 < Real.log x := Real.log_pos hx
      positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_lt_exp_iff.mpr (div_pos hy hs0)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have himg_Ici : f '' Ici 1 = Ici 0 := by
    ext y
    simp only [Set.mem_image, mem_Ici]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 ≤ Real.log x := Real.log_nonneg hx
      rw [hf_def]; positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_le_exp_iff.mpr (div_nonneg hy hs0.le)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have hg_cont : ContinuousOn g (f '' Ioi 1) := by
    rw [himg_Ioi]
    apply ContinuousOn.mul
    · apply ContinuousOn.sub _ continuousOn_const
      apply Real.continuousOn_log.mono
      intro u hu
      simp only [mem_Ioi] at hu
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  have hg1 : IntegrableOn g (f '' Ici 1) := by
    rw [himg_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have : g = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [this]
    exact e1.sub e2
  have hg2 : IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici 1) := by
    have hff'_Ici : ∀ x ∈ Ici (1:ℝ), HasDerivWithinAt f (f' x) (Ici 1) x := by
      intro x hx
      simp only [mem_Ici] at hx
      have hxne : x ≠ 0 := by linarith
      have hd : HasDerivAt f ((s - 1) * x⁻¹) x := (Real.hasDerivAt_log hxne).const_mul (s - 1)
      have heq : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
      rw [heq] at hd
      exact hd.hasDerivWithinAt
    have hinj : InjOn f (Ici 1) := hmono.injOn
    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ici (1:ℝ)) (f := f) (f' := f') measurableSet_Ici hff'_Ici hinj g
    rw [hiff] at hg1
    apply hg1.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with x hx
    simp only [mem_Ici] at hx
    have hxpos : (0:ℝ) < x := by linarith
    have hf'pos : 0 < f' x := by rw [hf'_def]; positivity
    simp only [smul_eq_mul, Function.comp, abs_of_pos hf'pos]
    ring
  have hcov := integral_comp_mul_deriv_Ioi hf_cont hft hff' hg_cont hg1 hg2
  rw [hf1] at hcov
  have hrhs : ∫ u in Ioi (0:ℝ), g u = deriv Real.Gamma 1 - Real.log (s - 1) := by
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hsplit : (fun u => g u)
        = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [show (∫ u in Ioi (0:ℝ), g u)
        = ∫ u in Ioi (0:ℝ), (Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u))
        from by rw [hsplit]]
    rw [integral_sub e1 e2, integral_log_mul_exp_neg_eq_deriv_Gamma]
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have hlhs : ∫ x in Ioi (1:ℝ), (g ∘ f) x * f' x
      = (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) := by
    have hpt : ∀ x ∈ Ioi (1:ℝ), (g ∘ f) x * f' x
        = (s - 1) * (Real.log (Real.log x) * x ^ (-s)) := by
      intro x hx
      simp only [mem_Ioi] at hx
      have hxpos : (0:ℝ) < x := by linarith
      have hlogpos : 0 < Real.log x := Real.log_pos hx
      have hlogne : Real.log x ≠ 0 := ne_of_gt hlogpos
      have hs1ne : s - 1 ≠ 0 := ne_of_gt hs0
      simp only [Function.comp, hf_def, hg_def, hf'_def]
      rw [Real.log_mul hs1ne hlogne]
      have hexp : Real.exp (-((s - 1) * Real.log x)) = x ^ (-(s - 1)) := by
        rw [Real.rpow_def_of_pos hxpos]
        ring_nf
      rw [hexp]
      have hx1 : x ^ (-(s - 1)) * ((s - 1) / x) = (s - 1) * x ^ (-s) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one x]
        rw [show x ^ (-(s - 1)) * ((s - 1) * x ^ (-1 : ℝ))
            = (s - 1) * (x ^ (-(s - 1)) * x ^ (-1 : ℝ)) by ring]
        rw [← Real.rpow_add hxpos]
        ring_nf
      rw [show (Real.log (s - 1) + Real.log (Real.log x) - Real.log (s - 1))
          = Real.log (Real.log x) by ring]
      linear_combination Real.log (Real.log x) * hx1
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  rw [hlhs, hrhs] at hcov
  rw [hcov]
  ring
end Issue1584
namespace Mertens
open _root_.Real RealAux Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log
lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)
lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]
theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]
noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
theorem sum_mangoldt_div_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind
theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring
theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring
theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]
theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ sum_mangoldt_div_eq_log hx⟩
theorem E₁Λ.bounded : E₁Λ =O[atTop] (fun _ ↦ (1:ℝ)) := by
  simp only [isBigO_iff, norm_eq_abs, norm_one, mul_one,
    eventually_atTop]
  exact ⟨log 4 + 4, 1, fun _ hx ↦ sum_mangoldt_div_eq_log hx⟩
noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
theorem sum_log_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
    grind
theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity
theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]
noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl
theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity
lemma antitoneOn_log_div_sq :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]
lemma log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)
lemma log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith
lemma tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp
lemma integrableOn_log_div_sq :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq
lemma integral_log_div_sq :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq]
  ring_nf
lemma summable_log_div_sq :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq log_div_sq_nonneg
lemma sum_log_div_sq_le :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
  _ = _ := by
    exact integral_log_div_sq
theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [sum_log_div_sq_le]
    ring_nf
    rfl
theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p
theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]
theorem sum_log_prime_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]
theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ sum_log_prime_div_eq_log  hx⟩
noncomputable abbrev γ : ℝ := (∫ t in Set.Ioi 2, E₁Λ t / (t * log t^2)) + 1 - log (log 2)
noncomputable abbrev E₂Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ
lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)
theorem integrable_E₁Λ_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
theorem integrable_E₁p_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field
lemma integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)
lemma intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)
theorem E₂Λ.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂Λ x = E₁Λ x / log x - ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) := by
  unfold E₂Λ
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field : Λ n / (n * log n) = (Λ n / n) / log n)]
  rw [sum_div_log_eq hx]
  rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, Λ n / n) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁Λ t / (t * log t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x / log x + (∫ (x : ℝ) in 2..x, E₁Λ x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁Λ t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁Λ_div_mul_log_sq (by rfl)) (integrable_E₁Λ_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁Λ_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)
theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp
theorem E₂Λ.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂Λ.eq hx, abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≥ - 2 / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2) hx)
            (integrable_E₁Λ_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁Λ_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind
theorem E₂Λ.bound : E₂Λ =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6, 2
    intro x hx
    convert E₂Λ.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]
theorem E₂Λ.bound' : E₂Λ =o[atTop] (fun _ ↦ (1:ℝ)) := E₂Λ.bound.trans_isLittleO inv_log_eq_o_one
theorem log_zeta_eq_sum (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = ∑' n, Λ n / (n^s * log n) := by
  have hsc : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs
  have hep := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) hsc
  set S : ℂ := ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) with hS
  have hcpow : ∀ p : Nat.Primes, (p : ℂ) ^ (-(s : ℂ)) = (((p : ℝ) ^ (-s) : ℝ) : ℂ) := by
    intro p
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf
  set z : Nat.Primes → ℝ := fun p => (p : ℝ) ^ (-s) with hz
  have hz_pos : ∀ p : Nat.Primes, 0 < z p := fun p => by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    positivity
  have hz_lt_one : ∀ p : Nat.Primes, z p < 1 := by
    intro p
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    change (p : ℝ) ^ (-s) < 1
    rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
    right
    exact (Real.one_lt_rpow_iff_of_pos (by positivity)).mpr (Or.inl ⟨hp1, by linarith⟩)
  have hterm : ∀ p : Nat.Primes,
      -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) = ((-Real.log (1 - z p) : ℝ) : ℂ) := by
    intro p
    rw [hcpow p]
    have h1z : (0 : ℝ) < 1 - z p := by have := hz_lt_one p; linarith
    rw [show (1 : ℂ) - ((z p : ℝ) : ℂ) = (((1 - z p : ℝ)) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_log h1z.le]
    push_cast; ring
  set Sr : ℝ := ∑' p : Nat.Primes, -Real.log (1 - z p) with hSr
  have hSeq : S = (Sr : ℂ) := by
    rw [hS, hSr, Complex.ofReal_tsum]
    exact tsum_congr hterm
  have hSim : S.im = 0 := by rw [hSeq]; exact Complex.ofReal_im _
  have hSre : S.re = Sr := by rw [hSeq]; exact Complex.ofReal_re _
  have hlog_zeta : Complex.log (riemannZeta (s : ℂ)) = S := by
    rw [← hep, Complex.log_exp (by rw [hSim]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [hSim]; exact Real.pi_pos.le)]
  have hkey : Real.log (riemannZeta (s : ℂ)).re = Sr := by
    have hζim : (riemannZeta (s : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hs
    have hζeq : riemannZeta (s : ℂ) = ((riemannZeta (s : ℂ)).re : ℂ) := by
      apply Complex.ext <;> simp [hζim]
    have : Real.log (riemannZeta (s : ℂ)).re
        = (Complex.log (riemannZeta (s : ℂ))).re := by
      conv_rhs => rw [hζeq]
      rw [Complex.log_ofReal_re]
    rw [this, hlog_zeta, hSre]
  rw [hkey]
  have habs : ∀ p : Nat.Primes, |z p| < 1 := by
    intro p
    rw [abs_of_pos (hz_pos p)]; exact hz_lt_one p
  have htaylor : ∀ p : Nat.Primes,
      HasSum (fun n : ℕ => (z p) ^ (n + 1) / (n + 1)) (-Real.log (1 - z p)) :=
    fun p => hasSum_pow_div_log_of_abs_lt_one (habs p)
  have hSr_double : Sr = ∑' (p : Nat.Primes) (n : ℕ), (z p) ^ (n + 1) / (n + 1) := by
    rw [hSr]
    exact tsum_congr fun p => ((htaylor p).tsum_eq).symm
  have hsummable_z : Summable z := Nat.Primes.summable_rpow.mpr (by linarith)
  have hsummable_prime : Summable (fun p : Nat.Primes => -Real.log (1 - z p)) := by
    have := Real.summable_log_one_add_of_summable hsummable_z.neg
    convert! this.neg using 1
  have hg_nonneg : ∀ pk : Nat.Primes × ℕ, 0 ≤ (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1) := by
    intro pk; positivity [hz_pos pk.1]
  have hsummable_g : Summable (fun pk : Nat.Primes × ℕ => (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1)) := by
    rw [summable_prod_of_nonneg hg_nonneg]
    refine ⟨fun p => (htaylor p).summable, ?_⟩
    refine hsummable_prime.congr (fun p => ?_)
    exact ((htaylor p).tsum_eq).symm
  have hpoint : ∀ (p : Nat.Primes) (n : ℕ),
      Λ ((p : ℕ) ^ (n + 1)) /
        ((((p : ℕ) ^ (n + 1) : ℕ) : ℝ) ^ s * Real.log (((p : ℕ) ^ (n + 1) : ℕ) : ℝ))
      = (z p) ^ (n + 1) / (n + 1) := by
    intro p n
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero n), vonMangoldt_apply_prime p.prop]
    have hcast : (((p : ℕ) ^ (n + 1) : ℕ) : ℝ) = (p : ℝ) ^ (n + 1) := by push_cast; ring
    rw [hcast, Real.log_pow]
    rw [show (z p) ^ (n + 1) = ((p : ℝ) ^ (n + 1)) ^ (-s) by
      rw [hz]; rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)) (n + 1),
        ← Real.rpow_natCast ((p : ℝ)) (n + 1), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]; ring_nf]
    rw [Real.rpow_neg (by positivity)]
    field_simp
    push_cast
    ring
  set F : ℕ → ℝ := fun n => Λ n / ((n : ℝ) ^ s * Real.log n) with hF
  have hsupp : Function.support F ⊆ {n : ℕ | IsPrimePow n} := by
    intro n hn
    rw [Function.mem_support] at hn
    simp only [Set.mem_ofPred_eq]
    by_contra hpp
    apply hn
    simp only [hF, vonMangoldt_eq_zero_iff.mpr hpp, zero_div]
  have hprod_eq : (∑' pk : Nat.Primes × ℕ, (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1))
      = ∑' m : {n : ℕ // IsPrimePow n}, F m.val := by
    rw [← Equiv.tsum_eq Nat.Primes.prodNatEquiv (fun m : {n : ℕ // IsPrimePow n} => F m.val)]
    apply tsum_congr
    intro pk
    rw [Nat.Primes.coe_prodNatEquiv_apply, hF]
    exact (hpoint pk.1 pk.2).symm
  rw [hSr_double, ← hsummable_g.tsum_prod' (fun p => (htaylor p).summable), hprod_eq]
  exact tsum_subtype_eq_of_support_subset hsupp
section
open MeasureTheory Set
namespace LogZetaInteg
noncomputable def c (d : ℕ) : ℝ := Λ d / (d * Real.log d)
noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x
@[simp] lemma c_zero : c 0 = 0 := by simp [c]
@[simp] lemma c_one : c 1 = 0 := by simp [c, vonMangoldt_apply_one]
lemma c_nonneg (d : ℕ) : 0 ≤ c d := by
  unfold c
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · apply div_nonneg vonMangoldt_nonneg
    have : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
    have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity
lemma summable_log_rpow_div_rpow (a : ℝ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (Real.log n) ^ a / (n:ℝ) ^ s) := by
  have hε : (0:ℝ) < (s - 1) / 2 := by linarith
  refine summable_of_isBigO_nat (g := fun n : ℕ => (n:ℝ) ^ ((s - 1) / 2 - s)) ?_ ?_
  · rw [Real.summable_nat_rpow]; linarith
  · have ho : (fun x : ℝ => (Real.log x) ^ a) =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2)) :=
      (isLittleO_log_rpow_rpow_atTop a hε).isBigO
    have hmul : (fun x : ℝ => (Real.log x) ^ a / x ^ s)
        =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s) := by
      simpa only [div_eq_mul_inv] using ho.mul (isBigO_refl (fun x : ℝ => (x ^ s)⁻¹) atTop)
    have heq : (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s)
        =ᶠ[atTop] (fun x : ℝ => x ^ ((s - 1) / 2 - s)) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
    exact (hmul.trans_eventuallyEq heq).natCast_atTop
lemma summable_vonMangoldt_div_rpow (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => (Λ n : ℝ) / (n:ℝ) ^ s) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg vonMangoldt_nonneg (by positivity)) ?_
    (summable_log_rpow_div_rpow 1 hs)
  intro n
  rw [Real.rpow_one]
  gcongr
  exact vonMangoldt_le_log
lemma summable_c_term (s : ℝ) (hs : 1 < s) :
    Summable (fun d : ℕ => c d * ((d:ℝ) ^ (1 - s) / (s - 1))) := by
  have hs1 : (0:ℝ) < s - 1 := by linarith
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((summable_vonMangoldt_div_rpow s hs).mul_left (1 / (Real.log 2 * (s - 1))))
  ·
    refine mul_nonneg (c_nonneg d) (div_nonneg ?_ hs1.le)
    rcases eq_or_ne (d:ℝ) 0 with hd | hd
    · rw [hd, Real.zero_rpow (by linarith : (1 - s) ≠ 0)]
    · positivity
  ·
    rcases lt_or_ge d 2 with hd | hd
    · have hc : c d = 0 := by interval_cases d <;> simp
      rw [hc, zero_mul]
      exact mul_nonneg (by positivity) (div_nonneg vonMangoldt_nonneg (by positivity))
    · have hd2 : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      have hd0 : (0:ℝ) < (d:ℝ) := by linarith
      have hlogge : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd2
      have hds : (0:ℝ) < (d:ℝ) ^ s := Real.rpow_pos_of_pos hd0 s
      have hkey : c d * ((d:ℝ) ^ (1 - s) / (s - 1)) = Λ d / ((d:ℝ) ^ s * Real.log d * (s - 1)) := by
        unfold c
        rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hd0, Real.rpow_one, Real.rpow_neg hd0.le]
        field_simp
      have hcb : (d:ℝ) ^ s * Real.log 2 * (s - 1) ≤ (d:ℝ) ^ s * Real.log d * (s - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogge hds.le) hs1.le
      rw [hkey, show (1 / (Real.log 2 * (s - 1))) * ((Λ d : ℝ) / (d:ℝ) ^ s)
          = Λ d / ((d:ℝ) ^ s * Real.log 2 * (s - 1)) from by field_simp]
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) hcb
theorem log_zeta_eq_integ_aux (s : ℝ) (hs : 1 < s) :
    Real.log (riemannZeta (s:ℂ)).re =
      (s - 1) * ∫ x in Set.Ioi 1, (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) := by
  rw [Mertens.log_zeta_eq_sum s hs]
  symm
  have hstep1 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s)
        = (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, c d) * x ^ (-s) := by
    intro x hx
    simp only [Mertens.E₂Λ, c]
    ring
  have hstep2 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) = ∑' d : ℕ, f s d x := by
    intro x hx
    rw [hstep1 x hx]
    simp only [f]
    rw [Finset.sum_mul]
    have hx0 : (0:ℝ) ≤ x := by have := hx; simp only [Set.mem_Ioi] at this; linarith
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊) ?_]
    · apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_Ioc] at hd
      have hdx : (d:ℝ) ≤ x := by
        rw [← Nat.le_floor_iff hx0]; exact hd.2
      rw [Set.indicator_of_mem (by simpa using hdx)]
    · intro d hd
      simp only [Finset.mem_Ioc, not_and, not_le] at hd
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · subst hd0; simp
      · have hfloor : ⌊x⌋₊ < d := hd hd0
        have hdx : x < (d:ℝ) := by
          rw [← Nat.floor_lt hx0]; exact hfloor
        rw [Set.indicator_of_notMem (by simpa using not_le.mpr hdx)]
        ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hstep2]
  have hperterm : ∀ d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0; simp [f]
    simp only [f]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator measurableSet_Ici]
    congr 1
    have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd0
    have hdR0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    set A : Set ℝ := Set.Ioi (1:ℝ) ∩ Set.Ici (d:ℝ) with hA
    have hae : A =ᵐ[volume] Set.Ioi (d:ℝ) := by
      have h1 : A =ᵐ[volume] (Set.Ici (1:ℝ) ∩ Set.Ici (d:ℝ) : Set ℝ) :=
        MeasureTheory.ae_eq_set_inter MeasureTheory.Ioi_ae_eq_Ici (ae_eq_refl _)
      rw [Set.Ici_inter_Ici, max_eq_right hdR] at h1
      exact h1.trans MeasureTheory.Ioi_ae_eq_Ici.symm
    rw [MeasureTheory.setIntegral_congr_set hae]
    rw [integral_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) hdR0,
      show (-s + 1 : ℝ) = 1 - s by ring]
    have hs1 : (1 - s) ≠ 0 := by linarith
    have hs2 : (s - 1) ≠ 0 := by linarith
    field_simp
    ring
  have hint : ∀ d : ℕ, MeasureTheory.IntegrableOn (f s d) (Set.Ioi (1:ℝ)) := by
    intro d
    unfold f
    apply MeasureTheory.Integrable.const_mul
    rw [show MeasureTheory.Integrable ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
        (volume.restrict (Set.Ioi (1:ℝ)))
      ↔ MeasureTheory.IntegrableOn ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
          (Set.Ioi (1:ℝ)) volume from Iff.rfl,
      MeasureTheory.integrableOn_indicator_iff measurableSet_Ici]
    apply MeasureTheory.IntegrableOn.mono_set
      (integrableOn_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) (by norm_num : (0:ℝ) < 1/2))
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi] at hx ⊢
    linarith [hx.2]
  have hnorm_int : ∀ d : ℕ,
      ∫ x in Set.Ioi (1:ℝ), ‖f s d x‖ = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rw [← hperterm d]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hfnn : 0 ≤ f s d x := by
      simp only [f]
      apply mul_nonneg (c_nonneg d)
      by_cases hxd : (d:ℝ) ≤ x
      · rw [Set.indicator_of_mem (by simpa using hxd)]
        exact le_of_lt (Real.rpow_pos_of_pos (by linarith) _)
      · rw [Set.indicator_of_notMem (by simpa using hxd)]
    change ‖f s d x‖ = f s d x
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
  have hinterchange : ∫ x in Set.Ioi (1:ℝ), ∑' d : ℕ, f s d x
      = ∑' d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x := by
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm hint ?_).symm
    apply (summable_c_term s hs).congr
    intro d
    exact (hnorm_int d).symm
  rw [hinterchange]
  simp_rw [hperterm]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro d
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0; simp
  · have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    have hsub : (d:ℝ) ^ (1 - s) = (d:ℝ) ^ (-s) * (d:ℝ) := by
      rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hdR, Real.rpow_one]
    have hs1 : s - 1 ≠ 0 := by linarith
    have hneg : (d:ℝ) ^ (-s) = ((d:ℝ) ^ s)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hdR)]
    unfold c
    rw [hsub, hneg]
    field_simp
end LogZetaInteg
end
theorem log_zeta_eq_integ (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = (s - 1) * ∫ x in .Ioi 1, (log (log x) + γ + E₂Λ x) * x^(-s) :=
  LogZetaInteg.log_zeta_eq_integ_aux s hs
theorem mul_integ_log_log_eq (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in .Ioi 1, log (log x) * x^(-s) = - log (s - 1) + deriv Gamma 1 :=
  mul_integ_log_log_eq_aux s hs
theorem mul_integ_gamma_eq (s) (hs : 1 < s) : (s - 1) * ∫ x in .Ioi 1, γ * x^(-s) = γ := by
  rw [MeasureTheory.integral_const_mul γ (· ^ (-s)), @integral_Ioi_rpow_of_lt (-s), one_rpow] <;>
    grind
theorem integrableOn_Ioi_mul_rpow_neg_of_abs_le
    {c B a s : ℝ} (hc : 0 < c) (has : a + 1 < s) {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ x ∈ Set.Ioi c, |f x| ≤ B * x ^ a) :
    MeasureTheory.IntegrableOn (fun x => f x * x ^ (-s)) (Set.Ioi c) := by
  have hg : MeasureTheory.IntegrableOn (fun x => B * x ^ (a - s)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : a - s < -1) hc).const_mul B
  refine MeasureTheory.Integrable.mono' hg
    (hf.mul (measurable_id.pow_const (-s))).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : (0:ℝ) < x := hc.trans hx
  have hxs : (0:ℝ) < x ^ (-s) := Real.rpow_pos_of_pos hxpos _
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos hxs]
  calc |f x| * x ^ (-s) ≤ B * x ^ a * x ^ (-s) :=
        mul_le_mul_of_nonneg_right (hbound x hx) hxs.le
    _ = B * x ^ (a - s) := by rw [mul_assoc, ← Real.rpow_add hxpos, sub_eq_add_neg]
theorem integrableOn_log_log_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => log (log x) * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ) ≤ 2)]
  apply MeasureTheory.IntegrableOn.union
  ·
    have hll : MeasureTheory.IntegrableOn (fun x => log (log x)) (Set.Ioc 1 2) := by
      have h : IntervalIntegrable (log ∘ log) MeasureTheory.volume 1 2 := by
        apply MeromorphicOn.intervalIntegrable_log
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
        exact (analyticAt_log (by linarith [hx.1] : 0 < x)).meromorphicAt
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h
    have hmul : MeasureTheory.IntegrableOn (fun x => x ^ (-s) * log (log x)) (Set.Ioc 1 2) := by
      apply hll.bdd_mul (c := 1)
      · fun_prop
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x) _)]
        calc x ^ (-s) ≤ (1:ℝ) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1.le (by linarith)
          _ = 1 := Real.one_rpow _
    simpa [mul_comm] using hmul
  ·
    set ε := (s - 1) / 2 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := ε) (B := 1 / ε + |log (log 2)|)
      (by norm_num) (by rw [hε]; linarith) (Real.measurable_log.comp Real.measurable_log) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hx1 : (1:ℝ) ≤ x ^ ε := Real.one_le_rpow (by linarith) hεpos.le
    have hlogx : 0 < log x := Real.log_pos (by linarith)
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hmono : log 2 ≤ log x := Real.log_le_log (by norm_num) (by linarith)
    have hub : log (log x) ≤ x ^ ε / ε :=
      calc log (log x) ≤ log x := (Real.log_le_sub_one_of_pos hlogx).trans (by linarith)
        _ ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hεpos
    have hlb : log (log 2) ≤ log (log x) := Real.log_le_log hlog2 hmono
    have hxε : 0 ≤ x ^ ε / ε := by positivity
    calc |log (log x)| ≤ x ^ ε / ε + |log (log 2)| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (log (log 2))],
            by linarith [abs_nonneg (log (log 2))]⟩
      _ ≤ (1 / ε + |log (log 2)|) * x ^ ε := by
          have h2 : |log (log 2)| ≤ |log (log 2)| * x ^ ε := le_mul_of_one_le_right (abs_nonneg _) hx1
          have h1 : x ^ ε / ε = 1 / ε * x ^ ε := by ring
          rw [add_mul]; linarith
theorem integrableOn_γ_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => γ * x ^ (-s)) (Set.Ioi 1) := by
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) one_pos).const_mul γ
theorem integrableOn_E₂Λ_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => E₂Λ x * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num : (1:ℝ) < 2)]
  apply MeasureTheory.IntegrableOn.union
  ·
    have hsub : Set.Ioo (1:ℝ) 2 ⊆ Set.Ioi 1 := fun x hx => hx.1
    have h1 := (integrableOn_γ_mul_rpow s hs).mono_set hsub
    have h2 := (integrableOn_log_log_mul_rpow s hs).mono_set hsub
    have hb : MeasureTheory.IntegrableOn
        (fun x => -(log (log x) * x ^ (-s)) - γ * x ^ (-s)) (Set.Ioo 1 2) :=
      h2.neg.sub h1
    apply hb.congr_fun _ measurableSet_Ioo
    intro x hx
    simp only [Set.mem_Ioo] at hx
    have hfloor : ⌊ x ⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      exact ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
    have hsum : (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / ((d:ℝ) * log d)) = 0 := by rw [hfloor]; norm_num
    change -(log (log x) * x ^ (-s)) - γ * x ^ (-s)
        = (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ) * x ^ (-s)
    rw [hsum]; ring
  ·
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := 0) (B := (log 4 + 6) / log 2)
      (by norm_num) (by linarith) (by fun_prop) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hc : 0 ≤ log 4 + 6 := by positivity
    rw [Real.rpow_zero, mul_one]
    have hb2 : (log 4 + 6) / log x ≤ (log 4 + 6) / log 2 :=
      div_le_div_of_nonneg_left hc hlog2 (Real.log_le_log (by norm_num) (le_of_lt hx))
    exact (E₂Λ.abs_le (le_of_lt hx)).trans hb2
theorem log_zeta_eq (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = - log (s - 1) + deriv Gamma 1 + γ + (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x^(-s) := by
  rw [log_zeta_eq_integ s hs]
  have key : (∫ x in Set.Ioi 1, (log (log x) + γ + E₂Λ x) * x ^ (-s))
      = (∫ x in Set.Ioi 1, log (log x) * x ^ (-s))
        + (∫ x in Set.Ioi 1, γ * x ^ (-s))
        + (∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)) := by
    rw [← MeasureTheory.integral_add (integrableOn_log_log_mul_rpow s hs)
      (integrableOn_γ_mul_rpow s hs)]
    rw [← MeasureTheory.integral_add (f := fun x => log (log x) * x ^ (-s) + γ * x ^ (-s))
      (g := fun x => E₂Λ x * x ^ (-s))
      ((integrableOn_log_log_mul_rpow s hs).add (integrableOn_γ_mul_rpow s hs))
      (integrableOn_E₂Λ_mul_rpow s hs)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    ring
  rw [key, mul_add, mul_add, mul_integ_log_log_eq s hs, mul_integ_gamma_eq s hs]
lemma zeta_pole_mul_re_tendsto_one :
    Filter.Tendsto (fun s : ℝ => (s - 1) * (riemannZeta (s : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  have hofReal :
      Filter.Tendsto (fun s : ℝ => (s : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
        (nhdsWithin (1 : ℂ) ({1} : Set ℂ)ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_compl_singleton_iff.mpr (by
        norm_num
        exact ne_of_gt (Set.mem_Ioi.mp hs))
  have hcomplex :
      Filter.Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta (s : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    riemannZeta_residue_one.comp hofReal
  have hreal :
      Filter.Tendsto
        (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ)).re)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 : ℝ)) :=
    (Complex.continuous_re.tendsto (1 : ℂ)).comp hcomplex
  simpa [Complex.ofReal_sub, Complex.ofReal_mul] using hreal
theorem log_zeta_limit :
    Filter.Tendsto
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hlog :
      Filter.Tendsto
        (fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log 1)) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
      zeta_pole_mul_re_tendsto_one
  have hEq :
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
        =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos : 0 < s - 1 := sub_pos.mpr (Set.mem_Ioi.mp hs)
    have hzpos : 0 < (riemannZeta (s : ℂ)).re :=
      riemannZeta_re_pos_of_one_lt (Set.mem_Ioi.mp hs)
    rw [Real.log_mul hspos.ne' hzpos.ne']
    ring
  simpa using hlog.congr' (hEq.mono fun s hs => hs.symm)
section
open MeasureTheory Set
lemma measurable_E₂Λ : Measurable E₂Λ := by fun_prop
lemma E₂Λ_eq_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    E₂Λ x = - log (log x) - γ := by
  obtain ⟨h1, h2⟩ := hx
  have hf : ⌊x⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
  unfold E₂Λ
  rw [hf]
  simp
lemma abs_E₂Λ_le_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    |E₂Λ x| ≤ |log (x - 1)| + log 2 + |γ| := by
  obtain ⟨hx1, hx2⟩ := hx
  have hloglog : |log (log x)| ≤ |log (x - 1)| + log 2 := by
    have hxpos : (0:ℝ) < x := by linarith
    have hlogx_pos : 0 < log x := Real.log_pos hx1
    have hxm1 : 0 < x - 1 := by linarith
    have hub : log x ≤ x - 1 := by have := Real.log_le_sub_one_of_pos hxpos; linarith
    have hlb2 : (x - 1) / 2 ≤ log x := by
      have h := Real.log_le_sub_one_of_pos (x := 1 / x) (by positivity)
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one] at h
      simp only [zero_sub] at h
      have h12 : (x - 1) / 2 ≤ 1 - 1 / x := by
        rw [← sub_nonneg]
        have e : (1 - 1 / x) - (x - 1) / 2 = (3 * x - 2 - x ^ 2) / (2 * x) := by field_simp; ring
        rw [e]; exact div_nonneg (by nlinarith [hx1, hx2]) (by positivity)
      linarith
    have hupper : log (log x) ≤ log (x - 1) := Real.log_le_log hlogx_pos hub
    have hlower : log (x - 1) - log 2 ≤ log (log x) := by
      have := Real.log_le_log (show (0:ℝ) < (x - 1) / 2 by positivity) hlb2
      rwa [Real.log_div (by linarith) (by norm_num)] at this
    have h2 : (0:ℝ) ≤ log 2 := Real.log_nonneg (by norm_num)
    rw [abs_le]
    exact ⟨by have := neg_abs_le (log (x - 1)); linarith,
          by have := le_abs_self (log (x - 1)); linarith⟩
  rw [E₂Λ_eq_on_Ioo ⟨hx1, hx2⟩]
  have htri : |(- log (log x) - γ)| ≤ |log (log x)| + |γ| := by
    have h := abs_sub (-log (log x)) γ
    rwa [abs_neg] at h
  linarith
lemma abs_E₂Λ_le_const {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log 2 :=
  (E₂Λ.abs_le hx).trans <| div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)
lemma integrableOn_log_sub_one_bound :
    IntegrableOn (fun x => |log (x - 1)| + log 2 + |γ|) (Set.Ioo 1 2) volume := by
  have hlog : IntegrableOn (fun x => |log (x - 1)|) (Set.Ioo 1 2) volume := by
    have h0 : IntervalIntegrable (fun x => log x) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'
    have h1 : IntervalIntegrable (fun x => log (x - 1)) volume (0 + 1) (1 + 1) :=
      h0.comp_sub_right 1
    norm_num at h1
    exact (h1.1.mono_set Set.Ioo_subset_Ioc_self).abs
  have hc : IntegrableOn (fun _ : ℝ => log 2 + |γ|) (Set.Ioo (1 : ℝ) 2) volume :=
    integrableOn_const (measure_Ioo_lt_top).ne (by finiteness)
  have hsum : IntegrableOn (fun x => |log (x - 1)| + (log 2 + |γ|)) (Set.Ioo 1 2) volume :=
    hlog.add hc
  exact hsum.congr_fun (fun x _ => by ring) measurableSet_Ioo
lemma integrableOn_E₂Λ_Ioo {X : ℝ} (_hX : 2 ≤ X) :
    IntegrableOn E₂Λ (Set.Ioo 1 X) volume := by
  have hsub : Set.Ioo (1 : ℝ) X ⊆ Set.Ioo 1 2 ∪ Set.Icc 2 X := by
    intro x hx; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Icc] at *
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2.le⟩
  apply IntegrableOn.mono_set _ hsub
  apply IntegrableOn.union
  · have hg := integrableOn_log_sub_one_bound
    refine Integrable.mono' hg measurable_E₂Λ.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_on_Ioo hx
  · refine Integrable.mono' (g := fun _ => (log 4 + 6) / log 2) ?_
      measurable_E₂Λ.aestronglyMeasurable ?_
    · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by finiteness)
    · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_const hx.1
lemma sub_one_mul_integral_E₂Λ_tendsto :
    Filter.Tendsto (fun s : ℝ => (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨X₀, hX₀⟩ : ∃ X, ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := by
    have := E₂Λ.bound'.def (by positivity : (0:ℝ) < ε / 2)
    simp only [Real.norm_eq_abs, abs_one, mul_one] at this
    rw [Filter.eventually_atTop] at this; exact this
  set X := max X₀ 2 with hXdef
  have hX2 : 2 ≤ X := le_max_right _ _
  have hXge : ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := fun x hx => hX₀ x (le_trans (le_max_left _ _) hx)
  set B := ∫ x in Set.Ioo 1 X, |E₂Λ x| with hBdef
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo (fun x _ => abs_nonneg _)
  refine ⟨min 1 (ε / 2 / (B + 1)), by positivity, ?_⟩
  intro s hs hdist
  simp only [Set.mem_Ioi] at hs
  rw [Real.dist_eq] at hdist
  have hs1 : s - 1 < min 1 (ε / 2 / (B + 1)) := by
    rw [abs_of_pos (by linarith)] at hdist; exact hdist
  have hsm1 : 0 < s - 1 := by linarith
  have hintAbs : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi 1) volume := by
    have h2 : IntegrableOn (fun x => |E₂Λ x * x ^ (-s)|) (Set.Ioi 1) volume :=
      (integrableOn_E₂Λ_mul_rpow s hs).abs
    refine h2.congr_fun ?_ measurableSet_Ioi
    intro x hx; simp only [Set.mem_Ioi] at hx
    change |E₂Λ x * x ^ (-s)| = |E₂Λ x| * x ^ (-s)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hintAbsIoc : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioc 1 X) volume :=
    hintAbs.mono_set Set.Ioc_subset_Ioi_self
  have hintAbsIoiX : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi X) volume :=
    hintAbs.mono_set (Set.Ioi_subset_Ioi (by linarith))
  have hsplit : ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) =
      (∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s)) + ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) := by
    have hu : Set.Ioi (1:ℝ) = Set.Ioc 1 X ∪ Set.Ioi X :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hu, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_left))
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_right))]
  have hp1 : ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ B := by
    rw [hBdef]
    have ha : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioo 1 X) volume := (integrableOn_E₂Λ_Ioo hX2).abs
    have habsIoc : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioc 1 X) volume :=
      ha.congr_set_ae (Ioo_ae_eq_Ioc).symm
    rw [← integral_Ioc_eq_integral_Ioo]
    apply setIntegral_mono_on hintAbsIoc habsIoc measurableSet_Ioc
    intro x hx
    have hx1 : (1:ℝ) ≤ x := by have := hx.1; linarith
    have hle1 : x ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    calc |E₂Λ x| * x ^ (-s) ≤ |E₂Λ x| * 1 := by gcongr
      _ = |E₂Λ x| := mul_one _
  have hp2 : ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ (ε / 2) * (X ^ (1 - s) / (s - 1)) := by
    have hrpow_int : IntegrableOn (fun x : ℝ => x ^ (-s)) (Set.Ioi X) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X)
    have hval : ∫ x in Set.Ioi X, x ^ (-s) = X ^ (1 - s) / (s - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X),
        show -s + 1 = 1 - s by ring, show (1:ℝ) - s = -(s - 1) by ring]
      rw [div_neg, neg_div, neg_neg]
    rw [← hval, ← integral_const_mul]
    apply setIntegral_mono_on hintAbsIoiX (hrpow_int.const_mul (ε / 2)) measurableSet_Ioi
    intro x hx
    have hxpos : (0:ℝ) < x := by simp only [Set.mem_Ioi] at hx; linarith
    have hnn : 0 ≤ x ^ (-s) := Real.rpow_nonneg hxpos.le _
    have hb : |E₂Λ x| ≤ ε / 2 := hXge x (by simp only [Set.mem_Ioi] at hx; linarith)
    gcongr
  have hXpow : X ^ (1 - s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hbound : (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B + ε / 2 := by
    rw [hsplit, mul_add]
    have ht2 : (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ ε / 2 := by
      calc (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s)
          ≤ (s - 1) * ((ε / 2) * (X ^ (1 - s) / (s - 1))) :=
            mul_le_mul_of_nonneg_left hp2 hsm1.le
        _ = (ε / 2) * X ^ (1 - s) := by
              have hne : s - 1 ≠ 0 := by linarith
              field_simp
        _ ≤ (ε / 2) * 1 := by gcongr
        _ = ε / 2 := mul_one _
    have ht1 : (s - 1) * ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B :=
      mul_le_mul_of_nonneg_left hp1 hsm1.le
    linarith
  have habs_le : |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := by
    rw [abs_mul, abs_of_pos hsm1]
    gcongr
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [Set.mem_Ioi] at hx
    change ‖E₂Λ x * x ^ (-s)‖ = |E₂Λ x| * x ^ (-s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  rw [Real.dist_eq, sub_zero]
  have hfin : (s - 1) * B + ε / 2 < ε := by
    have hlt : s - 1 < ε / 2 / (B + 1) := lt_of_lt_of_le hs1 (min_le_right _ _)
    have hBp : 0 < B + 1 := by linarith
    have h1 : (s - 1) * B ≤ (s - 1) * (B + 1) := by nlinarith
    have h2 : (s - 1) * (B + 1) < (ε / 2 / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hlt hBp
    have h3 : (ε / 2 / (B + 1)) * (B + 1) = ε / 2 := by field_simp
    linarith
  calc |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := habs_le
    _ ≤ (s - 1) * B + ε / 2 := hbound
    _ < ε := hfin
end
theorem deriv_gamma_add_γ_eq_zero : deriv Gamma 1 + γ = 0 := by
  have key : ∀ s : ℝ, 1 < s →
      (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s) = deriv Gamma 1 + γ := by
    intro s hs
    have h := log_zeta_eq s hs
    linarith
  have hconst : Filter.Tendsto
      (fun s : ℝ => (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (deriv Gamma 1 + γ)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (key s hs).symm
  have hlim := log_zeta_limit.sub sub_one_mul_integral_E₂Λ_tendsto
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hconst hlim
theorem γ.eq_eulerMascheroni : γ = eulerMascheroniConstant := by
  linarith [Real.eulerMascheroniConstant_eq_neg_deriv, deriv_gamma_add_γ_eq_zero]
noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)
theorem M.le : M ≤ (log 4 + 4) / log 2 + 1 - log (log 2) := calc
    _ ≤ (∫ t in Set.Ioi 2, (log 4 + 4) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.le (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]
theorem M.ge : M ≥ (-2 - E₁) / log 2 + 1 - log (log 2) := calc
    _ ≥ (∫ t in Set.Ioi 2, (-2 - E₁) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.ge (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]
noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M
theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [sum_log_prime_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter, sum_log_prime_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁p_div_mul_log_sq (by rfl)) (integrable_E₁p_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁p_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)
theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2 - E₁) hx)
            (integrable_E₁p_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁p_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind
theorem E₂p.bound : E₂p =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6 + E₁, 2
    intro x hx
    convert E₂p.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]
theorem E₂p.bound' : E₂p =o[atTop] (fun _ ↦ (1:ℝ)) := E₂p.bound.trans_isLittleO inv_log_eq_o_one
lemma HasSum_log_one_sub_one_div_prime {p : ℕ} (hp : p.Prime) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) / (( n + 1) * p ^ (n + 1))) (log (1 - 1 / p)) := by
  convert! Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / p) _|>.neg using 1
  · ext
    rw [div_pow, one_pow, div_div]
    ring
  · ring
  · simp only [one_div, abs_inv, Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt)
lemma E₂Λ_sub_E₂p_tendsto :
    Tendsto (E₂Λ - E₂p) atTop (nhds 0) := by
  exact isLittleO_one_iff ℝ|>.mp <| E₂Λ.bound'.sub E₂p.bound'
noncomputable abbrev M_eq_f (n : ℕ) :=
    if ¬n.Prime then Λ n /(n * log n) else 0
lemma E₂Λ_sub_E₂p_eq (x : ℝ) :
    E₂Λ x - E₂p x = ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n - (γ - M) := by
  calc
  _ = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / (n * log n) - ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p - (γ - M) := by ring
  _ = _ := by
    rw [sum_filter, ← sum_sub_distrib]
    congr
    ext n
    split_ifs with hn
    · rw [vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · ring
lemma M_eq_f.sum_tendsto :
    Tendsto (fun (x : ℝ) ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n) atTop (nhds (γ - M)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  convert E₂Λ_sub_E₂p_tendsto using 1
  ext
  rw [← E₂Λ_sub_E₂p_eq]
  simp
lemma M_eq_f.sum_tendsto' :
    Tendsto (fun (N : ℕ) ↦ ∑ n ∈ range N, M_eq_f n) atTop (nhds (γ - M)) := by
  have : Tendsto (fun (N : ℕ) ↦ (∑ n ∈ Ioc 0 ⌊(N : ℝ)⌋₊, M_eq_f n)) atTop (nhds (γ - M)) := M_eq_f.sum_tendsto.comp tendsto_natCast_atTop_atTop
  simp_rw [Nat.floor_natCast] at this
  apply (this.comp (tendsto_sub_atTop_nat 1)).congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  rw [Nat.range_eq_Icc_zero_sub_one, ← add_sum_Ioc_eq_sum_Icc] <;> grind
lemma M_eq_f.HasSum :
    HasSum M_eq_f (γ - M) := by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) _|>.mpr M_eq_f.sum_tendsto'
  unfold M_eq_f
  split_ifs with hn
  · rfl
  · exact div_nonneg vonMangoldt_nonneg (by positivity)
lemma M_eq_f.sum_primes :
    ∑' (p : Nat.Primes), M_eq_f p = 0 := by
  convert! tsum_zero with p
  grind
lemma tsum_primes_eq_tsum_ite (f : ℕ → ℝ) :
    ∑' (n : Nat.Primes), f n = ∑' (n : ℕ), if n.Prime then f n else 0 := by
  convert! _root_.tsum_subtype Nat.Prime f using 2
  ext
  simp [Set.indicator]
  congr
lemma tsum_M_eq_f_eq_tsum :
    -∑' (n : ℕ), M_eq_f n = ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers M_eq_f.HasSum.summable
    (fun n hn ↦ (by simp_all [vonMangoldt_ne_zero_iff])), M_eq_f.sum_primes, zero_add,
    tsum_primes_eq_tsum_ite (fun p ↦ ∑' (k : ℕ), M_eq_f (p ^ (k + 2))), ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · rw [← HasSum_log_one_sub_one_div_prime hn|>.tsum_eq, HasSum_log_one_sub_one_div_prime hn|>.summable.tsum_eq_zero_add]
    simp only [ite_not, Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_ofNat, CharP.cast_eq_zero,
      zero_add, pow_one, one_mul, Nat.cast_one, one_div]
    trans -∑' (k : ℕ), (1 : ℝ) / ((k + 2) * n ^ (k + 2))
    · congr
      ext k
      have : ¬(Nat.Prime (n ^ (k + 2))) := by exact Nat.Prime.not_prime_pow (by grind)
      simp only [this, ↓reduceIte, one_div, mul_inv_rev]
      rw [vonMangoldt_apply_pow (by grind), vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · rw [← tsum_neg]
      ring_nf
      congr
      ext
      ring_nf
  · ring
theorem M.eq : M = γ + ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [← tsum_M_eq_f_eq_tsum, M_eq_f.HasSum.tsum_eq]
  ring
noncomputable def E₃ (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, log (1 - (1:ℝ) / p) + log (log x) + eulerMascheroniConstant
theorem prod_one_minus_div_prime_eq {x : ℝ} (hx : 1 < x) :
    ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1 : ℝ) / p) =
      exp (-eulerMascheroniConstant) * exp (E₃ x) / log x := by
  have hlog : 0 < log x := log_pos hx
  have hpos : ∀ {p : ℕ}, p.Prime → (0 : ℝ) < 1 - 1 / p := fun {p} hp ↦ by
    have : (2 : ℝ) ≤ p := mod_cast hp.two_le
    grind [one_div_le_one_div_of_le two_pos this]
  rw [E₃, exp_add, exp_add, exp_sum, exp_log hlog, exp_neg,
    prod_congr rfl fun p hp ↦ exp_log (hpos (mem_filter.mp hp).2)]
  field_simp
noncomputable abbrev M_eq_summand (p : ℕ) := if p.Prime then log (1 - 1 / p) + 1 / p else 0
lemma M_eq_summand_bound (n : ℕ) :
    |M_eq_summand n| ≤ 2 / n ^ 2 := by
  unfold M_eq_summand
  split_ifs with h
  · trans 1 / n ^ 2 / (1 - 1 / n)
    · convert abs_log_sub_add_sum_range_le (x := 1 / n) _ 1 using 1
      · rw [add_comm]
        simp
      · rw [abs_of_nonneg (by simp)]
        ring
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast h.one_lt)
    rw [(by ring : (2 : ℝ) / n ^ 2 = 1 / n ^ 2 / (1 / 2))]
    gcongr
    suffices (1 : ℝ) / n ≤ 1 / 2 by linarith
    gcongr
    exact_mod_cast h.two_le
  · rw [abs_zero]
    positivity
lemma M_eq_summable : Summable M_eq_summand := by
  apply Summable.of_abs
  exact Summable.of_nonneg_of_le (by simp) M_eq_summand_bound (Summable.const_div (by simp) _)
lemma tsum_M_eq_summand_eq :
    ∑' (n : ℕ), M_eq_summand n = M - γ := by
  rw [M.eq]
  grind
lemma sum_one_div_sq_le {N : ℝ} (hN : 1 ≤ N) :
    ∑' (n : ℕ), (1 : ℝ) / (n + N) ^ 2 ≤ 2 / N := by
  grw [AntitoneOn.tsum_le_integral (f := (fun t ↦ 1 / (t + N) ^ 2))]
  · have hd : ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ -1 / (t + N)) (1 / (x + N) ^ 2) x := by
      intro t ht
      convert! HasDerivAt.fun_div (d' := (1 : ℝ)) (hasDerivAt_const ..) _ _ using 1
      · ring
      · simpa using hasDerivAt_id' t
      · simp at ht
        linarith
    have lim : Tendsto (fun t ↦ -1 / (t + N)) atTop (nhds 0) := by
      exact (tendsto_atTop_add_const_right atTop N tendsto_id).const_div_atTop _
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ ↦ (by positivity)) lim]
    ring_nf
    rw [mul_two]
    gcongr
    field_simp
    exact hN
  · unfold AntitoneOn
    intro a ha b hb h
    beta_reduce
    simp at ha hb
    gcongr
  · convert! integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1) (by linarith : -N < 0) using 2
    simp
  · exact fun _ _ ↦ (by positivity)
lemma sum_M_eq_summand_le {N : ℕ} (hN : 0 < N) :
    |∑ n ∈ range N, M_eq_summand n - (M - γ)| ≤ 4 / N := by
  rw [← tsum_M_eq_summand_eq, ← M_eq_summable.sum_add_tsum_nat_add N]
  simp only [sub_add_cancel_left, abs_neg]
  rw [← norm_eq_abs]
  have summable := summable_nat_add_iff N|>.mpr M_eq_summable.norm
  apply norm_tsum_le_tsum_norm summable|>.trans
  apply Summable.tsum_le_tsum (fun _ ↦ M_eq_summand_bound _) summable _|>.trans
  · conv => lhs; arg 1; ext; rw [← mul_one_div]
    rw [tsum_mul_left]
    push_cast
    grw [sum_one_div_sq_le (mod_cast hN)]
    ring_nf
    rfl
  · exact (summable_nat_add_iff N|>.mpr (summable_one_div_nat_pow.mpr one_lt_two))|>.const_div _
lemma sum_M_eq_summand_le' {x : ℝ} (hx : 2 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_summand n - (M - γ)| ≤ 4 / x := by
  have := sum_M_eq_summand_le (by grind : 0 < ⌊x⌋₊ + 1)
  rw [Nat.range_eq_Icc_zero_sub_one _ (by grind), ← add_sum_Ioc_eq_sum_Icc (by grind),
    (by simp : M_eq_summand 0 = 0), zero_add] at this
  simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one] at this
  grw [this]
  gcongr
  exact Nat.lt_floor_add_one _|>.le
theorem E₃.abs_le : ∃ C, ∀ x, 2 ≤ x → |E₃ x| ≤ C / log x := by
  unfold E₃
  refine ⟨4 + (log 4 + 6 + E₁), fun x hx ↦ ?_⟩
  calc
  _ = |(∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_summand n - (M - γ)) - E₂p x| := by
    unfold E₂p
    have (n : ℕ) : M_eq_summand n = (if n.Prime then log (1 - 1 / n) else 0) + (if n.Prime then (1 : ℝ) / n else 0) := by
      unfold M_eq_summand
      split_ifs
      · rfl
      · ring
    simp_rw [this]
    rw [sum_filter, sum_filter, sum_add_distrib, γ.eq_eulerMascheroni]
    ring_nf
  _ ≤ _ := by
    grw [abs_sub, E₂p.abs_le hx, sum_M_eq_summand_le' hx]
    have : 4 / x ≤ 4 / log x := by
      gcongr
      · exact log_pos (by linarith)
      · exact log_le_self (by linarith)
    grw [this]
    rw [← add_div]
theorem E₃.bound : E₃ =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [isBigO_iff, norm_eq_abs, eventually_atTop]
    obtain ⟨ C, hC ⟩ := E₃.abs_le
    use C, 2
    convert hC using 3 with x hx
    have : 0 < log x := by apply log_pos; linarith
    have : 0 < 1 / log x := by positivity
    grind [abs_of_pos this]
theorem E₃.bound' : E₃ =o[atTop] (fun _ ↦ (1:ℝ)) := E₃.bound.trans_isLittleO inv_log_eq_o_one
end Mertens


/-- Mertens' third theorem in normalized form: `e^{−γ} / (log w · ∏_{p ≤ w} (1 − 1/p)) → 1`
(the form `ReferenceMertens.normalization_tendsto_one` of openai/math OAI.Erdos970). -/
theorem normalization_tendsto_one :
    Filter.Tendsto (fun w : ℝ => Real.exp (-Real.eulerMascheroniConstant) /
      (Real.log w * ∏ p ∈ Finset.Ioc 0 ⌊w⌋₊ with p.Prime, (1 - (1 : ℝ) / p))) Filter.atTop (nhds 1) := by
  have h := (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₃.bound'
  have hl : Filter.Tendsto (fun w => Real.exp (-Mertens.E₃ w)) Filter.atTop (nhds 1) := by
    have h3 : Filter.Tendsto (fun x => -Mertens.E₃ x) Filter.atTop (nhds 0) := by
      simpa using h.neg
    have h2 := (Real.continuous_exp.tendsto 0).comp h3
    rw [Real.exp_zero] at h2
    exact h2
  apply hl.congr'
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with w hw
  rw [Mertens.prod_one_minus_div_prime_eq hw]
  have hlog := Real.log_pos hw
  rw [Real.exp_neg, Real.exp_neg]
  field_simp

end HilbertDB.MertensThird

namespace PrimorialNormalization

open OMA.S_oeis_a395412 Filter Finset
open scoped Topology

lemma prime_image (k : ℕ) :
    (range (k+1)).image (Nat.nth Nat.Prime) =
      (Ioc 0 (pr (k+1))).filter Nat.Prime := by
  have h : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  rw [pr,Nat.add_sub_cancel]
  ext p
  simp only [mem_image,mem_range,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨(Nat.prime_nth_prime i).pos,h.monotone (Nat.le_of_lt_succ hi)⟩,Nat.prime_nth_prime i⟩
  · rintro ⟨⟨_,hle⟩,hp⟩
    have he := Nat.nth_count hp
    exact ⟨Nat.count Nat.Prime p,Nat.lt_succ_of_le (h.le_iff_le.mp (he.trans_le hle)),he⟩

lemma product_eq (k : ℕ) :
    primorial' (k+1) = ∏ p ∈ Ioc 0 (pr (k+1)) with p.Prime, p := by
  have h : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  rw [← prime_image,prod_image h.injective.injOn]
  rfl

lemma log_product (k : ℕ) :
    Real.log (primorial' (k+1)) = Chebyshev.theta (pr (k+1)) := by
  rw [product_eq,Nat.cast_prod,Real.log_prod,Chebyshev.theta,Nat.floor_natCast]
  intro p hp
  exact_mod_cast (mem_filter.mp hp).2.ne_zero

lemma totient_ratio (k : ℕ) :
    (Nat.totient (primorial' (k+1)) : ℝ) =
      primorial' (k+1) * ∏ p ∈ Ioc 0 (pr (k+1)) with p.Prime, (1 - (1:ℝ)/p) := by
  have hf : (primorial' (k+1)).primeFactors = (Ioc 0 (pr (k+1))).filter Nat.Prime := by
    rw [product_eq]
    exact Nat.primeFactors_prod (fun _ hp => (mem_filter.mp hp).2)
  have h := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors (primorial' (k+1)))
  rw [hf] at h
  simpa only [Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_inv,Rat.cast_one,Rat.cast_natCast,
    one_div] using h

lemma combine
    (hθ : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1))
    (hm : Tendsto (fun w : ℝ => Real.exp (-Real.eulerMascheroniConstant) /
      (Real.log w * ∏ p ∈ Ioc 0 ⌊w⌋₊ with p.Prime, (1 - (1 : ℝ) / p))) atTop (𝓝 1)) :
    OMA.R_oeis_a395412_R1_H2_R1.H3 := by
  have h : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have ht : Tendsto (fun k : ℕ => (pr (k+1):ℝ)) atTop atTop := by
    simpa only [pr,Nat.add_sub_cancel,Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp h.tendsto_atTop
  have hr := ((hm.comp ht).div (hθ.comp ht) one_ne_zero).const_mul
    (Real.exp Real.eulerMascheroniConstant)
  rw [div_one,mul_one] at hr
  refine hr.congr fun k => ?_
  simp only [Pi.div_apply,Function.comp_apply,Nat.floor_natCast,totient_ratio,log_product,Real.exp_neg]
  have hn : primorial' (k+1) ≠ 0 := by
    rw [product_eq]
    exact prod_ne_zero_iff.mpr fun _ hp => (mem_filter.mp hp).2.ne_zero
  have hp : (primorial' (k+1):ℝ) ≠ 0 := by exact_mod_cast hn
  have he := (Real.exp_pos Real.eulerMascheroniConstant).ne'
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

end PrimorialNormalization

theorem OMA.solution : OMA.R_oeis_a395412_R1_H2_R1.H3 :=
  PrimorialNormalization.combine OMA.P_mo_334161.theta_asymptotic
    HilbertDB.MertensThird.normalization_tendsto_one
