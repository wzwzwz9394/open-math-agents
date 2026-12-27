import OMAReductions.R_oeis_a282175_R1_H3_R1
import Mathlib

/-!
Proof of `OMA.R_oeis_a282175_R1_H3_R1.H2`:
1. Prime Number Theorem (adapted from `lefttosolve2/open-math-agents` `proofs/mo-334161.lean`,
   Apache-2.0, credits to @teamwong111 and LTS Wiki),
2. Elementary Mertens First Theorem,
3. Euler-product asymptotics and coprime restriction for GGPY sieve functions `g1`, `g2`, `g3`
   (by @queelius).
-/

namespace OMAPNT

section PrimeNumberTheorem

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/mo-334161.lean#L4-L1549 (via LTS Wiki)
open Filter Topology MeasureTheory Complex Set
open scoped Chebyshev ArithmeticFunction.vonMangoldt Nat.Prime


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

theorem psi_asymptotic :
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/mo-334161.lean#L1550-L1599 (via LTS Wiki)
theorem prime_number_theorem :
    Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ) * Real.log X / X) atTop (𝓝 1) := by
  have htheta : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) := by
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
  have hpi_real : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 1) := by
    have hO := Chebyshev.primeCounting_sub_theta_div_log_isBigO
    have hdiff : Tendsto (fun x : ℝ =>
        ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x) * (Real.log x / x))
        atTop (𝓝 0) := by
      obtain ⟨C, hC⟩ := hO.bound
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop :
        Tendsto (fun x : ℝ => C / Real.log x) atTop (𝓝 0))
      filter_upwards [hC, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hlog : 0 < Real.log x := Real.log_pos hx1
      have hxpos : 0 < x := by linarith
      rw [norm_mul, Real.norm_eq_abs (Real.log x / x), abs_of_pos (div_pos hlog hxpos)]
      rw [Real.norm_eq_abs (x / Real.log x ^ 2), abs_of_pos (div_pos hxpos (sq_pos_of_pos hlog))] at hx
      calc ‖(Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x‖ * (Real.log x / x)
          ≤ (C * (x / Real.log x ^ 2)) * (Real.log x / x) := by gcongr
        _ = C / Real.log x := by field_simp [hxpos.ne', hlog.ne']
    have h := htheta.add hdiff
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
    have hlog : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    have hx : x ≠ 0 := by linarith
    field_simp [hlog, hx]; ring
  have hnat := hpi_real.comp tendsto_natCast_atTop_atTop
  refine hnat.congr (fun X => ?_)
  simp only [Function.comp_apply, Nat.floor_natCast]

end PrimeNumberTheorem

end OMAPNT


namespace OMAA282175H2

open Finset Real Filter ArithmeticFunction
open scoped BigOperators Classical

/-! ### 1. Elementary harmonic and log-power sums -/

lemma log_succ_div_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by push_cast; field_simp
  rw [← Real.log_div (by positivity) hn0.ne', h1]
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (n : ℝ) by positivity)]

lemma inv_le_log_div_pred (n : ℕ) (hn : 2 ≤ n) :
    1 / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have h1 : ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp
  have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - 1 / (n : ℝ) by rw [← h1]; positivity)
  rw [← h1, Real.log_div hnm.ne' hn0.ne'] at hle
  linarith

lemma sum_inv_bounds (N : ℕ) (hN : 1 ≤ N) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ∧
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Icc_self, sum_singleton, Nat.cast_one, div_one, Real.log_one, add_zero]
    constructor
    · have h := log_succ_div_le 1 le_rfl; simp at h; push_cast; linarith
    · linarith
  | succ k hk ih =>
    rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by ext x; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp)]
    constructor
    · have h1 := log_succ_div_le (k + 1) (by omega)
      linarith [ih.1]
    · have h2 := inv_le_log_div_pred (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h2
      linarith [ih.2]

lemma abs_sum_inv_sub_log_le (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) - Real.log (N : ℝ)| ≤ 1 := by
  have hb := sum_inv_bounds N hN
  have hle : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hN) (by push_cast; linarith)
  rw [abs_le]; constructor <;> linarith

lemma sum_log_bounds (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤ ∑ k ∈ Icc 1 N, Real.log (k : ℝ) ∧
    ∑ k ∈ Icc 1 N, Real.log (k : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * Real.log ((N + 1 : ℕ) : ℝ) - (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Icc_self, sum_singleton, Nat.cast_one, Real.log_one, mul_zero, zero_sub]
    constructor
    · linarith
    · have h1 : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      push_cast; linarith
  | succ k hk ih =>
    rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by ext x; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hlow : ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ) - 1 ≤
        Real.log ((k + 1 : ℕ) : ℝ) := by
      have h1 := log_succ_div_le k hk
      have h2 : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
        calc (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))
            ≤ (k : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left h1 hk_pos.le
          _ = 1 := by field_simp
      push_cast at h2 ⊢; linarith
    have hhi : Real.log ((k + 1 : ℕ) : ℝ) ≤
        ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - 1 := by
      have h1 := inv_le_log_div_pred (k + 2) (by omega)
      simp only [show k + 2 - 1 = k + 1 by omega] at h1
      have h2 : 1 ≤ ((k + 2 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
        have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        calc (1 : ℝ) = ((k + 2 : ℕ) : ℝ) * (1 / ((k + 2 : ℕ) : ℝ)) := by field_simp
          _ ≤ ((k + 2 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 hk2.le
      have hlog_mono : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by push_cast; linarith)
      push_cast at h2 hlog_mono ⊢; linarith
    push_cast at hlow hhi ih ⊢
    ring_nf at hlow hhi ih ⊢
    constructor <;> linarith

lemma sum_inv_sq_le (N : ℕ) : ∑ k ∈ Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by ext x; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp)]
      have htel : ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Icc 1 n, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp; norm_num
        | succ m hm ihm =>
          rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp only [mem_Icc, mem_insert]; omega,
            sum_insert (by simp)]
          have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
            have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
            have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
            rw [div_sub_div _ _ hm0.ne' hm1.ne', one_mul, mul_one,
              div_le_div_iff₀ (sq_pos_of_pos hm1) (mul_pos hm0 hm1)]
            push_cast; nlinarith
          linarith
      have h := htel (k + 1) (by omega)
      rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by ext x; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp)] at h
      linarith [one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (k + 1))]

lemma sum_inv_rpow_three_halves_le (N : ℕ) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 3 := by
  have htel : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Icc 1 n, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 3 - 2 / Real.sqrt (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp; norm_num
    | succ m hm ihm =>
      rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp)]
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
      have hsm1 : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1
      have hstep : 1 / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
          2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        have hdiff : Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) =
            1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) := by
          rw [eq_div_iff (by positivity)]
          have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hm1.le
          have h2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm0.le
          push_cast at h1 ⊢
          nlinarith [h1, h2]
        have hsub : 2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) =
            2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) /
              (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
          field_simp
        rw [hsub, hdiff]
        have hle1 : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by push_cast; linarith)
        have hsum_le : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by linarith
        have hprod_le : Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) * (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ≤
            2 * (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
          have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
            Real.mul_self_sqrt hm1.le
          have hmul1 : Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
            nlinarith [hle1, hsq, hsm.le, hsm1.le]
          exact mul_le_mul hmul1 hsum_le (by positivity) hm1.le |>.trans (by ring_nf; rfl)
        rw [mul_one_div, div_div, div_le_div_iff₀ (mul_pos hm1 hsm1) (by positivity)]
        linarith
      linarith
  by_cases hN0 : N = 0
  · subst hN0; simp
  · have h := htel N (by omega)
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg (N : ℝ))]

/-! ### 2. Elementary Mertens First Theorem via `vonMangoldt_sum` -/

lemma sum_log_eq_sum_vonMangoldt_div (N : ℕ) :
    ∑ k ∈ Icc 1 N, Real.log (k : ℝ) = ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) * (Λ d : ℝ) := by
  have h1 : ∀ k ∈ Icc 1 N, Real.log (k : ℝ) = ∑ d ∈ k.divisors, (Λ d : ℝ) := by
    intro k _
    exact (ArithmeticFunction.vonMangoldt_sum (n := k)).symm
  rw [sum_congr rfl h1]
  have h2 : ∑ k ∈ Icc 1 N, ∑ d ∈ k.divisors, (Λ d : ℝ) =
      ∑ d ∈ Icc 1 N, ∑ k ∈ (Icc 1 N).filter (fun k => d ∣ k), (Λ d : ℝ) := by
    have h3 : ∀ k ∈ Icc 1 N, ∑ d ∈ k.divisors, (Λ d : ℝ) =
        ∑ d ∈ Icc 1 N, if d ∣ k then (Λ d : ℝ) else 0 := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hkN : k ≤ N := (mem_Icc.mp hk).2
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext d; simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hd, hk0⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hkN⟩, hd⟩
      · rintro ⟨⟨_, _⟩, hd⟩; exact ⟨hd, by omega⟩
    rw [sum_congr rfl h3, sum_comm]
    apply sum_congr rfl; intro d _; rw [← sum_filter]
  rw [h2]
  apply sum_congr rfl; intro d hd
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  rw [sum_const, nsmul_eq_mul]
  congr 1
  have hcard : ((Icc 1 N).filter (fun k => d ∣ k)).card = N / d := by
    have hbij : ((Icc 1 N).filter (fun k => d ∣ k)) = (Icc 1 (N / d)).image (fun m => d * m) := by
      ext k; simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hk1, hkN⟩, ⟨m, rfl⟩⟩
        refine ⟨m, ⟨?_, ?_⟩, rfl⟩
        · by_contra h0; push Not at h0; have : m = 0 := by omega
          subst this; simp at hk1
        · exact (Nat.le_div_iff_mul_le hd1).mpr (by linarith [mul_comm d m])
      · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hd1 hm1, ?_⟩, dvd_mul_right d m⟩
        have := (Nat.le_div_iff_mul_le hd1).mp hmN; linarith [mul_comm d m]
    rw [hbij, card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hd1 h), Nat.card_Icc]
    simp
  exact_mod_cast hcard

lemma sum_vonMangoldt_not_prime_div_le :
    ∃ C_np > (0 : ℝ), ∀ N : ℕ,
      ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Prime), (Λ d : ℝ) / (d : ℝ) ≤ C_np := by
  obtain ⟨cpsi, hcpsi⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let cP : ℝ := max cpsi 1
  have hcP : 0 < cP := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨4 * cP, by positivity, fun N => ?_⟩
  let a (d : ℕ) : ℝ := if ¬ d.Prime then (Λ d : ℝ) else 0
  let S (k : ℕ) : ℝ := ∑ d ∈ Icc 1 k, a d
  have hS_eq : ∀ k : ℕ, S k = Chebyshev.psi (k : ℝ) - Chebyshev.theta (k : ℝ) := by
    intro k
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    dsimp [S, a]
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext d; simp only [mem_filter, mem_Icc, mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  have hS_le : ∀ k : ℕ, S k ≤ cP * Real.sqrt (k : ℝ) := fun k => by
    rw [hS_eq k]
    exact (hcpsi k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hrew : ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Prime), (Λ d : ℝ) / (d : ℝ) =
      ∑ d ∈ Icc 1 N, a d / (d : ℝ) := by
    rw [sum_filter]; apply sum_congr rfl; intro d _; dsimp [a]; split_ifs <;> simp
  rw [hrew]
  by_cases hN0 : N = 0
  · subst hN0; simp; positivity
  · have habel_all : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ Icc 1 n, a d / (d : ℝ) =
        S n / (n : ℝ) + ∑ k ∈ Icc 1 (n - 1), S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp [S]
      | succ m hm ih =>
        rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp only [mem_Icc, mem_insert]; omega,
          sum_insert (by simp), ih]
        have hSm : S (m + 1) = S m + a (m + 1) := by
          dsimp [S]
          rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp only [mem_Icc, mem_insert]; omega,
            sum_insert (by simp)]; ring
        have hIcc_m : Icc 1 (m + 1 - 1) = insert m (Icc 1 (m - 1)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc_m, sum_insert (by simp; omega), hSm]
        ring
    have habel := habel_all N (by omega)
    rw [habel]
    have h1 : S N / (N : ℝ) ≤ cP := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      have hsq : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
      calc S N / (N : ℝ) ≤ (cP * Real.sqrt (N : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right (hS_le N) (by positivity)
        _ ≤ (cP * (N : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hcP.le) (by positivity)
        _ = cP := by field_simp
    have h2 : ∑ k ∈ Icc 1 (N - 1), S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤ 3 * cP := by
      calc ∑ k ∈ Icc 1 (N - 1), S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))
          ≤ ∑ k ∈ Icc 1 (N - 1), (cP * Real.sqrt (k : ℝ)) * (1 / ((k : ℝ) ^ 2)) := by
            apply sum_le_sum; intro k hk
            have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
            have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
            have hk1r : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            have hdiff_nn : 0 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
              rw [sub_nonneg, div_le_div_iff₀ hk1r hk0]; push_cast; linarith
            have hdiff_le : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / ((k : ℝ) ^ 2) := by
              rw [div_sub_div _ _ hk0.ne' hk1r.ne', one_mul, mul_one,
                div_le_div_iff₀ (mul_pos hk0 hk1r) (sq_pos_of_pos hk0)]
              push_cast; nlinarith
            exact (mul_le_mul_of_nonneg_right (hS_le k) hdiff_nn).trans
              (mul_le_mul_of_nonneg_left hdiff_le (by positivity))
        _ = cP * ∑ k ∈ Icc 1 (N - 1), (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
            rw [mul_sum]; apply sum_congr rfl; intro k hk
            have hk0 : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.mp hk).1
            have hsq := Real.mul_self_sqrt hk0.le
            have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk0).ne'
            field_simp; nlinarith
        _ ≤ cP * 3 := mul_le_mul_of_nonneg_left (sum_inv_rpow_three_halves_le (N - 1)) hcP.le
        _ = 3 * cP := by ring
    linarith

theorem mertens_first :
    ∃ C_M > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      |∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) - Real.log (N : ℝ)| ≤ C_M := by
  obtain ⟨C_np, hC_np, hnp⟩ := sum_vonMangoldt_not_prime_div_le
  refine ⟨C_np + Real.log 4 + 8, by positivity, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog_eq := sum_log_eq_sum_vonMangoldt_div N
  have hlog_bd := sum_log_bounds N hN
  -- Compare N * sum (Lambda d / d) with sum (floor(N/d) * Lambda d)
  have hfloor_ub : ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) * (Λ d : ℝ) ≤
      (N : ℝ) * ∑ d ∈ Icc 1 N, (Λ d : ℝ) / (d : ℝ) := by
    rw [mul_sum]; apply sum_le_sum; intro d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    calc ((N / d : ℕ) : ℝ) * (Λ d : ℝ)
        ≤ ((N : ℝ) / (d : ℝ)) * (Λ d : ℝ) := mul_le_mul_of_nonneg_right Nat.cast_div_le vonMangoldt_nonneg
      _ = (N : ℝ) * ((Λ d : ℝ) / (d : ℝ)) := by ring
  have hfloor_lb : (N : ℝ) * (∑ d ∈ Icc 1 N, (Λ d : ℝ) / (d : ℝ)) - Chebyshev.psi (N : ℝ) ≤
      ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) * (Λ d : ℝ) := by
    have hpsi_eq : Chebyshev.psi (N : ℝ) = ∑ d ∈ Icc 1 N, (Λ d : ℝ) := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
      have h0 : Icc 0 N = insert 0 (Icc 1 N) := by ext x; simp only [mem_Icc, mem_insert]; omega
      rw [h0, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
    rw [hpsi_eq, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum; intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hdiv_ge : (N : ℝ) / (d : ℝ) - 1 ≤ ((N / d : ℕ) : ℝ) := by
      have hlt := Nat.lt_div_mul_add hd1 (a := N)
      have hr : (N : ℝ) < ((N / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hd0]; linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv_ge (vonMangoldt_nonneg (n := d))
    linarith [show (N : ℝ) * ((Λ d : ℝ) / (d : ℝ)) - (Λ d : ℝ) = ((N : ℝ) / (d : ℝ) - 1) * (Λ d : ℝ) by ring]
  have hpsi_bd : Chebyshev.psi (N : ℝ) ≤ (Real.log 4 + 4) * (N : ℝ) :=
    Chebyshev.psi_le_const_mul_self hNpos.le
  -- Deduce |sum_{d <= N} Lambda d / d - log N| <= log 4 + 7
  have hlam_lb : Real.log (N : ℝ) - 1 ≤ ∑ d ∈ Icc 1 N, (Λ d : ℝ) / (d : ℝ) := by
    have h1 : (N : ℝ) * (Real.log (N : ℝ) - 1) ≤ (N : ℝ) * ∑ d ∈ Icc 1 N, (Λ d : ℝ) / (d : ℝ) := by
      linarith [hlog_bd.1, hlog_eq, hfloor_ub]
    exact le_of_mul_le_mul_left h1 hNpos
  have hlam_ub : ∑ d ∈ Icc 1 N, (Λ d : ℝ) / (d : ℝ) ≤ Real.log (N : ℝ) + (Real.log 4 + 7) := by
    have hN1_log : ((N + 1 : ℕ) : ℝ) * Real.log ((N + 1 : ℕ) : ℝ) - (N : ℝ) ≤
        (N : ℝ) * Real.log (N : ℝ) + 2 * (N : ℝ) := by
      have h1 := log_succ_div_le N hN
      have h2 : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) + 1 := by
        have : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) hNpos.le
        linarith
      have h3 : Real.log (N : ℝ) ≤ (N : ℝ) := by linarith [Real.log_le_sub_one_of_pos hNpos]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hN1_eq : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
      rw [hN1_eq] at h2 ⊢
      nlinarith [h2, h3, hN1]
    have h1 : (N : ℝ) * ∑ d ∈ Icc 1 N, (Λ d : ℝ) / (d : ℝ) ≤
        (N : ℝ) * (Real.log (N : ℝ) + (Real.log 4 + 7)) := by
      nlinarith [hlog_bd.2, hlog_eq, hfloor_lb, hpsi_bd, hN1_log]
    exact le_of_mul_le_mul_left h1 hNpos
  -- Split sum_{d <= N} Lambda d / d into primes + non-primes
  have hsplit : ∑ d ∈ Icc 1 N, (Λ d : ℝ) / (d : ℝ) =
      (∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) +
      (∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Prime), (Λ d : ℝ) / (d : ℝ)) := by
    rw [← sum_filter_add_sum_filter_not (Icc 1 N) Nat.Prime (fun d => (Λ d : ℝ) / (d : ℝ))]
    congr 1
    apply sum_congr rfl; intro p hp
    rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
  have hnp_nn : 0 ≤ ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Prime), (Λ d : ℝ) / (d : ℝ) :=
    sum_nonneg fun d _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hnp_ub := hnp N
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; constructor <;> linarith

/-! ### 3. Elementary `kappa = 1, 2, 3` log-power and divisor-sum asymptotics -/

lemma sum_log_div_bounds (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, Real.log (n : ℝ) / (n : ℝ) - (Real.log (N : ℝ)) ^ 2 / 2| ≤ 4 := by
  have hstep_ub : ∀ k : ℕ, 1 ≤ k →
      (Real.log ((k + 1 : ℕ) : ℝ)) ^ 2 / 2 - (Real.log (k : ℝ)) ^ 2 / 2 ≤
        Real.log (k : ℝ) / (k : ℝ) + 1 / ((k : ℝ) ^ 2) := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hd := log_succ_div_le k hk
    have hd_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) :=
      sub_nonneg.mpr (Real.log_le_log hk0 (by push_cast; linarith))
    have hfact : (Real.log ((k + 1 : ℕ) : ℝ)) ^ 2 / 2 - (Real.log (k : ℝ)) ^ 2 / 2 =
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * Real.log (k : ℝ) +
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ^ 2 / 2 := by ring
    rw [hfact]
    have h1 : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * Real.log (k : ℝ) ≤ Real.log (k : ℝ) / (k : ℝ) := by
      calc _ ≤ (1 / (k : ℝ)) * Real.log (k : ℝ) :=
            mul_le_mul_of_nonneg_right hd (Real.log_nonneg (by exact_mod_cast hk))
        _ = Real.log (k : ℝ) / (k : ℝ) := by ring
    have h2 : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ^ 2 / 2 ≤ 1 / ((k : ℝ) ^ 2) := by
      have hs : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ^ 2 ≤ (1 / (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hd_nn hd 2
      have hnn : (0 : ℝ) ≤ 1 / ((k : ℝ) ^ 2) := by positivity
      rw [div_pow, one_pow] at hs; linarith
    linarith
  have hstep_lb : ∀ k : ℕ, 2 ≤ k →
      Real.log (k : ℝ) / (k : ℝ) ≤
        (Real.log (k : ℝ)) ^ 2 / 2 - (Real.log ((k - 1 : ℕ) : ℝ)) ^ 2 / 2 + 2 / ((k : ℝ) ^ 2) := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hkm0 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hd := inv_le_log_div_pred k hk
    have hd_ub := log_succ_div_le (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hd_ub
    have hd_nn : 0 ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) :=
      sub_nonneg.mpr (Real.log_le_log hkm0 (by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; linarith))
    have hfact : (Real.log (k : ℝ)) ^ 2 / 2 - (Real.log ((k - 1 : ℕ) : ℝ)) ^ 2 / 2 =
        (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) * Real.log (k : ℝ) -
        (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) ^ 2 / 2 := by ring
    rw [hfact]
    have h1 : Real.log (k : ℝ) / (k : ℝ) ≤ (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) * Real.log (k : ℝ) := by
      calc Real.log (k : ℝ) / (k : ℝ) = (1 / (k : ℝ)) * Real.log (k : ℝ) := by ring
        _ ≤ (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) * Real.log (k : ℝ) :=
            mul_le_mul_of_nonneg_right hd (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k)))
    have h2 : (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) ^ 2 / 2 ≤ 2 / ((k : ℝ) ^ 2) := by
      have hkm_ge : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have hle2 : Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) ≤ 2 / (k : ℝ) := by
        calc _ ≤ 1 / ((k - 1 : ℕ) : ℝ) := hd_ub
          _ ≤ 1 / ((k : ℝ) / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hkm_ge
          _ = 2 / (k : ℝ) := by ring
      have hs : (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) ^ 2 ≤ (2 / (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hd_nn hle2 2
      have h4 : (2 / (k : ℝ)) ^ 2 / 2 = 2 / ((k : ℝ) ^ 2) := by ring
      linarith
    linarith
  have htel_ub : (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 / 2 ≤
      ∑ k ∈ Icc 1 N, Real.log (k : ℝ) / (k : ℝ) + ∑ k ∈ Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) := by
    induction N, hN using Nat.le_induction with
    | base =>
      simp only [Icc_self, sum_singleton, Nat.cast_one, Real.log_one, zero_div, one_pow, div_one, zero_add]
      have h := hstep_ub 1 le_rfl
      simp only [Nat.cast_one, Real.log_one, zero_pow two_ne_zero, zero_div, sub_zero, one_pow, div_one, zero_add] at h
      exact h
    | succ m hm ih =>
      rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp), sum_insert (by simp)]
      linarith [hstep_ub (m + 1) (by omega)]
  have htel_lb_all : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Icc 1 n, Real.log (k : ℝ) / (k : ℝ) ≤
      (Real.log (n : ℝ)) ^ 2 / 2 + 2 * ∑ k ∈ Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 2) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp), sum_insert (by simp)]
      have h := hstep_lb (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h
      have hmul2 : 2 * ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2)) = 2 / (((m + 1 : ℕ) : ℝ) ^ 2) := by ring
      linarith [ih, h, hmul2]
  have htel_lb := htel_lb_all N hN
  have hlog_mono : (Real.log (N : ℝ)) ^ 2 / 2 ≤ (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 / 2 := by
    have h1 : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hN) (by push_cast; linarith)
    have h2 : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hN)) h1 2
    linarith
  have hsq2 := sum_inv_sq_le N
  rw [abs_le]; constructor <;> linarith


/-! ### 6. Elementary `kappa = 2, 3` log-power and divisor sums -/

lemma sum_log_sq_div_bounds (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) - (Real.log (N : ℝ)) ^ 3 / 3| ≤ 24 := by
  have hlog_le_sqrt : ∀ k : ℕ, 1 ≤ k → Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hsq : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk0
    have h1 := Real.log_le_sub_one_of_pos hsq
    have h2 : Real.log (Real.sqrt (k : ℝ)) = Real.log (k : ℝ) / 2 := by
      rw [Real.log_sqrt hk0.le]
    linarith
  have hstep_ub : ∀ k : ℕ, 1 ≤ k →
      (Real.log ((k + 1 : ℕ) : ℝ)) ^ 3 / 3 - (Real.log (k : ℝ)) ^ 3 / 3 ≤
        (Real.log (k : ℝ)) ^ 2 / (k : ℝ) + 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) + 1 / ((k : ℝ) ^ 2) := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
    have hd := log_succ_div_le k hk
    have hd_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) :=
      sub_nonneg.mpr (Real.log_le_log hk0 (by push_cast; linarith))
    set d := Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)
    have hfact : (Real.log ((k + 1 : ℕ) : ℝ)) ^ 3 / 3 - (Real.log (k : ℝ)) ^ 3 / 3 =
        d * (Real.log (k : ℝ)) ^ 2 + d ^ 2 * Real.log (k : ℝ) + d ^ 3 / 3 := by dsimp [d]; ring
    rw [hfact]
    have h1 : d * (Real.log (k : ℝ)) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 / (k : ℝ) := by
      calc d * (Real.log (k : ℝ)) ^ 2 ≤ (1 / (k : ℝ)) * (Real.log (k : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hd (sq_nonneg _)
        _ = (Real.log (k : ℝ)) ^ 2 / (k : ℝ) := by ring
    have h2 : d ^ 2 * Real.log (k : ℝ) ≤ 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      have hd2 : d ^ 2 ≤ 1 / ((k : ℝ) ^ 2) := by
        simpa [div_pow, one_pow] using pow_le_pow_left₀ hd_nn hd 2
      have hsq := Real.mul_self_sqrt hk0.le
      calc d ^ 2 * Real.log (k : ℝ) ≤ (1 / ((k : ℝ) ^ 2)) * (2 * Real.sqrt (k : ℝ)) :=
            mul_le_mul hd2 (hlog_le_sqrt k hk) hlog_nn (by positivity)
        _ = 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
            have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk0).ne'
            field_simp; nlinarith
    have h3 : d ^ 3 / 3 ≤ 1 / ((k : ℝ) ^ 2) := by
      have hd1 : d ≤ 1 := hd.trans (div_le_one_of_le₀ (by exact_mod_cast hk) hk0.le)
      have hd2 : d ^ 2 ≤ 1 / ((k : ℝ) ^ 2) := by
        simpa [div_pow, one_pow] using pow_le_pow_left₀ hd_nn hd 2
      have hd3 : d ^ 3 ≤ d ^ 2 := by nlinarith
      have hnn : (0 : ℝ) ≤ 1 / ((k : ℝ) ^ 2) := by positivity
      linarith
    linarith
  have hstep_lb : ∀ k : ℕ, 2 ≤ k →
      (Real.log (k : ℝ)) ^ 2 / (k : ℝ) ≤
        (Real.log (k : ℝ)) ^ 3 / 3 - (Real.log ((k - 1 : ℕ) : ℝ)) ^ 3 / 3 +
          8 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hkm0 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have hd := inv_le_log_div_pred k hk
    have hd_ub := log_succ_div_le (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hd_ub
    set d := Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)
    have hd_nn : 0 ≤ d :=
      sub_nonneg.mpr (Real.log_le_log hkm0 (by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; linarith))
    have hfact : (Real.log (k : ℝ)) ^ 3 / 3 - (Real.log ((k - 1 : ℕ) : ℝ)) ^ 3 / 3 =
        d * (Real.log (k : ℝ)) ^ 2 - d ^ 2 * Real.log (k : ℝ) + d ^ 3 / 3 := by dsimp [d]; ring
    rw [hfact]
    have h1 : (Real.log (k : ℝ)) ^ 2 / (k : ℝ) ≤ d * (Real.log (k : ℝ)) ^ 2 := by
      calc (Real.log (k : ℝ)) ^ 2 / (k : ℝ) = (1 / (k : ℝ)) * (Real.log (k : ℝ)) ^ 2 := by ring
        _ ≤ d * (Real.log (k : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    have h2 : d ^ 2 * Real.log (k : ℝ) ≤ 8 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      have hkm_ge : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have hle2 : d ≤ 2 / (k : ℝ) := by
        calc d ≤ 1 / ((k - 1 : ℕ) : ℝ) := hd_ub
          _ ≤ 1 / ((k : ℝ) / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hkm_ge
          _ = 2 / (k : ℝ) := by ring
      have hd2 : d ^ 2 ≤ 4 / ((k : ℝ) ^ 2) := by
        have hs := pow_le_pow_left₀ hd_nn hle2 2
        have : (2 / (k : ℝ)) ^ 2 = 4 / ((k : ℝ) ^ 2) := by ring
        linarith
      have hsq := Real.mul_self_sqrt hk0.le
      calc d ^ 2 * Real.log (k : ℝ) ≤ (4 / ((k : ℝ) ^ 2)) * (2 * Real.sqrt (k : ℝ)) :=
            mul_le_mul hd2 (hlog_le_sqrt k (by omega)) hlog_nn (by positivity)
        _ = 8 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
            have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk0).ne'
            field_simp; nlinarith
    have h3 : 0 ≤ d ^ 3 / 3 := by positivity
    linarith
  have htel_ub : (Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 / 3 ≤
      ∑ k ∈ Icc 1 N, (Real.log (k : ℝ)) ^ 2 / (k : ℝ) +
      2 * ∑ k ∈ Icc 1 N, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) +
      ∑ k ∈ Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) := by
    induction N, hN using Nat.le_induction with
    | base =>
      simp only [Icc_self, sum_singleton, Nat.cast_one, Real.log_one, zero_pow two_ne_zero, zero_div,
        Real.sqrt_one, mul_one, div_one, one_pow]
      have h := hstep_ub 1 le_rfl
      simp only [Nat.cast_one, Real.log_one, zero_pow two_ne_zero, zero_pow (by norm_num : 3 ≠ 0),
        zero_div, sub_zero, Real.sqrt_one, mul_one, div_one, one_pow] at h
      linarith
    | succ m hm ih =>
      rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp), sum_insert (by simp), sum_insert (by simp)]
      have h := hstep_ub (m + 1) (by omega)
      have hmul2 : 2 * ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ))) =
          2 / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by ring
      linarith [ih, h, hmul2]
  have htel_lb_all : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Icc 1 n, (Real.log (k : ℝ)) ^ 2 / (k : ℝ) ≤
      (Real.log (n : ℝ)) ^ 3 / 3 +
      8 * ∑ k ∈ Icc 1 n, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp), sum_insert (by simp)]
      have h := hstep_lb (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h
      have hmul8 : 8 * ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ))) =
          8 / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by ring
      linarith [ih, h, hmul8]
  have htel_lb := htel_lb_all N hN
  have hlog_mono : (Real.log (N : ℝ)) ^ 3 / 3 ≤ (Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 / 3 := by
    have h1 : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hN) (by push_cast; linarith)
    have h2 : (Real.log (N : ℝ)) ^ 3 ≤ (Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hN)) h1 3
    linarith
  have h32 := sum_inv_rpow_three_halves_le N
  have h2 := sum_inv_sq_le N
  rw [abs_le]; constructor <;> linarith

lemma sum_Icc_mul_swap (f g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d * g (n / d) =
      ∑ a ∈ Icc 1 N, f a * ∑ b ∈ Icc 1 (N / a), g b := by
  have hrew : ∀ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d * g (n / d) =
      ∑ a ∈ Icc 1 N, if a ∣ n then f a * g (n / a) else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hnN : n ≤ N := (mem_Icc.mp hn).2
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext a; simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨ha, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos ha (by omega), (Nat.le_of_dvd (by omega) ha).trans hnN⟩, ha⟩
    · rintro ⟨⟨_, _⟩, ha⟩; exact ⟨ha, by omega⟩
  rw [sum_congr rfl hrew, sum_comm]
  apply sum_congr rfl; intro a ha
  have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
  rw [← sum_filter, mul_sum]
  refine sum_bij (fun n _ => n / a) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    obtain ⟨⟨hn1, hnN⟩, ⟨b, rfl⟩⟩ := hn
    rw [Nat.mul_div_cancel_left b ha1]
    refine ⟨?_, (Nat.le_div_iff_mul_le ha1).mpr (by linarith [mul_comm a b])⟩
    by_contra h0; push Not at h0; have : b = 0 := by omega
    subst this; simp at hn1
  · intro n1 hn1 n2 hn2 h
    simp only [mem_filter] at hn1 hn2
    have h1 := Nat.mul_div_cancel' hn1.2
    have h2 := Nat.mul_div_cancel' hn2.2
    rw [← h1, ← h2, h]
  · intro b hb
    simp only [mem_Icc] at hb
    refine ⟨a * b, ?_, Nat.mul_div_cancel_left b ha1⟩
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨Nat.mul_pos ha1 hb.1, by have := (Nat.le_div_iff_mul_le ha1).mp hb.2; linarith [mul_comm a b]⟩, dvd_mul_right a b⟩
  · intro _ _; rfl

lemma tau2_sum_div (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) / (n : ℝ) - (Real.log (N : ℝ)) ^ 2 / 2| ≤
      7 * (1 + Real.log (N : ℝ)) := by
  have hrew : ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) / (n : ℝ) =
      ∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) * ∑ b ∈ Icc 1 (N / a), (1 : ℝ) / (b : ℝ) := by
    rw [← sum_Icc_mul_swap]
    apply sum_congr rfl; intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by have := (mem_Icc.mp hn).1; omega : n ≠ 0)
    have hterm : ∀ d ∈ n.divisors, (1 : ℝ) / (d : ℝ) * ((1 : ℝ) / ((n / d : ℕ) : ℝ)) = 1 / (n : ℝ) := by
      intro d hd
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
      rw [one_div_mul_one_div, hmul]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one_div]
  rw [hrew]
  have hdiff : |∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) *
      ((∑ b ∈ Icc 1 (N / a), (1 : ℝ) / (b : ℝ)) - (Real.log (N : ℝ) - Real.log (a : ℝ)))| ≤
      2 * (1 + Real.log (N : ℝ)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ a ∈ Icc 1 N, |((1 : ℝ) / (a : ℝ)) *
        ((∑ b ∈ Icc 1 (N / a), (1 : ℝ) / (b : ℝ)) - (Real.log (N : ℝ) - Real.log (a : ℝ)))| ≤
        ∑ a ∈ Icc 1 N, 2 * ((1 : ℝ) / (a : ℝ)) := by
      apply sum_le_sum; intro a ha
      have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
      have haN : a ≤ N := (mem_Icc.mp ha).2
      have hq1 : 1 ≤ N / a := Nat.div_pos haN ha1
      have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hq0 : (0 : ℝ) < ((N / a : ℕ) : ℝ) := by exact_mod_cast hq1
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (a : ℝ))]
      have hbd1 := abs_sum_inv_sub_log_le (N / a) hq1
      have hbd2 : |Real.log ((N / a : ℕ) : ℝ) - (Real.log (N : ℝ) - Real.log (a : ℝ))| ≤ 1 := by
        rw [← Real.log_div hN0.ne' ha0.ne']
        have hle1 : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := Nat.cast_div_le
        have hlt2 : (N : ℝ) / (a : ℝ) ≤ 2 * ((N / a : ℕ) : ℝ) := by
          have hlt := Nat.lt_div_mul_add ha1 (a := N)
          have hr : (N : ℝ) < ((N / a : ℕ) : ℝ) * (a : ℝ) + (a : ℝ) := by exact_mod_cast hlt
          have hq1r : (1 : ℝ) ≤ ((N / a : ℕ) : ℝ) := by exact_mod_cast hq1
          rw [div_le_iff₀ ha0]; nlinarith
        have hlog1 : Real.log ((N / a : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / (a : ℝ)) :=
          Real.log_le_log hq0 hle1
        have hlog2 : Real.log ((N : ℝ) / (a : ℝ)) ≤ Real.log ((N / a : ℕ) : ℝ) + Real.log 2 := by
          rw [← Real.log_mul hq0.ne' (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
          exact Real.log_le_log (by positivity) hlt2
        have hlog2_1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [abs_le]; constructor <;> linarith
      have htri : |(∑ b ∈ Icc 1 (N / a), (1 : ℝ) / (b : ℝ)) - (Real.log (N : ℝ) - Real.log (a : ℝ))| ≤ 2 := by
        calc _ = |((∑ b ∈ Icc 1 (N / a), (1 : ℝ) / (b : ℝ)) - Real.log ((N / a : ℕ) : ℝ)) +
            (Real.log ((N / a : ℕ) : ℝ) - (Real.log (N : ℝ) - Real.log (a : ℝ)))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
          _ ≤ 1 + 1 := add_le_add hbd1 hbd2
          _ = 2 := by norm_num
      calc (1 : ℝ) / (a : ℝ) * _ ≤ (1 : ℝ) / (a : ℝ) * 2 := mul_le_mul_of_nonneg_left htri (by positivity)
        _ = 2 * ((1 : ℝ) / (a : ℝ)) := by ring
    calc _ ≤ ∑ a ∈ Icc 1 N, 2 * ((1 : ℝ) / (a : ℝ)) := hle
      _ = 2 * ∑ a ∈ Icc 1 N, (1 : ℝ) / (a : ℝ) := (mul_sum _ _ _).symm
      _ ≤ 2 * (1 + Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_bounds N hN).2 (by norm_num)
  have hmain : ∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) * (Real.log (N : ℝ) - Real.log (a : ℝ)) =
      Real.log (N : ℝ) * (∑ a ∈ Icc 1 N, (1 : ℝ) / (a : ℝ)) -
      ∑ a ∈ Icc 1 N, Real.log (a : ℝ) / (a : ℝ) := by
    simp only [mul_sub, sum_sub_distrib, ← mul_sum]
    congr 1
    · rw [mul_sum]; apply sum_congr rfl; intro a _; ring
    · apply sum_congr rfl; intro a _; ring
  have hinv := abs_sum_inv_sub_log_le N hN
  have hlogd := sum_log_div_bounds N hN
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hsplit : (∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) * ∑ b ∈ Icc 1 (N / a), (1 : ℝ) / (b : ℝ)) -
      (Real.log (N : ℝ)) ^ 2 / 2 =
      (∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) *
        ((∑ b ∈ Icc 1 (N / a), (1 : ℝ) / (b : ℝ)) - (Real.log (N : ℝ) - Real.log (a : ℝ)))) +
      Real.log (N : ℝ) * ((∑ a ∈ Icc 1 N, (1 : ℝ) / (a : ℝ)) - Real.log (N : ℝ)) -
      ((∑ a ∈ Icc 1 N, Real.log (a : ℝ) / (a : ℝ)) - (Real.log (N : ℝ)) ^ 2 / 2) := by
    have h0 : ∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) *
        ((∑ b ∈ Icc 1 (N / a), (1 : ℝ) / (b : ℝ)) - (Real.log (N : ℝ) - Real.log (a : ℝ))) =
        (∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) * ∑ b ∈ Icc 1 (N / a), (1 : ℝ) / (b : ℝ)) -
        ∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) * (Real.log (N : ℝ) - Real.log (a : ℝ)) := by
      simp only [mul_sub, sum_sub_distrib]
    rw [h0, hmain]; ring
  rw [hsplit]
  have htri1 := abs_sub ((∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) *
      ((∑ b ∈ Icc 1 (N / a), (1 : ℝ) / (b : ℝ)) - (Real.log (N : ℝ) - Real.log (a : ℝ)))) +
      Real.log (N : ℝ) * ((∑ a ∈ Icc 1 N, (1 : ℝ) / (a : ℝ)) - Real.log (N : ℝ)))
      ((∑ a ∈ Icc 1 N, Real.log (a : ℝ) / (a : ℝ)) - (Real.log (N : ℝ)) ^ 2 / 2)
  have htri2 := abs_add_le (∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) *
      ((∑ b ∈ Icc 1 (N / a), (1 : ℝ) / (b : ℝ)) - (Real.log (N : ℝ) - Real.log (a : ℝ))))
      (Real.log (N : ℝ) * ((∑ a ∈ Icc 1 N, (1 : ℝ) / (a : ℝ)) - Real.log (N : ℝ)))
  have hm : |Real.log (N : ℝ) * ((∑ a ∈ Icc 1 N, (1 : ℝ) / (a : ℝ)) - Real.log (N : ℝ))| ≤ Real.log (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hlog_nn]
    calc Real.log (N : ℝ) * _ ≤ Real.log (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hinv hlog_nn
      _ = Real.log (N : ℝ) := mul_one _
  linarith

def tau3 (n : ℕ) : ℕ := ∑ d ∈ n.divisors, (n / d).divisors.card

lemma tau3_sum_div (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, (tau3 n : ℝ) / (n : ℝ) - (Real.log (N : ℝ)) ^ 3 / 6| ≤
      26 * (1 + Real.log (N : ℝ)) ^ 2 := by
  have hrew : ∑ n ∈ Icc 1 N, (tau3 n : ℝ) / (n : ℝ) =
      ∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) * ∑ b ∈ Icc 1 (N / a), (b.divisors.card : ℝ) / (b : ℝ) := by
    rw [← sum_Icc_mul_swap]
    apply sum_congr rfl; intro n hn
    unfold tau3
    rw [Nat.cast_sum, sum_div]
    apply sum_congr rfl; intro d hd
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
    rw [← hmul]; ring
  rw [hrew]
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hdiff : |∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) *
      ((∑ b ∈ Icc 1 (N / a), (b.divisors.card : ℝ) / (b : ℝ)) - (Real.log (N : ℝ) - Real.log (a : ℝ)) ^ 2 / 2)| ≤
      9 * (1 + Real.log (N : ℝ)) ^ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ a ∈ Icc 1 N, |((1 : ℝ) / (a : ℝ)) *
        ((∑ b ∈ Icc 1 (N / a), (b.divisors.card : ℝ) / (b : ℝ)) - (Real.log (N : ℝ) - Real.log (a : ℝ)) ^ 2 / 2)| ≤
        ∑ a ∈ Icc 1 N, (9 * (1 + Real.log (N : ℝ))) * ((1 : ℝ) / (a : ℝ)) := by
      apply sum_le_sum; intro a ha
      have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
      have haN : a ≤ N := (mem_Icc.mp ha).2
      have hq1 : 1 ≤ N / a := Nat.div_pos haN ha1
      have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hq0 : (0 : ℝ) < ((N / a : ℕ) : ℝ) := by exact_mod_cast hq1
      have hlogq_le : Real.log ((N / a : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log hq0 (by exact_mod_cast Nat.div_le_self N a)
      have hlogq_nn : 0 ≤ Real.log ((N / a : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
      have hloga_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha1)
      have hlogdiff_nn : 0 ≤ Real.log (N : ℝ) - Real.log (a : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log ha0 (by exact_mod_cast haN))
      have hbd1 : |(∑ b ∈ Icc 1 (N / a), (b.divisors.card : ℝ) / (b : ℝ)) - (Real.log ((N / a : ℕ) : ℝ)) ^ 2 / 2| ≤
          7 * (1 + Real.log (N : ℝ)) :=
        (tau2_sum_div (N / a) hq1).trans (by linarith)
      have hbd2 : |Real.log ((N / a : ℕ) : ℝ) - (Real.log (N : ℝ) - Real.log (a : ℝ))| ≤ 1 := by
        rw [← Real.log_div hN0.ne' ha0.ne']
        have hle1 : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := Nat.cast_div_le
        have hlt2 : (N : ℝ) / (a : ℝ) ≤ 2 * ((N / a : ℕ) : ℝ) := by
          have hlt := Nat.lt_div_mul_add ha1 (a := N)
          have hr : (N : ℝ) < ((N / a : ℕ) : ℝ) * (a : ℝ) + (a : ℝ) := by exact_mod_cast hlt
          have hq1r : (1 : ℝ) ≤ ((N / a : ℕ) : ℝ) := by exact_mod_cast hq1
          rw [div_le_iff₀ ha0]; nlinarith
        have hlog1 : Real.log ((N / a : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / (a : ℝ)) := Real.log_le_log hq0 hle1
        have hlog2 : Real.log ((N : ℝ) / (a : ℝ)) ≤ Real.log ((N / a : ℕ) : ℝ) + Real.log 2 := by
          rw [← Real.log_mul hq0.ne' (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
          exact Real.log_le_log (by positivity) hlt2
        have hlog2_1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [abs_le]; constructor <;> linarith
      have hsq_diff : |(Real.log ((N / a : ℕ) : ℝ)) ^ 2 / 2 - (Real.log (N : ℝ) - Real.log (a : ℝ)) ^ 2 / 2| ≤
          Real.log (N : ℝ) := by
        have hfac : (Real.log ((N / a : ℕ) : ℝ)) ^ 2 / 2 - (Real.log (N : ℝ) - Real.log (a : ℝ)) ^ 2 / 2 =
            (Real.log ((N / a : ℕ) : ℝ) - (Real.log (N : ℝ) - Real.log (a : ℝ))) *
            ((Real.log ((N / a : ℕ) : ℝ) + (Real.log (N : ℝ) - Real.log (a : ℝ))) / 2) := by ring
        have h2_nn : 0 ≤ (Real.log ((N / a : ℕ) : ℝ) + (Real.log (N : ℝ) - Real.log (a : ℝ))) / 2 := by linarith
        rw [hfac, abs_mul, abs_of_nonneg h2_nn]
        have havg : (Real.log ((N / a : ℕ) : ℝ) + (Real.log (N : ℝ) - Real.log (a : ℝ))) / 2 ≤ Real.log (N : ℝ) := by linarith
        calc _ ≤ 1 * Real.log (N : ℝ) := mul_le_mul hbd2 havg h2_nn zero_le_one
          _ = Real.log (N : ℝ) := one_mul _
      have htri : |(∑ b ∈ Icc 1 (N / a), (b.divisors.card : ℝ) / (b : ℝ)) - (Real.log (N : ℝ) - Real.log (a : ℝ)) ^ 2 / 2| ≤
          9 * (1 + Real.log (N : ℝ)) := by
        calc _ = |((∑ b ∈ Icc 1 (N / a), (b.divisors.card : ℝ) / (b : ℝ)) - (Real.log ((N / a : ℕ) : ℝ)) ^ 2 / 2) +
            ((Real.log ((N / a : ℕ) : ℝ)) ^ 2 / 2 - (Real.log (N : ℝ) - Real.log (a : ℝ)) ^ 2 / 2)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
          _ ≤ 7 * (1 + Real.log (N : ℝ)) + Real.log (N : ℝ) := add_le_add hbd1 hsq_diff
          _ ≤ 9 * (1 + Real.log (N : ℝ)) := by linarith
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (a : ℝ))]
      calc (1 : ℝ) / (a : ℝ) * _ ≤ (1 : ℝ) / (a : ℝ) * (9 * (1 + Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = 9 * (1 + Real.log (N : ℝ)) * ((1 : ℝ) / (a : ℝ)) := by ring
    calc _ ≤ ∑ a ∈ Icc 1 N, (9 * (1 + Real.log (N : ℝ))) * ((1 : ℝ) / (a : ℝ)) := hle
      _ = 9 * (1 + Real.log (N : ℝ)) * ∑ a ∈ Icc 1 N, (1 : ℝ) / (a : ℝ) := (mul_sum _ _ _).symm
      _ ≤ 9 * (1 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_bounds N hN).2 (by positivity)
      _ = 9 * (1 + Real.log (N : ℝ)) ^ 2 := by ring
  have hmain : ∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) * ((Real.log (N : ℝ) - Real.log (a : ℝ)) ^ 2 / 2) =
      (Real.log (N : ℝ)) ^ 2 / 2 * (∑ a ∈ Icc 1 N, (1 : ℝ) / (a : ℝ)) -
      Real.log (N : ℝ) * (∑ a ∈ Icc 1 N, Real.log (a : ℝ) / (a : ℝ)) +
      (1 / 2 : ℝ) * (∑ a ∈ Icc 1 N, (Real.log (a : ℝ)) ^ 2 / (a : ℝ)) := by
    have hterm : ∀ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) * ((Real.log (N : ℝ) - Real.log (a : ℝ)) ^ 2 / 2) =
        (Real.log (N : ℝ)) ^ 2 / 2 * ((1 : ℝ) / (a : ℝ)) -
        Real.log (N : ℝ) * (Real.log (a : ℝ) / (a : ℝ)) +
        (1 / 2 : ℝ) * ((Real.log (a : ℝ)) ^ 2 / (a : ℝ)) := by
      intro a _; ring
    rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have hinv := abs_sum_inv_sub_log_le N hN
  have hlog1 := sum_log_div_bounds N hN
  have hlog2 := sum_log_sq_div_bounds N hN
  have hsplit : (∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) * ∑ b ∈ Icc 1 (N / a), (b.divisors.card : ℝ) / (b : ℝ)) -
      (Real.log (N : ℝ)) ^ 3 / 6 =
      (∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) *
        ((∑ b ∈ Icc 1 (N / a), (b.divisors.card : ℝ) / (b : ℝ)) - (Real.log (N : ℝ) - Real.log (a : ℝ)) ^ 2 / 2)) +
      (Real.log (N : ℝ)) ^ 2 / 2 * ((∑ a ∈ Icc 1 N, (1 : ℝ) / (a : ℝ)) - Real.log (N : ℝ)) -
      Real.log (N : ℝ) * ((∑ a ∈ Icc 1 N, Real.log (a : ℝ) / (a : ℝ)) - (Real.log (N : ℝ)) ^ 2 / 2) +
      (1 / 2 : ℝ) * ((∑ a ∈ Icc 1 N, (Real.log (a : ℝ)) ^ 2 / (a : ℝ)) - (Real.log (N : ℝ)) ^ 3 / 3) := by
    have h0 : ∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) *
        ((∑ b ∈ Icc 1 (N / a), (b.divisors.card : ℝ) / (b : ℝ)) - (Real.log (N : ℝ) - Real.log (a : ℝ)) ^ 2 / 2) =
        (∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) * ∑ b ∈ Icc 1 (N / a), (b.divisors.card : ℝ) / (b : ℝ)) -
        ∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) * ((Real.log (N : ℝ) - Real.log (a : ℝ)) ^ 2 / 2) := by
      simp only [mul_sub, sum_sub_distrib]
    rw [h0, hmain]; ring
  rw [hsplit]
  set E0 := ∑ a ∈ Icc 1 N, ((1 : ℝ) / (a : ℝ)) *
      ((∑ b ∈ Icc 1 (N / a), (b.divisors.card : ℝ) / (b : ℝ)) - (Real.log (N : ℝ) - Real.log (a : ℝ)) ^ 2 / 2)
  set E1 := (Real.log (N : ℝ)) ^ 2 / 2 * ((∑ a ∈ Icc 1 N, (1 : ℝ) / (a : ℝ)) - Real.log (N : ℝ))
  set E2 := Real.log (N : ℝ) * ((∑ a ∈ Icc 1 N, Real.log (a : ℝ) / (a : ℝ)) - (Real.log (N : ℝ)) ^ 2 / 2)
  set E3 := (1 / 2 : ℝ) * ((∑ a ∈ Icc 1 N, (Real.log (a : ℝ)) ^ 2 / (a : ℝ)) - (Real.log (N : ℝ)) ^ 3 / 3)
  have hE1 : |E1| ≤ (Real.log (N : ℝ)) ^ 2 / 2 := by
    dsimp [E1]; rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ (Real.log (N : ℝ)) ^ 2 / 2 * 1 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := mul_one _
  have hE2 : |E2| ≤ 4 * Real.log (N : ℝ) := by
    dsimp [E2]; rw [abs_mul, abs_of_nonneg hlog_nn]
    calc _ ≤ Real.log (N : ℝ) * 4 := mul_le_mul_of_nonneg_left hlog1 hlog_nn
      _ = _ := by ring
  have hE3 : |E3| ≤ 12 := by
    dsimp [E3]; rw [abs_mul, abs_of_nonneg (by norm_num)]
    linarith
  have htri : |E0 + E1 - E2 + E3| ≤ |E0| + |E1| + |E2| + |E3| := by
    have t1 := abs_add_le (E0 + E1 - E2) E3
    have t2 := abs_sub (E0 + E1) E2
    have t3 := abs_add_le E0 E1
    linarith
  nlinarith


end OMAA282175H2


namespace OMAA282175H2

open Finset Real Filter ArithmeticFunction
open scoped BigOperators Classical
noncomputable section

lemma tsum_ite_finset (s : Finset ℕ) (f : ℕ → ℝ) :
    ∑' n : ℕ, (if n ∈ s then f n else 0) = ∑ n ∈ s, f n := by
  rw [tsum_eq_sum (s := s) (fun n hn => if_neg hn)]
  exact sum_congr rfl fun n hn => if_pos hn

lemma one_le_prod_real {s : Finset ℕ} {f : ℕ → ℝ} (hge : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha : 1 ≤ f a := hge a (mem_insert_self a s)
    have hs : 1 ≤ ∏ x ∈ s, f x := ih fun x hx => hge x (mem_insert_of_mem hx)
    nlinarith

lemma prod_le_prod_of_subset_ge_one {s t : Finset ℕ} {f : ℕ → ℝ}
    (hst : s ⊆ t) (hge : ∀ x ∈ t, 1 ≤ f x) : ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => by linarith [hge x (hst hx)]
  have h2 : 1 ≤ ∏ x ∈ t \ s, f x := one_le_prod_real fun x hx => hge x (Finset.sdiff_subset hx)
  nlinarith

lemma sum_divisors_swap {n : ℕ} (F : ℕ → ℕ → ℝ) :
    ∑ d ∈ n.divisors, F d (n / d) = ∑ d ∈ n.divisors, F (n / d) d := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · refine sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
    · intro d hd; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hn0⟩
    · intro d1 hd1 d2 hd2 heq
      have h1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd1).1
      have h2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd2).1
      have hqpos : 0 < n / d1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.mem_divisors.mp hd1).1)
        (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd1).1 (Nat.pos_of_ne_zero hn0))
      exact Nat.eq_of_mul_eq_mul_right hqpos (by calc d1 * (n / d1) = n := h1
        _ = d2 * (n / d2) := h2.symm
        _ = d2 * (n / d1) := by rw [heq])
    · intro d hd
      have hdvd := (Nat.mem_divisors.mp hd).1
      exact ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hn0⟩, Nat.div_div_self hdvd hn0⟩
    · intro d hd; rw [Nat.div_div_self (Nat.mem_divisors.mp hd).1 hn0]

/-! ### 8. Elementary Dirichlet convolution and multiplicative functions -/

def dconv (f g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, f d * g (n / d)

def IsMul (f : ℕ → ℝ) : Prop :=
  f 0 = 0 ∧ f 1 = 1 ∧ ∀ a b : ℕ, a.Coprime b → f (a * b) = f a * f b

lemma dconv_zero (f g : ℕ → ℝ) : dconv f g 0 = 0 := by simp [dconv]

lemma dconv_one (f g : ℕ → ℝ) : dconv f g 1 = f 1 * g 1 := by simp [dconv]

lemma dconv_comm (f g : ℕ → ℝ) (n : ℕ) : dconv f g n = dconv g f n := by
  unfold dconv
  rw [sum_divisors_swap (fun d e => f d * g e)]
  apply sum_congr rfl; intro d _; ring

lemma dconv_assoc (f g h : ℕ → ℝ) (n : ℕ) :
    dconv (dconv f g) h n = dconv f (dconv g h) n := by
  by_cases hn0 : n = 0
  · subst hn0; simp [dconv]
  · simp only [dconv]
    have h1 : ∑ d ∈ n.divisors, (∑ a ∈ d.divisors, f a * g (d / a)) * h (n / d) =
        ∑ d ∈ n.divisors, ∑ a ∈ d.divisors, f a * g (d / a) * h (n / d) := by
      apply sum_congr rfl; intro d _; rw [sum_mul]
    have h2 : ∑ a ∈ n.divisors, f a * ∑ b ∈ (n / a).divisors, g b * h ((n / a) / b) =
        ∑ a ∈ n.divisors, ∑ b ∈ (n / a).divisors, f a * g b * h (n / (a * b)) := by
      apply sum_congr rfl; intro a _; rw [mul_sum]
      apply sum_congr rfl; intro b _; rw [Nat.div_div_eq_div_mul]; ring
    rw [h1, h2, sum_sigma', sum_sigma']
    refine sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_sigma, Nat.mem_divisors] at hp ⊢
      have hdvd_a : p.2 ∣ p.1 := hp.2.1
      have hdvd_d : p.1 ∣ n := hp.1.1
      have ha_dvd_n : p.2 ∣ n := hdvd_a.trans hdvd_d
      have ha_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos ha_dvd_n (Nat.pos_of_ne_zero hn0)
      have hna0 : n / p.2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ha_dvd_n) ha_pos).ne'
      refine ⟨⟨ha_dvd_n, hn0⟩, ⟨?_, hna0⟩⟩
      obtain ⟨k, hk⟩ := hdvd_d
      obtain ⟨m, hm⟩ := hdvd_a
      refine ⟨k, ?_⟩
      have : p.1 / p.2 = m := by rw [hm, Nat.mul_div_cancel_left _ ha_pos]
      rw [this, hk, hm, mul_assoc, Nat.mul_div_cancel_left _ ha_pos]
    · intro p1 hp1 p2 hp2 heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      simp only [mem_sigma, Nat.mem_divisors] at hp1 hp2
      refine Sigma.ext ?_ (heq_of_eq heq.1)
      have h1 := Nat.mul_div_cancel' hp1.2.1
      have h2 := Nat.mul_div_cancel' hp2.2.1
      rw [← h1, ← h2, heq.2, heq.1]
    · intro q hq
      simp only [mem_sigma, Nat.mem_divisors] at hq
      have ha_dvd : q.1 ∣ n := hq.1.1
      have hb_dvd : q.2 ∣ n / q.1 := hq.2.1
      have ha_pos : 0 < q.1 := Nat.pos_of_dvd_of_pos ha_dvd (Nat.pos_of_ne_zero hn0)
      have hmul_dvd : q.1 * q.2 ∣ n := by
        obtain ⟨k, hk⟩ := hb_dvd
        refine ⟨k, ?_⟩
        have h1 := Nat.mul_div_cancel' ha_dvd
        rw [← h1, hk]; ring
      refine ⟨⟨q.1 * q.2, q.1⟩, ?_, ?_⟩
      · simp only [mem_sigma, Nat.mem_divisors]
        exact ⟨⟨hmul_dvd, hn0⟩, ⟨dvd_mul_right q.1 q.2, (Nat.pos_of_dvd_of_pos hmul_dvd (Nat.pos_of_ne_zero hn0)).ne'⟩⟩
      · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 ha_pos))
    · intro p hp
      simp only [mem_sigma, Nat.mem_divisors] at hp
      rw [Nat.mul_div_cancel' hp.2.1]

lemma dconv_isMul {f g : ℕ → ℝ} (hf : IsMul f) (hg : IsMul g) : IsMul (dconv f g) := by
  refine ⟨dconv_zero f g, by rw [dconv_one, hf.2.1, hg.2.1, mul_one], fun a b hcop => ?_⟩
  by_cases ha0 : a = 0
  · subst ha0; simp [dconv]
  by_cases hb0 : b = 0
  · subst hb0; simp [dconv]
  unfold dconv
  rw [sum_mul]
  have hprod : ∑ d1 ∈ a.divisors, (f d1 * g (a / d1)) * ∑ d2 ∈ b.divisors, f d2 * g (b / d2) =
      ∑ p ∈ a.divisors ×ˢ b.divisors, f (p.1 * p.2) * g ((a * b) / (p.1 * p.2)) := by
    rw [sum_product]
    apply sum_congr rfl; intro d1 hd1
    rw [mul_sum]
    apply sum_congr rfl; intro d2 hd2
    have h1 : d1 ∣ a := (Nat.mem_divisors.mp hd1).1
    have h2 : d2 ∣ b := (Nat.mem_divisors.mp hd2).1
    have hcop12 : d1.Coprime d2 := hcop.coprime_dvd_left h1 |>.coprime_dvd_right h2
    have hcop_q : (a / d1).Coprime (b / d2) :=
      hcop.coprime_dvd_left (Nat.div_dvd_of_dvd h1) |>.coprime_dvd_right (Nat.div_dvd_of_dvd h2)
    have hdiv_eq : (a * b) / (d1 * d2) = (a / d1) * (b / d2) := by
      have hd1p : 0 < d1 := Nat.pos_of_dvd_of_pos h1 (Nat.pos_of_ne_zero ha0)
      have hd2p : 0 < d2 := Nat.pos_of_dvd_of_pos h2 (Nat.pos_of_ne_zero hb0)
      obtain ⟨x, hx⟩ := h1
      obtain ⟨y, hy⟩ := h2
      rw [hx, hy, Nat.mul_div_cancel_left x hd1p, Nat.mul_div_cancel_left y hd2p]
      have : d1 * x * (d2 * y) = (d1 * d2) * (x * y) := by ring
      rw [this, Nat.mul_div_cancel_left _ (Nat.mul_pos hd1p hd2p)]
    rw [hdiv_eq, hf.2.2 d1 d2 hcop12, hg.2.2 (a / d1) (b / d2) hcop_q]; ring
  rw [hprod]
  symm
  refine sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero ha0 hb0⟩
  · intro p1 hp1 p2 hp2 heq
    simp only [mem_product, Nat.mem_divisors] at hp1 hp2
    have h1 : p1.1 ∣ p2.1 := by
      have hcop1 : p1.1.Coprime p2.2 := (hcop.coprime_dvd_left hp1.1.1).coprime_dvd_right hp2.2.1
      exact hcop1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right p1.1 p1.2)
    have h2 : p2.1 ∣ p1.1 := by
      have hcop2 : p2.1.Coprime p1.2 := (hcop.coprime_dvd_left hp2.1.1).coprime_dvd_right hp1.2.1
      exact hcop2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right p2.1 p2.2)
    have hfst : p1.1 = p2.1 := Nat.dvd_antisymm h1 h2
    have hp1p : 0 < p1.1 := Nat.pos_of_dvd_of_pos hp1.1.1 (Nat.pos_of_ne_zero ha0)
    have hsnd : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left hp1p (hfst ▸ heq)
    exact Prod.ext hfst hsnd
  · intro d hd
    simp only [Nat.mem_divisors] at hd
    have hda : Nat.gcd d a ∣ a := Nat.gcd_dvd_right d a
    have hdb : Nat.gcd d b ∣ b := Nat.gcd_dvd_right d b
    have hprod_d : Nat.gcd d a * Nat.gcd d b = d := by
      have h1 := Nat.Coprime.gcd_mul_left_cancel_right d hcop
      have hcop_g : (Nat.gcd d a).Coprime (Nat.gcd d b) :=
        (hcop.coprime_dvd_left hda).coprime_dvd_right hdb
      have hd1 : Nat.gcd d a * Nat.gcd d b ∣ d := hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
      have hd2 : d ∣ Nat.gcd d a * Nat.gcd d b := by
        have hga_dvd : Nat.gcd d a ∣ d := Nat.gcd_dvd_left d a
        have hga_pos : 0 < Nat.gcd d a := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha0)
        have hcop_q : (d / Nat.gcd d a).Coprime (a / Nat.gcd d a) := Nat.coprime_div_gcd_div_gcd hga_pos
        have hdvd_ab : d / Nat.gcd d a ∣ (a / Nat.gcd d a) * b := by
          obtain ⟨k, hk⟩ := hd.1
          refine ⟨k, ?_⟩
          have h1 := Nat.mul_div_cancel' hga_dvd
          have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)
          have hmul : Nat.gcd d a * (d / Nat.gcd d a * k) = Nat.gcd d a * (a / Nat.gcd d a * b) := by
            calc _ = (Nat.gcd d a * (d / Nat.gcd d a)) * k := by ring
              _ = d * k := by rw [h1]
              _ = a * b := hk.symm
              _ = (Nat.gcd d a * (a / Nat.gcd d a)) * b := by rw [h2]
              _ = Nat.gcd d a * (a / Nat.gcd d a * b) := by ring
          exact (Nat.eq_of_mul_eq_mul_left hga_pos hmul).symm
        have hdvd_b : d / Nat.gcd d a ∣ b := hcop_q.dvd_of_dvd_mul_left hdvd_ab
        have hdvd_gb : d / Nat.gcd d a ∣ Nat.gcd d b := Nat.dvd_gcd (Nat.div_dvd_of_dvd hga_dvd) hdvd_b
        have hmul_dvd := mul_dvd_mul_left (Nat.gcd d a) hdvd_gb
        rwa [Nat.mul_div_cancel' hga_dvd] at hmul_dvd
      exact Nat.dvd_antisymm hd1 hd2
    refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, hprod_d⟩
    simp only [mem_product, Nat.mem_divisors]
    exact ⟨⟨hda, ha0⟩, ⟨hdb, hb0⟩⟩
  · intro _ _; rfl

lemma dconv_prime_pow (f g : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    dconv f g (p ^ e) = ∑ j ∈ range (e + 1), f (p ^ j) * g (p ^ (e - j)) := by
  unfold dconv
  rw [Nat.divisors_prime_pow hp, sum_map]
  apply sum_congr rfl; intro j hj
  have hje : j ≤ e := Nat.lt_succ_iff.mp (mem_range.mp hj)
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div hje hp.pos]

def invId (n : ℕ) : ℝ := if n = 0 then 0 else 1 / (n : ℝ)
def muDiv (n : ℕ) : ℝ := if n = 0 then 0 else ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)

lemma invId_isMul : IsMul invId := by
  refine ⟨by simp [invId], by simp [invId], fun a b _ => ?_⟩
  by_cases ha : a = 0
  · subst ha; simp [invId]
  by_cases hb : b = 0
  · subst hb; simp [invId]
  simp only [invId, mul_eq_zero, ha, hb, or_self, ↓reduceIte, Nat.cast_mul]; ring

lemma muDiv_isMul : IsMul muDiv := by
  refine ⟨by simp [muDiv], by simp [muDiv], fun a b hcop => ?_⟩
  by_cases ha : a = 0
  · subst ha; simp [muDiv]
  by_cases hb : b = 0
  · subst hb; simp [muDiv]
  simp only [muDiv, mul_eq_zero, ha, hb, or_self, ↓reduceIte, Nat.cast_mul,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul]
  ring

lemma dconv_invId_muDiv (n : ℕ) : dconv invId muDiv n = if n = 1 then 1 else 0 := by
  by_cases hn0 : n = 0
  · subst hn0; simp [dconv]
  · unfold dconv
    have hterm : ∀ d ∈ n.divisors, invId d * muDiv (n / d) = ((ArithmeticFunction.moebius (n / d) : ℤ) : ℝ) / (n : ℝ) := by
      intro d hd
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)).ne'
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd) (Nat.pos_of_ne_zero hd0)).ne'
      have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
      simp only [invId, muDiv, hd0, hq0, ↓reduceIte]
      rw [← hmul]; ring
    rw [sum_congr rfl hterm, ← sum_div]
    rw [← Int.cast_sum]
    have hmob : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) = if n = 1 then 1 else 0 := by
      have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
      have hsum_eq : ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
          ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) := by
        rw [Nat.sum_divisorsAntidiagonal' (fun d e => ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)]
        apply sum_congr rfl; intro d hd
        have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hn0)).ne'
        simp [ArithmeticFunction.zeta_apply, hd0]
      rw [hsum_eq] at h
      exact h
    rw [hmob]
    split_ifs with h1
    · subst h1; simp
    · simp

def tauDiv1 : ℕ → ℝ := invId
def tauDiv2 : ℕ → ℝ := dconv invId invId
def tauDiv3 : ℕ → ℝ := dconv invId tauDiv2

def muDiv1 : ℕ → ℝ := muDiv
def muDiv2 : ℕ → ℝ := dconv muDiv muDiv
def muDiv3 : ℕ → ℝ := dconv muDiv muDiv2

lemma tauDiv2_eq (n : ℕ) (hn : 1 ≤ n) : tauDiv2 n = (n.divisors.card : ℝ) / (n : ℝ) := by
  unfold tauDiv2 dconv
  have hterm : ∀ d ∈ n.divisors, invId d * invId (n / d) = 1 / (n : ℝ) := by
    intro d hd
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdvd hn).ne'
    have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdvd) (Nat.pos_of_ne_zero hd0)).ne'
    have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
    simp only [invId, hd0, hq0, ↓reduceIte]; rw [← hmul]; ring
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one_div]

lemma tauDiv3_eq (n : ℕ) (hn : 1 ≤ n) : tauDiv3 n = (tau3 n : ℝ) / (n : ℝ) := by
  unfold tauDiv3 dconv tau3
  rw [Nat.cast_sum, sum_div]
  apply sum_congr rfl; intro d hd
  have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdvd hn).ne'
  have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) (Nat.pos_of_ne_zero hd0)
  have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
  rw [tauDiv2_eq (n / d) hq1]
  simp only [invId, hd0, ↓reduceIte]; rw [← hmul]; ring

lemma dconv_one_right (f : ℕ → ℝ) (hf0 : f 0 = 0) (n : ℕ) :
    dconv f (fun k => if k = 1 then 1 else 0) n = f n := by
  by_cases hn0 : n = 0
  · subst hn0; simp [dconv, hf0]
  · unfold dconv
    have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
    rw [Finset.sum_eq_single n]
    · simp [Nat.div_self (Nat.pos_of_ne_zero hn0)]
    · intro d hd hdn
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hne : n / d ≠ 1 := by
        intro h1
        have hmul := Nat.mul_div_cancel' hdvd
        rw [h1, mul_one] at hmul
        exact hdn hmul
      simp [hne]
    · intro h; exact absurd hmem h

lemma dconv_inv_cancel_1 (g : ℕ → ℝ) (hg0 : g 0 = 0) (n : ℕ) :
    dconv (dconv g muDiv1) tauDiv1 n = g n := by
  rw [dconv_assoc]
  unfold muDiv1 tauDiv1
  have heq : dconv muDiv invId = fun k => if k = 1 then 1 else 0 := by
    ext k; rw [dconv_comm, dconv_invId_muDiv]
  rw [heq, dconv_one_right g hg0]

lemma dconv_assoc_fun (f g h : ℕ → ℝ) : dconv (dconv f g) h = dconv f (dconv g h) :=
  funext (dconv_assoc f g h)

lemma dconv_comm_fun (f g : ℕ → ℝ) : dconv f g = dconv g f :=
  funext (dconv_comm f g)

lemma dconv_muDiv_invId : dconv muDiv invId = fun k => if k = 1 then 1 else 0 :=
  funext fun k => by rw [dconv_comm, dconv_invId_muDiv]

lemma dconv_muDiv2_tauDiv2 : dconv muDiv2 tauDiv2 = fun k => if k = 1 then 1 else 0 := by
  unfold muDiv2 tauDiv2
  rw [dconv_assoc_fun, ← dconv_assoc_fun muDiv invId invId, dconv_muDiv_invId]
  have h1 : dconv (fun k => if k = 1 then 1 else 0) invId = invId :=
    funext fun k => by rw [dconv_comm, dconv_one_right invId (by simp [invId])]
  rw [h1, dconv_muDiv_invId]

lemma dconv_inv_cancel_2 (g : ℕ → ℝ) (hg0 : g 0 = 0) (n : ℕ) :
    dconv (dconv g muDiv2) tauDiv2 n = g n := by
  rw [dconv_assoc, dconv_muDiv2_tauDiv2, dconv_one_right g hg0]

lemma dconv_inv_cancel_3 (g : ℕ → ℝ) (hg0 : g 0 = 0) (n : ℕ) :
    dconv (dconv g muDiv3) tauDiv3 n = g n := by
  unfold muDiv3 tauDiv3
  rw [dconv_assoc, dconv_assoc_fun muDiv muDiv2 (dconv invId tauDiv2),
      dconv_comm_fun invId tauDiv2, ← dconv_assoc_fun muDiv2 tauDiv2 invId,
      dconv_muDiv2_tauDiv2]
  have h1 : dconv (fun k => if k = 1 then 1 else 0) invId = invId :=
    funext fun k => by rw [dconv_comm, dconv_one_right invId (by simp [invId])]
  rw [h1, dconv_muDiv_invId, dconv_one_right g hg0]

/-! ### 9. Prime-power values of `muDiv1`, `muDiv2`, `muDiv3` -/

lemma muDiv_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    muDiv (p ^ e) = if e = 0 then 1 else if e = 1 then -(1 : ℝ) / (p : ℝ) else 0 := by
  match e with
  | 0 => simp [muDiv]
  | 1 =>
    simp only [pow_one, muDiv, hp.ne_zero, ↓reduceIte, ArithmeticFunction.moebius_apply_prime hp]
    norm_num
  | e + 2 =>
    have hpe0 : p ^ (e + 2) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hnot : ¬ Squarefree (p ^ (e + 2)) := by
      intro hsf
      have hsq : p * p ∣ p ^ (e + 2) := by
        refine ⟨p ^ e, ?_⟩; ring
      exact hp.not_isUnit (hsf p hsq)
    simp only [muDiv, hpe0, ↓reduceIte, show e + 2 ≠ 0 by omega, show e + 2 ≠ 1 by omega,
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot, Int.cast_zero, zero_div]

lemma muDiv2_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    muDiv2 (p ^ e) =
      if e = 0 then 1 else if e = 1 then -(2 : ℝ) / (p : ℝ) else if e = 2 then 1 / ((p : ℝ) ^ 2) else 0 := by
  unfold muDiv2
  rw [dconv_prime_pow muDiv muDiv hp e]
  match e with
  | 0 => simp [muDiv]
  | 1 => simp [Finset.sum_range_succ, muDiv_prime_pow hp]; ring
  | 2 => simp [Finset.sum_range_succ, muDiv_prime_pow hp]; ring
  | e + 3 =>
    simp only [show e + 3 ≠ 0 by omega, show e + 3 ≠ 1 by omega, show e + 3 ≠ 2 by omega, ↓reduceIte]
    apply Finset.sum_eq_zero; intro j hj
    have hje : j ≤ e + 3 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [muDiv_prime_pow hp j, muDiv_prime_pow hp (e + 3 - j)]
    by_cases hj1 : j ≤ 1
    · have : e + 3 - j ≥ 2 := by omega
      simp [show e + 3 - j ≠ 0 by omega, show e + 3 - j ≠ 1 by omega]
    · simp [show j ≠ 0 by omega, show j ≠ 1 by omega]

lemma muDiv3_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    muDiv3 (p ^ e) =
      if e = 0 then 1 else if e = 1 then -(3 : ℝ) / (p : ℝ) else if e = 2 then 3 / ((p : ℝ) ^ 2)
      else if e = 3 then -(1 : ℝ) / ((p : ℝ) ^ 3) else 0 := by
  unfold muDiv3
  rw [dconv_prime_pow muDiv muDiv2 hp e]
  match e with
  | 0 => simp [muDiv, muDiv2, dconv]
  | 1 => simp [Finset.sum_range_succ, muDiv_prime_pow hp, muDiv2_prime_pow hp]; ring
  | 2 => simp [Finset.sum_range_succ, muDiv_prime_pow hp, muDiv2_prime_pow hp]; ring
  | 3 => simp [Finset.sum_range_succ, muDiv_prime_pow hp, muDiv2_prime_pow hp]; ring
  | e + 4 =>
    simp only [show e + 4 ≠ 0 by omega, show e + 4 ≠ 1 by omega, show e + 4 ≠ 2 by omega,
      show e + 4 ≠ 3 by omega, ↓reduceIte]
    apply Finset.sum_eq_zero; intro j hj
    have hje : j ≤ e + 4 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [muDiv_prime_pow hp j, muDiv2_prime_pow hp (e + 4 - j)]
    by_cases hj1 : j ≤ 1
    · simp [show e + 4 - j ≠ 0 by omega, show e + 4 - j ≠ 1 by omega, show e + 4 - j ≠ 2 by omega]
    · simp [show j ≠ 0 by omega, show j ≠ 1 by omega]

/-! ### 10. Finite Euler-product convergence for 4-power-bounded multiplicative functions -/

lemma isMul_eq_prod_primeFactors {f : ℕ → ℝ} (hf : IsMul f) (n : ℕ) (hn : 1 ≤ n) :
    f n = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  induction n using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_lt_of_le hn with rfl | hm1
    · simp [hf.2.1]
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      let e := m.factorization p
      have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpm
      let q := m / p ^ e
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      have hmul : p ^ e * q = m := Nat.mul_div_cancel' hpe_dvd
      have hcop : (p ^ e).Coprime q := by
        refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left e
        intro hdp
        have hpe1 : p ^ (e + 1) ∣ m := by
          obtain ⟨k, hk⟩ := hdp
          refine ⟨k, ?_⟩
          rw [← hmul, hk]; ring
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
        omega
      have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (pow_pos hp.pos e)
      have hqlt : q < m := by
        have hpe2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        nlinarith
      rw [← hmul, hf.2.2 (p ^ e) q hcop, ih q hqlt hq1]
      have hpf : (p ^ e * q).primeFactors = insert p q.primeFactors := by
        rw [Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) (by omega),
            Nat.primeFactors_pow p (by omega), hp.primeFactors]
        ext x; simp
      have hp_not_q : p ∉ q.primeFactors := by
        intro hmem
        have hcop_pq : p.Coprime q := hcop.coprime_dvd_left (dvd_pow_self p (by omega))
        exact hp.not_dvd_one (hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hmem))
      rw [hpf, prod_insert hp_not_q]
      have hfac_p : (p ^ e * q).factorization p = e := by rw [hmul]
      rw [hfac_p]
      congr 1
      apply prod_congr rfl; intro r hr
      have hrp : r ≠ p := fun heq => hp_not_q (heq ▸ hr)
      have hrf : (p ^ e * q).factorization r = q.factorization r := by
        rw [Nat.factorization_mul (pow_ne_zero e hp.ne_zero) (by omega), Finsupp.add_apply,
            hp.factorization_pow, Finsupp.single_eq_of_ne hrp, zero_add]
      rw [hrf]

lemma isMul_eq_zero_of_high_pow {f : ℕ → ℝ} (hf : IsMul f)
    (hvan : ∀ p, p.Prime → ∀ e, 5 ≤ e → f (p ^ e) = 0)
    (n : ℕ) (hn : 1 ≤ n) (p : ℕ) (hp : p ∈ n.primeFactors) (he : 5 ≤ n.factorization p) :
    f n = 0 := by
  rw [isMul_eq_prod_primeFactors hf n hn]
  exact Finset.prod_eq_zero hp (hvan p (Nat.prime_of_mem_primeFactors hp) _ he)

lemma smooth5_euler_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ T : Finset ℕ,
      (∀ n, n ∈ T ↔ 1 ≤ n ∧ ∀ p ∈ n.primeFactors, p ∈ S ∧ n.factorization p ≤ 4) ∧
      ∀ (f : ℕ → ℝ), IsMul f → ∑ n ∈ T, f n = ∏ p ∈ S, ∑ e ∈ range 5, f (p ^ e) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{1}, fun n => ?_, fun f hf => ?_⟩
    · simp only [mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hn1, hpf⟩
        by_contra hne1
        have hgt : 1 < n := by omega
        obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
        exact absurd (hpf p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩)).1 (by simp)
    · simp [hf.2.1]
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    obtain ⟨T, hT_mem, hT_sum⟩ := ih hs
    let T' : Finset ℕ := (T ×ˢ range 5).image (fun x => x.1 * p ^ x.2)
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * p ^ x.2) (T ×ˢ range 5 : Set (ℕ × ℕ)) := by
      rintro ⟨n1, e1⟩ h1 ⟨n2, e2⟩ h2 heq
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at h1 h2
      have hn1 := (hT_mem n1).mp h1.1
      have hn2 := (hT_mem n2).mp h2.1
      have hp_not_n1 : ¬ p ∣ n1 := fun hd =>
        hps ((hn1.2 p (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)).1)
      have hp_not_n2 : ¬ p ∣ n2 := fun hd =>
        hps ((hn2.2 p (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)).1)
      have hf1 : (n1 * p ^ e1).factorization p = e1 := by
        rw [Nat.factorization_mul (by omega) (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hp_not_n1, zero_add, hp.factorization_pow, Finsupp.single_eq_same]
      have hf2 : (n2 * p ^ e2).factorization p = e2 := by
        rw [Nat.factorization_mul (by omega) (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hp_not_n2, zero_add, hp.factorization_pow, Finsupp.single_eq_same]
      dsimp only at heq
      have he : e1 = e2 := by rw [← hf1, heq, hf2]
      subst he
      have hn : n1 = n2 := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos e1) heq
      exact Prod.ext hn rfl
    refine ⟨T', fun m => ?_, fun f hf => ?_⟩
    · simp only [T', mem_image, mem_product, mem_range, Prod.exists]
      constructor
      · rintro ⟨n, e, ⟨hnT, he5⟩, rfl⟩
        have hn := (hT_mem n).mp hnT
        refine ⟨Nat.mul_pos hn.1 (pow_pos hp.pos e), fun q hq => ?_⟩
        have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hq_dvd : q ∣ n * p ^ e := Nat.dvd_of_mem_primeFactors hq
        have hp_not_n : ¬ p ∣ n := fun hd => hps (hn.2 p (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)).1
        rw [Nat.factorization_mul (by omega) (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply, hp.factorization_pow]
        by_cases hqp : q = p
        · subst hqp
          rw [Nat.factorization_eq_zero_of_not_dvd hp_not_n, zero_add, Finsupp.single_eq_same]
          exact ⟨mem_insert_self _ _, by omega⟩
        · have hq_n : q ∣ n := by
            rcases hq_pr.dvd_mul.mp hq_dvd with h | h
            · exact h
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hq_pr hp).mp (hq_pr.dvd_of_dvd_pow h)) hqp
          have hq_mem := hn.2 q (Nat.mem_primeFactors.mpr ⟨hq_pr, hq_n, by omega⟩)
          rw [Finsupp.single_eq_of_ne hqp, add_zero]
          exact ⟨mem_insert_of_mem hq_mem.1, hq_mem.2⟩
      · rintro ⟨hm1, hpf⟩
        let e := m.factorization p
        let n := m / p ^ e
        have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
        have hmul : n * p ^ e = m := by rw [mul_comm]; exact Nat.mul_div_cancel' hpe_dvd
        have he5 : e < 5 := by
          by_cases hpm : p ∣ m
          · have h := (hpf p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)).2; omega
          · rw [show e = 0 from Nat.factorization_eq_zero_of_not_dvd hpm]; omega
        have hn1 : 1 ≤ n := Nat.div_pos (Nat.le_of_dvd hm1 hpe_dvd) (pow_pos hp.pos e)
        have hnT : n ∈ T := by
          rw [hT_mem]
          refine ⟨hn1, fun q hq => ?_⟩
          have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
          have hq_n : q ∣ n := Nat.dvd_of_mem_primeFactors hq
          have hq_m : q ∣ m := hq_n.trans (Nat.div_dvd_of_dvd hpe_dvd)
          have hqp : q ≠ p := by
            intro heq
            have hpe1 : p ^ (e + 1) ∣ m := by
              obtain ⟨k, hk⟩ := heq ▸ hq_n
              refine ⟨k, ?_⟩; rw [← hmul, hk]; ring
            have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
            omega
          have hqm := hpf q (Nat.mem_primeFactors.mpr ⟨hq_pr, hq_m, by omega⟩)
          have hqs : q ∈ s := (mem_insert.mp hqm.1).resolve_left hqp
          have hfac_eq : n.factorization q = m.factorization q := by
            have h1 : m.factorization q = n.factorization q + (p ^ e).factorization q := by
              rw [← hmul, Nat.factorization_mul (by omega) (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply]
            rw [hp.factorization_pow, Finsupp.single_eq_of_ne hqp, add_zero] at h1
            exact h1.symm
          exact ⟨hqs, hfac_eq ▸ hqm.2⟩
        exact ⟨n, e, ⟨hnT, he5⟩, hmul⟩
    · rw [Finset.sum_image (by simpa [coe_product] using hinj), sum_product, prod_insert hps, ← hT_sum f hf, mul_comm, sum_mul]
      apply sum_congr rfl; intro n hn
      rw [mul_sum]
      apply sum_congr rfl; intro e _
      have hnm := (hT_mem n).mp hn
      have hp_not_n : ¬ p ∣ n := fun hd => hps (hnm.2 p (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)).1
      have hcop : n.Coprime (p ^ e) := ((hp.coprime_iff_not_dvd.mpr hp_not_n).symm).pow_right e
      exact hf.2.2 n (p ^ e) hcop

lemma euler_prod_summable_and_tendsto (h : ℕ → ℝ) (hh : IsMul h)
    (hvan : ∀ p, p.Prime → ∀ e, 5 ≤ e → h (p ^ e) = 0)
    (A0 : ℕ) (hA0 : 1 ≤ A0)
    (hbd : ∃ B > (0 : ℝ), ∀ p : ℕ, p.Prime → ¬ p ∣ A0 →
      ∑ e ∈ Icc 1 4, |h (p ^ e)| * ((p ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ B / ((p : ℝ) * Real.sqrt (p : ℝ))) :
    Summable (fun n : ℕ => |h n| * (n : ℝ) ^ ((1 : ℝ) / 4)) ∧
    Summable (fun n : ℕ => |h n| * (1 + Real.log (n : ℝ)) ^ 3) ∧
    Summable h ∧
    Tendsto (fun P : ℕ => ∏ p ∈ (Icc 1 P).filter Nat.Prime, ∑ e ∈ range 5, h (p ^ e))
      atTop (nhds (∑' n : ℕ, h n)) := by
  obtain ⟨B, hB, hbd_p⟩ := hbd
  let w (n : ℕ) : ℝ := |h n| * (n : ℝ) ^ ((1 : ℝ) / 4)
  have hw_mul : IsMul w := by
    refine ⟨by simp [w, hh.1], by simp [w, hh.2.1], fun a b hcop => ?_⟩
    dsimp [w]
    rw [hh.2.2 a b hcop, abs_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  have hw_nn : ∀ n, 0 ≤ w n := fun n => by dsimp [w]; positivity
  -- Uniform upper bound on finite Euler products of w
  let C_bad : ℝ := ∏ p ∈ A0.primeFactors, ∑ e ∈ range 5, w (p ^ e)
  have hC_bad_nn : 0 ≤ C_bad := Finset.prod_nonneg fun p _ => sum_nonneg fun e _ => hw_nn _
  have hprod_ub : ∀ P : ℕ, ∏ p ∈ (Icc 1 P).filter Nat.Prime, ∑ e ∈ range 5, w (p ^ e) ≤
      C_bad * Real.exp (3 * B) := by
    intro P
    let S := (Icc 1 P).filter Nat.Prime
    let S1 := S.filter (fun p => p ∣ A0)
    let S2 := S.filter (fun p => ¬ p ∣ A0)
    have hsplit : ∏ p ∈ S, ∑ e ∈ range 5, w (p ^ e) =
        (∏ p ∈ S1, ∑ e ∈ range 5, w (p ^ e)) * (∏ p ∈ S2, ∑ e ∈ range 5, w (p ^ e)) :=
      (Finset.prod_filter_mul_prod_filter_not S (fun p => p ∣ A0) _).symm
    rw [hsplit]
    have hge1 : ∀ p, 1 ≤ ∑ e ∈ range 5, w (p ^ e) := by
      intro p
      have h0 : 0 ∈ range 5 := mem_range.mpr (by omega)
      have h1 := Finset.single_le_sum (f := fun e => w (p ^ e)) (fun e _ => hw_nn _) h0
      simpa [w, hh.2.1] using h1
    have hS1_sub : S1 ⊆ A0.primeFactors := by
      intro p hp
      simp only [S1, S, mem_filter, mem_Icc] at hp
      exact Nat.mem_primeFactors.mpr ⟨hp.1.2, hp.2, by omega⟩
    have h1 : ∏ p ∈ S1, ∑ e ∈ range 5, w (p ^ e) ≤ C_bad :=
      prod_le_prod_of_subset_ge_one hS1_sub (fun p _ => hge1 p)
    have h2 : ∏ p ∈ S2, ∑ e ∈ range 5, w (p ^ e) ≤ Real.exp (3 * B) := by
      have hstep : ∀ p ∈ S2, ∑ e ∈ range 5, w (p ^ e) ≤ Real.exp (B / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
        intro p hp
        have hp_pr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
        have hp_ndvd : ¬ p ∣ A0 := (mem_filter.mp hp).2
        have hsplit5 : range 5 = insert 0 (Icc 1 4) := by decide
        rw [hsplit5, sum_insert (by decide), pow_zero, hw_mul.2.1]
        have hle := hbd_p p hp_pr hp_ndvd
        calc 1 + ∑ e ∈ Icc 1 4, w (p ^ e) ≤ 1 + B / ((p : ℝ) * Real.sqrt (p : ℝ)) := by linarith
          _ ≤ Real.exp (B / ((p : ℝ) * Real.sqrt (p : ℝ))) := by linarith [Real.add_one_le_exp (B / ((p : ℝ) * Real.sqrt (p : ℝ)))]
      calc ∏ p ∈ S2, ∑ e ∈ range 5, w (p ^ e)
          ≤ ∏ p ∈ S2, Real.exp (B / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
            Finset.prod_le_prod (fun p _ => by linarith [hge1 p]) hstep
        _ = Real.exp (∑ p ∈ S2, B / ((p : ℝ) * Real.sqrt (p : ℝ))) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (3 * B) := by
            apply Real.exp_le_exp.mpr
            have hsub : S2 ⊆ Icc 1 P := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1
            calc ∑ p ∈ S2, B / ((p : ℝ) * Real.sqrt (p : ℝ))
                ≤ ∑ k ∈ Icc 1 P, B / ((k : ℝ) * Real.sqrt (k : ℝ)) :=
                  sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
              _ = B * ∑ k ∈ Icc 1 P, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
                  rw [mul_sum]; apply sum_congr rfl; intro k _; ring
              _ ≤ B * 3 := mul_le_mul_of_nonneg_left (sum_inv_rpow_three_halves_le P) hB.le
              _ = 3 * B := by ring
    exact mul_le_mul h1 h2 (Finset.prod_nonneg fun p _ => by linarith [hge1 p]) hC_bad_nn
  -- Deduce Summable w
  have hsum_w : Summable w := by
    refine summable_of_sum_range_le hw_nn (c := C_bad * Real.exp (3 * B)) (fun N => ?_)
    obtain ⟨T, hT_mem, hT_sum⟩ := smooth5_euler_prod ((Icc 1 N).filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2)
    have hsub : (range N).filter (fun n => w n ≠ 0) ⊆ T := by
      intro n hn
      simp only [mem_filter, mem_range] at hn
      have hn1 : 1 ≤ n := by
        by_contra h0; push Not at h0; have : n = 0 := by omega
        subst this; exact hn.2 (by simp [w, hh.1])
      rw [hT_mem]
      refine ⟨hn1, fun p hp => ?_⟩
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_le : p ≤ N := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans (by omega)
      refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_pr.pos, hp_le⟩, hp_pr⟩, ?_⟩
      by_contra hgt4; push Not at hgt4
      have h0 : h n = 0 := isMul_eq_zero_of_high_pow hh hvan n hn1 p hp (by omega)
      exact hn.2 (by simp [w, h0])
    calc ∑ n ∈ range N, w n = ∑ n ∈ (range N).filter (fun n => w n ≠ 0), w n := by
            rw [sum_filter_ne_zero]
      _ ≤ ∑ n ∈ T, w n := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hw_nn _)
      _ = ∏ p ∈ (Icc 1 N).filter Nat.Prime, ∑ e ∈ range 5, w (p ^ e) := hT_sum w hw_mul
      _ ≤ C_bad * Real.exp (3 * B) := hprod_ub N
  -- Deduce Summable |h n| * (1 + log n)^3 and Summable h
  have hlog_pow : ∀ n : ℕ, (1 + Real.log (n : ℝ)) ^ 3 ≤ 200000 * (n : ℝ) ^ ((1 : ℝ) / 4) ∨ n = 0 := by
    intro n
    by_cases hn0 : n = 0
    · right; exact hn0
    · left
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have h12 : 0 < (n : ℝ) ^ ((1 : ℝ) / 12) := by positivity
      have hle := Real.log_le_sub_one_of_pos h12
      rw [Real.log_rpow (by linarith)] at hle
      have hlog : Real.log (n : ℝ) ≤ 12 * (n : ℝ) ^ ((1 : ℝ) / 12) := by linarith
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := Real.one_le_rpow hn1 (by norm_num)
      have hsum : 1 + Real.log (n : ℝ) ≤ 13 * (n : ℝ) ^ ((1 : ℝ) / 12) := by linarith
      have hcub : (1 + Real.log (n : ℝ)) ^ 3 ≤ (13 * (n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg hn1]) hsum 3
      have hrhs : (13 * (n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 = 2197 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 12)) 3, ← Real.rpow_mul (by linarith)]
        norm_num
      linarith [show (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) by positivity]
  have hsum_log : Summable (fun n : ℕ => |h n| * (1 + Real.log (n : ℝ)) ^ 3) := by
    refine Summable.of_nonneg_of_le (fun n => by
      by_cases hn0 : n = 0
      · subst hn0; simp [hh.1]
      · have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        positivity) (fun n => ?_) (hsum_w.mul_left 200000)
    rcases hlog_pow n with hle | rfl
    · calc |h n| * (1 + Real.log (n : ℝ)) ^ 3 ≤ |h n| * (200000 * (n : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hle (abs_nonneg _)
        _ = 200000 * w n := by dsimp [w]; ring
    · simp [w, hh.1]
  have hsum_abs : Summable (fun n : ℕ => |h n|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hsum_w
    by_cases hn0 : n = 0
    · subst hn0; simp [w, hh.1]
    · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      calc |h n| = |h n| * 1 := (mul_one _).symm
        _ ≤ |h n| * (n : ℝ) ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hsum_h : Summable h := hsum_abs.of_abs
  -- Euler product converges to tsum h
  have htend : Tendsto (fun P : ℕ => ∏ p ∈ (Icc 1 P).filter Nat.Prime, ∑ e ∈ range 5, h (p ^ e))
      atTop (nhds (∑' n : ℕ, h n)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend_abs := hsum_abs.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at htend_abs
    obtain ⟨M, hM⟩ := htend_abs (ε / 2) (by linarith)
    refine ⟨M, fun P hPM => ?_⟩
    obtain ⟨T, hT_mem, hT_sum⟩ := smooth5_euler_prod ((Icc 1 P).filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2)
    rw [← hT_sum h hh, Real.dist_eq]
    have hsplit_tsum : ∑' n : ℕ, h n - ∑ n ∈ T, h n = ∑' n : ℕ, if n ∈ T then 0 else h n := by
      have h1 : (fun n : ℕ => if n ∈ T then h n else 0) + (fun n : ℕ => if n ∈ T then 0 else h n) = h := by
        ext n; simp only [Pi.add_apply]; split_ifs <;> ring
      have hs1 : Summable (fun n : ℕ => if n ∈ T then h n else 0) :=
        summable_of_ne_finset_zero (s := T) (fun n hn => if_neg hn)
      have hs2 : Summable (fun n : ℕ => if n ∈ T then 0 else h n) :=
        hsum_h.sub hs1 |>.congr fun n => by split_ifs <;> ring
      have hts1 : ∑' n : ℕ, (if n ∈ T then h n else 0) = ∑ n ∈ T, h n := tsum_ite_finset T h
      have hadd := hs1.tsum_add hs2
      rw [hts1] at hadd
      have hsum_eq : (∑' n : ℕ, ((if n ∈ T then h n else 0) + (if n ∈ T then 0 else h n))) = ∑' n : ℕ, h n :=
        tsum_congr fun n => by by_cases hn : n ∈ T <;> simp [hn]
      linarith
    rw [abs_sub_comm, hsplit_tsum]
    have hs2_abs : Summable (fun n : ℕ => |if n ∈ T then 0 else h n|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => by split_ifs <;> simp) hsum_abs
    have hs2_norm : Summable (fun n : ℕ => ‖if n ∈ T then 0 else h n‖) := by
      simpa only [Real.norm_eq_abs] using hs2_abs
    have hle1 : |∑' n : ℕ, if n ∈ T then 0 else h n| ≤ ∑' n : ℕ, |if n ∈ T then 0 else h n| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs2_norm
    have hle2 : ∑' n : ℕ, |if n ∈ T then 0 else h n| ≤ ∑' n : ℕ, if n ∈ range M then 0 else |h n| := by
      refine Summable.tsum_le_tsum (fun n => ?_) hs2_abs ?_
      · by_cases hnT : n ∈ T
        · simp [hnT]; split_ifs <;> positivity
        · simp only [hnT, ↓reduceIte]
          by_cases hnM : n ∈ range M
          · simp only [hnM, ↓reduceIte]
            by_cases hn0 : n = 0
            · subst hn0; simp [hh.1]
            · have hn1 : 1 ≤ n := by omega
              have hnot_in : ¬ (1 ≤ n ∧ ∀ p ∈ n.primeFactors, p ∈ (Icc 1 P).filter Nat.Prime ∧ n.factorization p ≤ 4) :=
                fun hc => hnT ((hT_mem n).mpr hc)
              push Not at hnot_in
              obtain ⟨p, hp, hbad⟩ := hnot_in hn1
              have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
              have hp_le : p ≤ P := (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)).trans (by have := mem_range.mp hnM; omega)
              have h5 : 5 ≤ n.factorization p := by
                have hgt4 := hbad (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_pr.pos, hp_le⟩, hp_pr⟩)
                omega
              simp [isMul_eq_zero_of_high_pow hh hvan n hn1 p hp h5]
          · simp [hnM]
      · exact Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> simp) hsum_abs
    have htail_eq : ∑' n : ℕ, (if n ∈ range M then 0 else |h n|) = ∑' n : ℕ, |h n| - ∑ n ∈ range M, |h n| := by
      have hs1 : Summable (fun n : ℕ => if n ∈ range M then |h n| else 0) :=
        summable_of_ne_finset_zero (s := range M) (fun n hn => if_neg hn)
      have hs2 : Summable (fun n : ℕ => if n ∈ range M then 0 else |h n|) :=
        Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> simp) hsum_abs
      have hadd := hs1.tsum_add hs2
      rw [tsum_ite_finset (range M) (fun n => |h n|)] at hadd
      have hsum_eq : (∑' n : ℕ, ((if n ∈ range M then |h n| else 0) + (if n ∈ range M then 0 else |h n|))) = ∑' n : ℕ, |h n| :=
        tsum_congr fun n => by by_cases hn : n ∈ range M <;> simp [hn]
      linarith
    have hM_bd := hM M le_rfl
    rw [Real.dist_eq, abs_sub_comm] at hM_bd
    have hnonneg : 0 ≤ ∑' n : ℕ, |h n| - ∑ n ∈ range M, |h n| := by
      rw [← htail_eq]; exact tsum_nonneg (fun n => by split_ifs <;> positivity)
    rw [abs_of_nonneg hnonneg] at hM_bd
    linarith
  exact ⟨hsum_w, hsum_log, hsum_h, htend⟩

/-! ### 11. The three GGPY sieve multiplicative functions `g1`, `g2`, `g3` -/

def g1 (A0 n : ℕ) : ℝ :=
  if Squarefree n ∧ n.Coprime A0 then (1 : ℝ) / (n.totient : ℝ) else 0

def g2 (A0 n : ℕ) : ℝ :=
  if Squarefree n ∧ n.Coprime A0 then ∏ p ∈ n.primeFactors, (2 : ℝ) / ((p : ℝ) - 3) else 0

def g3 (A0 n : ℕ) : ℝ :=
  if Squarefree n ∧ n.Coprime A0 then ∏ p ∈ n.primeFactors, (3 : ℝ) / ((p : ℝ) - 3) else 0

def h1 (A0 : ℕ) : ℕ → ℝ := dconv (g1 A0) muDiv1
def h2 (A0 : ℕ) : ℕ → ℝ := dconv (g2 A0) muDiv2
def h3 (A0 : ℕ) : ℕ → ℝ := dconv (g3 A0) muDiv3

lemma g1_isMul (A0 : ℕ) : IsMul (g1 A0) := by
  refine ⟨by simp [g1], by simp [g1], fun a b hcop => ?_⟩
  by_cases ha0 : a = 0
  · subst ha0; simp [g1]
  by_cases hb0 : b = 0
  · subst hb0; simp [g1]
  simp only [g1, Nat.squarefree_mul hcop, Nat.coprime_mul_iff_left]
  by_cases h : (Squarefree a ∧ Squarefree b) ∧ (a.Coprime A0 ∧ b.Coprime A0)
  · rw [if_pos h, if_pos ⟨h.1.1, h.2.1⟩, if_pos ⟨h.1.2, h.2.2⟩, Nat.totient_mul hcop, Nat.cast_mul]; ring
  · rw [if_neg h]
    split_ifs with h1 h2
    · exact absurd ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩ h
    · ring
    · ring
    · ring

lemma g2_isMul (A0 : ℕ) : IsMul (g2 A0) := by
  refine ⟨by simp [g2], by simp [g2], fun a b hcop => ?_⟩
  by_cases ha0 : a = 0
  · subst ha0; simp [g2]
  by_cases hb0 : b = 0
  · subst hb0; simp [g2]
  simp only [g2, Nat.squarefree_mul hcop, Nat.coprime_mul_iff_left]
  by_cases h : (Squarefree a ∧ Squarefree b) ∧ (a.Coprime A0 ∧ b.Coprime A0)
  · rw [if_pos h, if_pos ⟨h.1.1, h.2.1⟩, if_pos ⟨h.1.2, h.2.2⟩,
        Nat.primeFactors_mul ha0 hb0, Finset.prod_union hcop.disjoint_primeFactors]
  · rw [if_neg h]
    split_ifs with h1 h2
    · exact absurd ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩ h
    · ring
    · ring
    · ring

lemma g3_isMul (A0 : ℕ) : IsMul (g3 A0) := by
  refine ⟨by simp [g3], by simp [g3], fun a b hcop => ?_⟩
  by_cases ha0 : a = 0
  · subst ha0; simp [g3]
  by_cases hb0 : b = 0
  · subst hb0; simp [g3]
  simp only [g3, Nat.squarefree_mul hcop, Nat.coprime_mul_iff_left]
  by_cases h : (Squarefree a ∧ Squarefree b) ∧ (a.Coprime A0 ∧ b.Coprime A0)
  · rw [if_pos h, if_pos ⟨h.1.1, h.2.1⟩, if_pos ⟨h.1.2, h.2.2⟩,
        Nat.primeFactors_mul ha0 hb0, Finset.prod_union hcop.disjoint_primeFactors]
  · rw [if_neg h]
    split_ifs with h1 h2
    · exact absurd ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩ h
    · ring
    · ring
    · ring

lemma g1_prime_pow (A0 : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    g1 A0 (p ^ e) = if e = 0 then 1 else if e = 1 ∧ ¬ p ∣ A0 then 1 / ((p : ℝ) - 1) else 0 := by
  match e with
  | 0 => simp [g1]
  | 1 =>
    by_cases h : p ∣ A0 <;>
      simp [g1, hp.squarefree, hp.coprime_iff_not_dvd, h, Nat.totient_prime hp, Nat.cast_sub hp.one_le]
  | e + 2 =>
    have hnot : ¬ Squarefree (p ^ (e + 2)) := fun hsf => hp.not_isUnit (hsf p ⟨p ^ e, by ring⟩)
    simp [g1, hnot]

lemma g2_prime_pow (A0 : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    g2 A0 (p ^ e) = if e = 0 then 1 else if e = 1 ∧ ¬ p ∣ A0 then 2 / ((p : ℝ) - 3) else 0 := by
  match e with
  | 0 => simp [g2]
  | 1 =>
    simp only [pow_one, g2, hp.squarefree, true_and, hp.coprime_iff_not_dvd, show (1 : ℕ) ≠ 0 by decide,
      ↓reduceIte, hp.primeFactors, prod_singleton]
  | e + 2 =>
    have hnot : ¬ Squarefree (p ^ (e + 2)) := fun hsf => hp.not_isUnit (hsf p ⟨p ^ e, by ring⟩)
    simp [g2, hnot]

lemma g3_prime_pow (A0 : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    g3 A0 (p ^ e) = if e = 0 then 1 else if e = 1 ∧ ¬ p ∣ A0 then 3 / ((p : ℝ) - 3) else 0 := by
  match e with
  | 0 => simp [g3]
  | 1 =>
    simp only [pow_one, g3, hp.squarefree, true_and, hp.coprime_iff_not_dvd, show (1 : ℕ) ≠ 0 by decide,
      ↓reduceIte, hp.primeFactors, prod_singleton]
  | e + 2 =>
    have hnot : ¬ Squarefree (p ^ (e + 2)) := fun hsf => hp.not_isUnit (hsf p ⟨p ^ e, by ring⟩)
    simp [g3, hnot]

lemma prime_ge_five_of_not_dvd_six {A0 p : ℕ} (h6 : 6 ∣ A0) (hp : p.Prime) (hnd : ¬ p ∣ A0) : 5 ≤ p := by
  have hp2 : 2 ≤ p := hp.two_le
  by_contra hlt
  have hcases : p = 2 ∨ p = 3 ∨ p = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact hnd ((by decide : 2 ∣ 6).trans h6)
  · exact hnd ((by decide : 3 ∣ 6).trans h6)
  · exact absurd hp (by decide)

lemma h1_euler_props {A0 : ℕ} (hA0 : 1 ≤ A0) :
    IsMul (h1 A0) ∧
    (∀ p, p.Prime → ∀ e, 5 ≤ e → h1 A0 (p ^ e) = 0) ∧
    (∀ p, p.Prime → ∑ e ∈ range 5, h1 A0 (p ^ e) = if p ∣ A0 then 1 - 1 / (p : ℝ) else 1) ∧
    Summable (fun n : ℕ => |h1 A0 n| * (1 + Real.log (n : ℝ)) ^ 3) ∧
    Summable (h1 A0) ∧
    ∑' n : ℕ, h1 A0 n = (A0.totient : ℝ) / (A0 : ℝ) := by
  have hmul : IsMul (h1 A0) := dconv_isMul (g1_isMul A0) muDiv_isMul
  have hpp : ∀ p, p.Prime → ∀ e, h1 A0 (p ^ e) =
      if e = 0 then 1
      else if e = 1 then (if ¬ p ∣ A0 then 1 / ((p : ℝ) - 1) else 0) - 1 / (p : ℝ)
      else if e = 2 then -(if ¬ p ∣ A0 then 1 / ((p : ℝ) - 1) else 0) / (p : ℝ)
      else 0 := by
    intro p hp e
    unfold h1 muDiv1
    rw [dconv_prime_pow (g1 A0) muDiv hp e]
    match e with
    | 0 => simp [g1, muDiv]
    | 1 => by_cases hd : p ∣ A0 <;> simp [Finset.sum_range_succ, g1_prime_pow A0 hp, muDiv_prime_pow hp, hd] <;> ring
    | 2 => by_cases hd : p ∣ A0 <;> simp [Finset.sum_range_succ, g1_prime_pow A0 hp, muDiv_prime_pow hp, hd] <;> ring
    | e + 3 =>
      simp only [show e + 3 ≠ 0 by omega, show e + 3 ≠ 1 by omega, show e + 3 ≠ 2 by omega, ↓reduceIte]
      apply Finset.sum_eq_zero; intro j hj
      have hje : j ≤ e + 3 := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [g1_prime_pow A0 hp j, muDiv_prime_pow hp (e + 3 - j)]
      by_cases hj1 : j ≤ 1
      · simp [show e + 3 - j ≠ 0 by omega, show e + 3 - j ≠ 1 by omega]
      · simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
  have hvan : ∀ p, p.Prime → ∀ e, 5 ≤ e → h1 A0 (p ^ e) = 0 := fun p hp e he => by
    rw [hpp p hp e]; simp [show e ≠ 0 by omega, show e ≠ 1 by omega, show e ≠ 2 by omega]
  have hsum5 : ∀ p, p.Prime → ∑ e ∈ range 5, h1 A0 (p ^ e) = if p ∣ A0 then 1 - 1 / (p : ℝ) else 1 := by
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, hpp p hp 0, hpp p hp 1, hpp p hp 2, hpp p hp 3, hpp p hp 4]
    by_cases hd : p ∣ A0
    · simp only [hd, not_true_eq_false, ↓reduceIte, OfNat.one_ne_ofNat, Nat.reduceEqDiff]; ring
    · simp only [hd, not_false_eq_true, ↓reduceIte, OfNat.one_ne_ofNat, Nat.reduceEqDiff]
      field_simp [hp0, hpm1]; ring
  have hbd : ∃ B > (0 : ℝ), ∀ p : ℕ, p.Prime → ¬ p ∣ A0 →
      ∑ e ∈ Icc 1 4, |h1 A0 (p ^ e)| * ((p ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ B / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    refine ⟨8, by norm_num, fun p hp hnd => ?_⟩
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hb1 : |h1 A0 (p ^ 1)| ≤ 2 / ((p : ℝ) ^ 2) := by
      rw [hpp p hp 1]; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hnd, not_false_eq_true]
      have heq : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        field_simp [hp0.ne', hpm1_pos.ne']; ring
      rw [heq, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hb2 : |h1 A0 (p ^ 2)| ≤ 2 / ((p : ℝ) ^ 2) := by
      rw [hpp p hp 2]; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hnd, not_false_eq_true]
      rw [abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1)), abs_of_nonneg hp0.le,
          div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hb3 : h1 A0 (p ^ 3) = 0 := by rw [hpp p hp 3]; simp
    have hb4 : h1 A0 (p ^ 4) = 0 := by rw [hpp p hp 4]; simp
    have hsum4 : ∑ e ∈ Icc 1 4, |h1 A0 (p ^ e)| * ((p ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / 4) =
        |h1 A0 (p ^ 1)| * ((p ^ 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) +
        |h1 A0 (p ^ 2)| * ((p ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [show Icc 1 4 = {1, 2, 3, 4} by decide]
      simp [sum_insert, sum_singleton, hb3, hb4]
    rw [hsum4]
    have hp14 : ((p ^ 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (p : ℝ) := by
      rw [pow_one, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hp24 : ((p ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (p : ℝ) := by
      rw [Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp0.le]; norm_num
    have hsq := Real.mul_self_sqrt hp0.le
    have hsk : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    have ht1 : |h1 A0 (p ^ 1)| * ((p ^ 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      calc _ ≤ (2 / ((p : ℝ) ^ 2)) * Real.sqrt (p : ℝ) := mul_le_mul hb1 hp14 (by positivity) (by positivity)
        _ = 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by field_simp; nlinarith
    have ht2 : |h1 A0 (p ^ 2)| * ((p ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      rw [hp24]
      calc _ ≤ (2 / ((p : ℝ) ^ 2)) * Real.sqrt (p : ℝ) := mul_le_mul_of_nonneg_right hb2 (Real.sqrt_nonneg _)
        _ = 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by field_simp; nlinarith
    have hadd : (2 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) + 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 8 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  obtain ⟨_, hsum_log, hsum_h, htend⟩ := euler_prod_summable_and_tendsto (h1 A0) hmul hvan A0 hA0 hbd
  have hconst : ∀ P, A0 ≤ P →
      ∏ p ∈ (Icc 1 P).filter Nat.Prime, ∑ e ∈ range 5, h1 A0 (p ^ e) = (A0.totient : ℝ) / (A0 : ℝ) := by
    intro P hPA
    have hrew : ∏ p ∈ (Icc 1 P).filter Nat.Prime, ∑ e ∈ range 5, h1 A0 (p ^ e) =
        ∏ p ∈ A0.primeFactors, (1 - 1 / (p : ℝ)) := by
      rw [prod_congr rfl (fun p hp => hsum5 p (mem_filter.mp hp).2)]
      symm
      calc ∏ p ∈ A0.primeFactors, (1 - 1 / (p : ℝ))
          = ∏ p ∈ A0.primeFactors, (if p ∣ A0 then 1 - 1 / (p : ℝ) else 1) := by
              apply prod_congr rfl; intro p hp; rw [if_pos (Nat.dvd_of_mem_primeFactors hp)]
        _ = ∏ p ∈ (Icc 1 P).filter Nat.Prime, (if p ∣ A0 then 1 - 1 / (p : ℝ) else 1) := by
              refine prod_subset ?_ ?_
              · intro p hp
                have hp_pr := Nat.prime_of_mem_primeFactors hp
                have hp_le := Nat.le_of_dvd hA0 (Nat.dvd_of_mem_primeFactors hp)
                exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_pr.pos, hp_le.trans hPA⟩, hp_pr⟩
              · intro p hp hnot
                have hp_pr := (mem_filter.mp hp).2
                have hnd : ¬ p ∣ A0 := fun hd => hnot (Nat.mem_primeFactors.mpr ⟨hp_pr, hd, by omega⟩)
                rw [if_neg hnd]
    rw [hrew]
    have htot := Nat.totient_eq_mul_prod_factors A0
    have htotR : (A0.totient : ℝ) = (A0 : ℝ) * ∏ p ∈ A0.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have hq := congrArg (fun x : ℚ => (x : ℝ)) htot
      simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv, Rat.cast_natCast] using hq
    have hA0ne : (A0 : ℝ) ≠ 0 := by exact_mod_cast (by omega : A0 ≠ 0)
    rw [htotR, mul_div_cancel_left₀ _ hA0ne]
    apply prod_congr rfl; intro p _; rw [one_div]
  have htend_const : Tendsto (fun P : ℕ => ∏ p ∈ (Icc 1 P).filter Nat.Prime, ∑ e ∈ range 5, h1 A0 (p ^ e))
      atTop (nhds ((A0.totient : ℝ) / (A0 : ℝ))) :=
    tendsto_atTop_of_eventually_const hconst
  exact ⟨hmul, hvan, hsum5, hsum_log, hsum_h, tendsto_nhds_unique htend htend_const⟩

lemma h2_euler_props {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    IsMul (h2 A0) ∧
    (∀ p, p.Prime → ∑ e ∈ range 5, h2 A0 (p ^ e) =
      if p ∣ A0 then (1 - 1 / (p : ℝ)) ^ 2 else ((p : ℝ) - 1) ^ 3 / ((p : ℝ) ^ 2 * ((p : ℝ) - 3))) ∧
    Summable (fun n : ℕ => |h2 A0 n| * (1 + Real.log (n : ℝ)) ^ 3) ∧
    Summable (h2 A0) ∧
    Tendsto (fun P : ℕ => ∏ p ∈ (Icc 1 P).filter Nat.Prime, ∑ e ∈ range 5, h2 A0 (p ^ e))
      atTop (nhds (∑' n : ℕ, h2 A0 n)) := by
  have hmul2 : IsMul (h2 A0) := dconv_isMul (g2_isMul A0) (dconv_isMul muDiv_isMul muDiv_isMul)
  have hpp2 : ∀ p, p.Prime → ∀ e, h2 A0 (p ^ e) =
      let g := if ¬ p ∣ A0 then 2 / ((p : ℝ) - 3) else 0
      if e = 0 then 1
      else if e = 1 then g - 2 / (p : ℝ)
      else if e = 2 then 1 / ((p : ℝ) ^ 2) - 2 * g / (p : ℝ)
      else if e = 3 then g / ((p : ℝ) ^ 2)
      else 0 := by
    intro p hp e
    unfold h2
    rw [dconv_prime_pow (g2 A0) muDiv2 hp e]
    match e with
    | 0 => simp [g2, muDiv2, dconv, muDiv]
    | 1 => by_cases hd : p ∣ A0 <;> simp [Finset.sum_range_succ, g2_prime_pow A0 hp, muDiv2_prime_pow hp, hd] <;> ring
    | 2 => by_cases hd : p ∣ A0 <;> simp [Finset.sum_range_succ, g2_prime_pow A0 hp, muDiv2_prime_pow hp, hd] <;> ring
    | 3 => by_cases hd : p ∣ A0 <;> simp [Finset.sum_range_succ, g2_prime_pow A0 hp, muDiv2_prime_pow hp, hd] <;> ring
    | e + 4 =>
      simp only [show e + 4 ≠ 0 by omega, show e + 4 ≠ 1 by omega, show e + 4 ≠ 2 by omega,
        show e + 4 ≠ 3 by omega, ↓reduceIte]
      apply Finset.sum_eq_zero; intro j hj
      have hje : j ≤ e + 4 := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [g2_prime_pow A0 hp j, muDiv2_prime_pow hp (e + 4 - j)]
      by_cases hj1 : j ≤ 1
      · simp [show e + 4 - j ≠ 0 by omega, show e + 4 - j ≠ 1 by omega, show e + 4 - j ≠ 2 by omega]
      · simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
  have hvan2 : ∀ p, p.Prime → ∀ e, 5 ≤ e → h2 A0 (p ^ e) = 0 := fun p hp e he => by
    rw [hpp2 p hp e]; simp [show e ≠ 0 by omega, show e ≠ 1 by omega, show e ≠ 2 by omega, show e ≠ 3 by omega]
  have hsum2 : ∀ p, p.Prime → ∑ e ∈ range 5, h2 A0 (p ^ e) =
      if p ∣ A0 then (1 - 1 / (p : ℝ)) ^ 2 else ((p : ℝ) - 1) ^ 3 / ((p : ℝ) ^ 2 * ((p : ℝ) - 3)) := by
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, hpp2 p hp 0, hpp2 p hp 1, hpp2 p hp 2, hpp2 p hp 3, hpp2 p hp 4]
    by_cases hd : p ∣ A0
    · simp only [hd, not_true_eq_false, ↓reduceIte, OfNat.one_ne_ofNat, Nat.reduceEqDiff]
      field_simp [hp0]; ring
    · have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast prime_ge_five_of_not_dvd_six h6 hp hd
      have hpm3 : (p : ℝ) - 3 ≠ 0 := by linarith
      simp only [hd, not_false_eq_true, ↓reduceIte, OfNat.one_ne_ofNat, Nat.reduceEqDiff]
      field_simp [hp0, hpm3]; ring
  have hbd2 : ∃ B > (0 : ℝ), ∀ p : ℕ, p.Prime → ¬ p ∣ A0 →
      ∑ e ∈ Icc 1 4, |h2 A0 (p ^ e)| * ((p ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ B / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    refine ⟨40, by norm_num, fun p hp hnd => ?_⟩
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast prime_ge_five_of_not_dvd_six h6 hp hnd
    have hp0 : (0 : ℝ) < p := by linarith
    have hpm3_pos : (0 : ℝ) < (p : ℝ) - 3 := by linarith
    have hb1 : |h2 A0 (p ^ 1)| ≤ 15 / ((p : ℝ) ^ 2) := by
      rw [hpp2 p hp 1]; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hnd, not_false_eq_true]
      have heq : 2 / ((p : ℝ) - 3) - 2 / (p : ℝ) = 6 / ((p : ℝ) * ((p : ℝ) - 3)) := by
        field_simp [hp0.ne', hpm3_pos.ne']; ring
      rw [heq, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hb2 : |h2 A0 (p ^ 2)| ≤ 11 / ((p : ℝ) ^ 2) := by
      rw [hpp2 p hp 2]; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hnd, not_false_eq_true]
      have htri := abs_sub (1 / ((p : ℝ) ^ 2)) (2 * (2 / ((p : ℝ) - 3)) / (p : ℝ))
      have ha1 : |1 / ((p : ℝ) ^ 2)| = 1 / ((p : ℝ) ^ 2) := abs_of_nonneg (by positivity)
      have ha2 : |2 * (2 / ((p : ℝ) - 3)) / (p : ℝ)| ≤ 10 / ((p : ℝ) ^ 2) := by
        rw [abs_of_nonneg (by positivity)]
        have heq : 2 * (2 / ((p : ℝ) - 3)) / (p : ℝ) = 4 / (((p : ℝ) - 3) * (p : ℝ)) := by field_simp [hp0.ne', hpm3_pos.ne']; ring
        rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hadd : (1 : ℝ) / ((p : ℝ) ^ 2) + 10 / ((p : ℝ) ^ 2) = 11 / ((p : ℝ) ^ 2) := by rw [← add_div]; norm_num
      linarith
    have hb3 : |h2 A0 (p ^ 3)| ≤ 5 / ((p : ℝ) ^ 3) := by
      rw [hpp2 p hp 3]; simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, hnd, not_false_eq_true]
      rw [abs_of_nonneg (by positivity), div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hb4 : h2 A0 (p ^ 4) = 0 := by rw [hpp2 p hp 4]; simp
    have hsum4 : ∑ e ∈ Icc 1 4, |h2 A0 (p ^ e)| * ((p ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / 4) =
        |h2 A0 (p ^ 1)| * ((p ^ 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) +
        |h2 A0 (p ^ 2)| * ((p ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) +
        |h2 A0 (p ^ 3)| * ((p ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [show Icc 1 4 = {1, 2, 3, 4} by decide]
      simp [sum_insert, sum_singleton, hb4]; ring
    rw [hsum4]
    have hp14 : ((p ^ 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (p : ℝ) := by
      rw [pow_one, Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hp24 : ((p ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (p : ℝ) := by
      rw [Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp0.le]; norm_num
    have hp34 : ((p ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (p : ℝ) * Real.sqrt (p : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul hp0.le]
      have h1 : (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hp0.le (by norm_num)]; norm_num
      rw [h1]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hsq := Real.mul_self_sqrt hp0.le
    have hsk : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    have ht1 : |h2 A0 (p ^ 1)| * ((p ^ 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 15 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      calc _ ≤ (15 / ((p : ℝ) ^ 2)) * Real.sqrt (p : ℝ) := mul_le_mul hb1 hp14 (by positivity) (by positivity)
        _ = 15 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by field_simp; nlinarith
    have ht2 : |h2 A0 (p ^ 2)| * ((p ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 11 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      rw [hp24]
      calc _ ≤ (11 / ((p : ℝ) ^ 2)) * Real.sqrt (p : ℝ) := mul_le_mul_of_nonneg_right hb2 (Real.sqrt_nonneg _)
        _ = 11 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by field_simp; nlinarith
    have ht3 : |h2 A0 (p ^ 3)| * ((p ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 5 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      calc _ ≤ (5 / ((p : ℝ) ^ 3)) * ((p : ℝ) * Real.sqrt (p : ℝ)) := mul_le_mul hb3 hp34 (by positivity) (by positivity)
        _ = 5 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by field_simp; nlinarith
    have hadd : (15 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) + 11 / ((p : ℝ) * Real.sqrt (p : ℝ)) + 5 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 40 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  obtain ⟨_, hlog2, hsum_h2, htend2⟩ := euler_prod_summable_and_tendsto (h2 A0) hmul2 hvan2 A0 hA0 hbd2
  exact ⟨hmul2, hsum2, hlog2, hsum_h2, htend2⟩

set_option maxHeartbeats 800000 in
lemma h3_euler_props {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    IsMul (h3 A0) ∧
    (∀ p, p.Prime → ∑ e ∈ range 5, h3 A0 (p ^ e) =
      if p ∣ A0 then (1 - 1 / (p : ℝ)) ^ 3 else ((p : ℝ) - 1) ^ 3 / ((p : ℝ) ^ 2 * ((p : ℝ) - 3))) ∧
    Summable (fun n : ℕ => |h3 A0 n| * (1 + Real.log (n : ℝ)) ^ 3) ∧
    Summable (h3 A0) ∧
    Tendsto (fun P : ℕ => ∏ p ∈ (Icc 1 P).filter Nat.Prime, ∑ e ∈ range 5, h3 A0 (p ^ e))
      atTop (nhds (∑' n : ℕ, h3 A0 n)) := by
  have hmul3 : IsMul (h3 A0) := dconv_isMul (g3_isMul A0) (dconv_isMul muDiv_isMul (dconv_isMul muDiv_isMul muDiv_isMul))
  have hpp3 : ∀ p, p.Prime → ∀ e, h3 A0 (p ^ e) =
      let g := if ¬ p ∣ A0 then 3 / ((p : ℝ) - 3) else 0
      if e = 0 then 1
      else if e = 1 then g - 3 / (p : ℝ)
      else if e = 2 then 3 / ((p : ℝ) ^ 2) - 3 * g / (p : ℝ)
      else if e = 3 then 3 * g / ((p : ℝ) ^ 2) - 1 / ((p : ℝ) ^ 3)
      else if e = 4 then -g / ((p : ℝ) ^ 3)
      else 0 := by
    intro p hp e
    unfold h3
    rw [dconv_prime_pow (g3 A0) muDiv3 hp e]
    match e with
    | 0 => simp [g3, muDiv3, muDiv2, dconv, muDiv]
    | 1 => by_cases hd : p ∣ A0 <;> simp [Finset.sum_range_succ, g3_prime_pow A0 hp, muDiv3_prime_pow hp, hd] <;> ring
    | 2 => by_cases hd : p ∣ A0 <;> simp [Finset.sum_range_succ, g3_prime_pow A0 hp, muDiv3_prime_pow hp, hd] <;> ring
    | 3 => by_cases hd : p ∣ A0 <;> simp [Finset.sum_range_succ, g3_prime_pow A0 hp, muDiv3_prime_pow hp, hd] <;> ring
    | 4 => by_cases hd : p ∣ A0 <;> simp [Finset.sum_range_succ, g3_prime_pow A0 hp, muDiv3_prime_pow hp, hd] <;> ring
    | e + 5 =>
      simp only [show e + 5 ≠ 0 by omega, show e + 5 ≠ 1 by omega, show e + 5 ≠ 2 by omega,
        show e + 5 ≠ 3 by omega, show e + 5 ≠ 4 by omega, ↓reduceIte]
      apply Finset.sum_eq_zero; intro j hj
      have hje : j ≤ e + 5 := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [g3_prime_pow A0 hp j, muDiv3_prime_pow hp (e + 5 - j)]
      by_cases hj1 : j ≤ 1
      · simp [show e + 5 - j ≠ 0 by omega, show e + 5 - j ≠ 1 by omega, show e + 5 - j ≠ 2 by omega,
          show e + 5 - j ≠ 3 by omega]
      · simp [show j ≠ 0 by omega, show j ≠ 1 by omega]
  have hvan3 : ∀ p, p.Prime → ∀ e, 5 ≤ e → h3 A0 (p ^ e) = 0 := fun p hp e he => by
    rw [hpp3 p hp e]
    simp [show e ≠ 0 by omega, show e ≠ 1 by omega, show e ≠ 2 by omega, show e ≠ 3 by omega, show e ≠ 4 by omega]
  have hsum3 : ∀ p, p.Prime → ∑ e ∈ range 5, h3 A0 (p ^ e) =
      if p ∣ A0 then (1 - 1 / (p : ℝ)) ^ 3 else ((p : ℝ) - 1) ^ 3 / ((p : ℝ) ^ 2 * ((p : ℝ) - 3)) := by
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, hpp3 p hp 0, hpp3 p hp 1, hpp3 p hp 2, hpp3 p hp 3, hpp3 p hp 4]
    by_cases hd : p ∣ A0
    · simp only [hd, not_true_eq_false, ↓reduceIte, OfNat.one_ne_ofNat, Nat.reduceEqDiff]
      field_simp [hp0]; ring
    · have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast prime_ge_five_of_not_dvd_six h6 hp hd
      have hpm3 : (p : ℝ) - 3 ≠ 0 := by linarith
      simp only [hd, not_false_eq_true, ↓reduceIte, OfNat.one_ne_ofNat, Nat.reduceEqDiff]
      field_simp [hp0, hpm3]; ring
  have hbd3 : ∃ B > (0 : ℝ), ∀ p : ℕ, p.Prime → ¬ p ∣ A0 →
      ∑ e ∈ Icc 1 4, |h3 A0 (p ^ e)| * ((p ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ B / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    refine ⟨100, by norm_num, fun p hp hnd => ?_⟩
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast prime_ge_five_of_not_dvd_six h6 hp hnd
    have hp0 : (0 : ℝ) < p := by linarith
    have hpm3_pos : (0 : ℝ) < (p : ℝ) - 3 := by linarith
    have hb1 : |h3 A0 (p ^ 1)| ≤ 23 / ((p : ℝ) ^ 2) := by
      rw [hpp3 p hp 1]; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hnd, not_false_eq_true]
      have heq : 3 / ((p : ℝ) - 3) - 3 / (p : ℝ) = 9 / ((p : ℝ) * ((p : ℝ) - 3)) := by
        field_simp [hp0.ne', hpm3_pos.ne']; ring
      rw [heq, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hb2 : |h3 A0 (p ^ 2)| ≤ 27 / ((p : ℝ) ^ 2) := by
      rw [hpp3 p hp 2]; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hnd, not_false_eq_true]
      have htri := abs_sub (3 / ((p : ℝ) ^ 2)) (3 * (3 / ((p : ℝ) - 3)) / (p : ℝ))
      have ha1 : |3 / ((p : ℝ) ^ 2)| = 3 / ((p : ℝ) ^ 2) := abs_of_nonneg (by positivity)
      have ha2 : |3 * (3 / ((p : ℝ) - 3)) / (p : ℝ)| ≤ 24 / ((p : ℝ) ^ 2) := by
        rw [abs_of_nonneg (by positivity)]
        have heq : 3 * (3 / ((p : ℝ) - 3)) / (p : ℝ) = 9 / (((p : ℝ) - 3) * (p : ℝ)) := by field_simp [hp0.ne', hpm3_pos.ne']; ring
        rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hadd : (3 : ℝ) / ((p : ℝ) ^ 2) + 24 / ((p : ℝ) ^ 2) = 27 / ((p : ℝ) ^ 2) := by rw [← add_div]; norm_num
      linarith
    have hb3 : |h3 A0 (p ^ 3)| ≤ 25 / ((p : ℝ) ^ 3) := by
      rw [hpp3 p hp 3]; simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, hnd, not_false_eq_true]
      have htri := abs_sub (3 * (3 / ((p : ℝ) - 3)) / ((p : ℝ) ^ 2)) (1 / ((p : ℝ) ^ 3))
      have ha2 : |1 / ((p : ℝ) ^ 3)| = 1 / ((p : ℝ) ^ 3) := abs_of_nonneg (by positivity)
      have ha1 : |3 * (3 / ((p : ℝ) - 3)) / ((p : ℝ) ^ 2)| ≤ 24 / ((p : ℝ) ^ 3) := by
        rw [abs_of_nonneg (by positivity)]
        have heq : 3 * (3 / ((p : ℝ) - 3)) / ((p : ℝ) ^ 2) = 9 / (((p : ℝ) - 3) * (p : ℝ) ^ 2) := by field_simp [hp0.ne', hpm3_pos.ne']; ring
        rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hadd : (24 : ℝ) / ((p : ℝ) ^ 3) + 1 / ((p : ℝ) ^ 3) = 25 / ((p : ℝ) ^ 3) := by rw [← add_div]; norm_num
      linarith
    have hb4 : |h3 A0 (p ^ 4)| ≤ 8 / ((p : ℝ) ^ 4) := by
      rw [hpp3 p hp 4]; simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, hnd, not_false_eq_true]
      rw [abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / ((p : ℝ) - 3)), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 3),
          div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3p : 3 * (p : ℝ) ≤ 8 * ((p : ℝ) - 3) := by linarith
      have hmul := mul_le_mul_of_nonneg_right h3p (pow_nonneg hp0.le 3)
      nlinarith
    have hsum4 : ∑ e ∈ Icc 1 4, |h3 A0 (p ^ e)| * ((p ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / 4) =
        |h3 A0 (p ^ 1)| * ((p ^ 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) +
        |h3 A0 (p ^ 2)| * ((p ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) +
        |h3 A0 (p ^ 3)| * ((p ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) +
        |h3 A0 (p ^ 4)| * ((p ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [show Icc 1 4 = {1, 2, 3, 4} by decide]
      simp [sum_insert, sum_singleton]; ring
    rw [hsum4]
    have hp14 : ((p ^ 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (p : ℝ) := by
      rw [pow_one, Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hp24 : ((p ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (p : ℝ) := by
      rw [Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp0.le]; norm_num
    have hp34 : ((p ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ (p : ℝ) * Real.sqrt (p : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul hp0.le]
      have h1 : (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hp0.le (by norm_num)]; norm_num
      rw [h1]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hp44 : ((p ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) = (p : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) 4, ← Real.rpow_mul hp0.le]; norm_num
    have hsq := Real.mul_self_sqrt hp0.le
    have hsk : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    have ht1 : |h3 A0 (p ^ 1)| * ((p ^ 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 23 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      calc _ ≤ (23 / ((p : ℝ) ^ 2)) * Real.sqrt (p : ℝ) := mul_le_mul hb1 hp14 (by positivity) (by positivity)
        _ = 23 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by field_simp; nlinarith
    have ht2 : |h3 A0 (p ^ 2)| * ((p ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 27 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      rw [hp24]
      calc _ ≤ (27 / ((p : ℝ) ^ 2)) * Real.sqrt (p : ℝ) := mul_le_mul_of_nonneg_right hb2 (Real.sqrt_nonneg _)
        _ = 27 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by field_simp; nlinarith
    have ht3 : |h3 A0 (p ^ 3)| * ((p ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 25 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      calc _ ≤ (25 / ((p : ℝ) ^ 3)) * ((p : ℝ) * Real.sqrt (p : ℝ)) := mul_le_mul hb3 hp34 (by positivity) (by positivity)
        _ = 25 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by field_simp; nlinarith
    have ht4 : |h3 A0 (p ^ 4)| * ((p ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤ 8 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      rw [hp44]
      have hsq_le : Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ 2 := by
        have : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
        nlinarith
      calc _ ≤ (8 / ((p : ℝ) ^ 4)) * (p : ℝ) := mul_le_mul_of_nonneg_right hb4 hp0.le
        _ = 8 / ((p : ℝ) ^ 3) := by field_simp
        _ ≤ 8 / ((p : ℝ) * Real.sqrt (p : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hsq_le hp0.le])
    have hadd : (23 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) + 27 / ((p : ℝ) * Real.sqrt (p : ℝ)) + 25 / ((p : ℝ) * Real.sqrt (p : ℝ)) + 8 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 100 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      rw [← add_div, ← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith [ht1, ht2, ht3, ht4, hadd]
  obtain ⟨_, hlog3, hsum_h3, htend3⟩ := euler_prod_summable_and_tendsto (h3 A0) hmul3 hvan3 A0 hA0 hbd3
  exact ⟨hmul3, hsum3, hlog3, hsum_h3, htend3⟩

lemma h2_h3_euler_props {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    IsMul (h2 A0) ∧ IsMul (h3 A0) ∧
    Summable (fun n : ℕ => |h2 A0 n| * (1 + Real.log (n : ℝ)) ^ 3) ∧
    Summable (fun n : ℕ => |h3 A0 n| * (1 + Real.log (n : ℝ)) ^ 3) ∧
    Summable (h2 A0) ∧ Summable (h3 A0) ∧
    ∑' n : ℕ, h3 A0 n = ((A0.totient : ℝ) / (A0 : ℝ)) * (∑' n : ℕ, h2 A0 n) ∧
    ((A0.totient : ℝ) / (A0 : ℝ)) ^ 3 ≤ ∑' n : ℕ, h3 A0 n := by
  obtain ⟨hmul2, hsum2, hlog2, hsum_h2, htend2⟩ := h2_euler_props hA0 h6
  obtain ⟨hmul3, hsum3, hlog3, hsum_h3, htend3⟩ := h3_euler_props hA0 h6
  have htotR : ∏ p ∈ A0.primeFactors, (1 - 1 / (p : ℝ)) = (A0.totient : ℝ) / (A0 : ℝ) := by
    have htot := Nat.totient_eq_mul_prod_factors A0
    have hq := congrArg (fun x : ℚ => (x : ℝ)) htot
    simp only [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv, Rat.cast_natCast] at hq
    have hA0ne : (A0 : ℝ) ≠ 0 := by exact_mod_cast (by omega : A0 ≠ 0)
    rw [hq, mul_div_cancel_left₀ _ hA0ne]
    apply prod_congr rfl; intro p _; rw [one_div]
  have hratio_ev : ∀ P, A0 ≤ P →
      ∏ p ∈ (Icc 1 P).filter Nat.Prime, ∑ e ∈ range 5, h3 A0 (p ^ e) =
        ((A0.totient : ℝ) / (A0 : ℝ)) *
        ∏ p ∈ (Icc 1 P).filter Nat.Prime, ∑ e ∈ range 5, h2 A0 (p ^ e) := by
    intro P hPA
    let S := (Icc 1 P).filter Nat.Prime
    have hsub : A0.primeFactors ⊆ S := fun p hp =>
      mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
        (Nat.le_of_dvd hA0 (Nat.dvd_of_mem_primeFactors hp)).trans hPA⟩, Nat.prime_of_mem_primeFactors hp⟩
    have hfac : ∀ p ∈ S, ∑ e ∈ range 5, h3 A0 (p ^ e) =
        (if p ∣ A0 then 1 - 1 / (p : ℝ) else 1) * ∑ e ∈ range 5, h2 A0 (p ^ e) := by
      intro p hp
      rw [hsum3 p (mem_filter.mp hp).2, hsum2 p (mem_filter.mp hp).2]
      split_ifs <;> ring
    rw [prod_congr rfl hfac, prod_mul_distrib]
    congr 1
    rw [← htotR]
    symm
    calc ∏ p ∈ A0.primeFactors, (1 - 1 / (p : ℝ))
        = ∏ p ∈ A0.primeFactors, (if p ∣ A0 then 1 - 1 / (p : ℝ) else 1) := by
            apply prod_congr rfl; intro p hp; rw [if_pos (Nat.dvd_of_mem_primeFactors hp)]
      _ = ∏ p ∈ S, (if p ∣ A0 then 1 - 1 / (p : ℝ) else 1) := by
            refine prod_subset hsub (fun p hp hnot => ?_)
            have hnd : ¬ p ∣ A0 := fun hd => hnot (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2, hd, by omega⟩)
            rw [if_neg hnd]
  have hratio : ∑' n : ℕ, h3 A0 n = ((A0.totient : ℝ) / (A0 : ℝ)) * (∑' n : ℕ, h2 A0 n) := by
    have ht3' : Tendsto (fun P : ℕ => ((A0.totient : ℝ) / (A0 : ℝ)) *
        ∏ p ∈ (Icc 1 P).filter Nat.Prime, ∑ e ∈ range 5, h2 A0 (p ^ e))
        atTop (nhds (((A0.totient : ℝ) / (A0 : ℝ)) * ∑' n : ℕ, h2 A0 n)) :=
      htend2.const_mul _
    have ht3'' : Tendsto (fun P : ℕ => ∏ p ∈ (Icc 1 P).filter Nat.Prime, ∑ e ∈ range 5, h3 A0 (p ^ e))
        atTop (nhds (((A0.totient : ℝ) / (A0 : ℝ)) * ∑' n : ℕ, h2 A0 n)) :=
      ht3'.congr' (eventually_atTop.mpr ⟨A0, fun P hP => (hratio_ev P hP).symm⟩)
    exact tendsto_nhds_unique htend3 ht3''
  have hge_ev : ∀ P, A0 ≤ P →
      ((A0.totient : ℝ) / (A0 : ℝ)) ^ 3 ≤
      ∏ p ∈ (Icc 1 P).filter Nat.Prime, ∑ e ∈ range 5, h3 A0 (p ^ e) := by
    intro P hPA
    let S := (Icc 1 P).filter Nat.Prime
    have hsub : A0.primeFactors ⊆ S := fun p hp =>
      mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
        (Nat.le_of_dvd hA0 (Nat.dvd_of_mem_primeFactors hp)).trans hPA⟩, Nat.prime_of_mem_primeFactors hp⟩
    rw [← htotR, ← prod_pow]
    have heq_sub : ∏ p ∈ A0.primeFactors, (1 - 1 / (p : ℝ)) ^ 3 =
        ∏ p ∈ A0.primeFactors, ∑ e ∈ range 5, h3 A0 (p ^ e) := by
      apply prod_congr rfl; intro p hp
      rw [hsum3 p (Nat.prime_of_mem_primeFactors hp), if_pos (Nat.dvd_of_mem_primeFactors hp)]
    rw [heq_sub]
    rw [← Finset.prod_sdiff hsub]
    have h1 : 0 ≤ ∏ p ∈ A0.primeFactors, ∑ e ∈ range 5, h3 A0 (p ^ e) := by
      rw [← heq_sub]
      exact Finset.prod_nonneg fun p hp => pow_nonneg (sub_nonneg.mpr (by
        rw [div_le_one (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)]
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)) 3
    have h2 : 1 ≤ ∏ p ∈ S \ A0.primeFactors, ∑ e ∈ range 5, h3 A0 (p ^ e) := by
      refine one_le_prod_real fun p hp => ?_
      have hpS := (Finset.mem_sdiff.mp hp).1
      have hnot := (Finset.mem_sdiff.mp hp).2
      have hp_pr := (mem_filter.mp hpS).2
      have hnd : ¬ p ∣ A0 := fun hd => hnot (Nat.mem_primeFactors.mpr ⟨hp_pr, hd, by omega⟩)
      rw [hsum3 p hp_pr, if_neg hnd]
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast prime_ge_five_of_not_dvd_six h6 hp_pr hnd
      rw [one_le_div (by nlinarith : 0 < (p : ℝ) ^ 2 * ((p : ℝ) - 3))]
      nlinarith
    nlinarith
  have hpos3 : ((A0.totient : ℝ) / (A0 : ℝ)) ^ 3 ≤ ∑' n : ℕ, h3 A0 n :=
    ge_of_tendsto htend3 (eventually_atTop.mpr ⟨A0, hge_ev⟩)
  exact ⟨hmul2, hmul3, hlog2, hlog3, hsum_h2, hsum_h3, hratio, hpos3⟩

/-! ### 12. Convolution sum asymptotics for `g1`, `g2`, `g3` and coprime restriction for `y_r^*` -/

lemma conv_sum_asymp_1 (g h : ℕ → ℝ) (hh0 : h 0 = 0) (hconv : ∀ n, g n = dconv h tauDiv1 n)
    (hsum1 : Summable (fun m : ℕ => |h m| * (1 + Real.log (m : ℝ)) ^ 3))
    (hsum : Summable h) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      |∑ n ∈ Icc 1 N, g n - (∑' m : ℕ, h m) * Real.log (N : ℝ)| ≤ C := by
  have hsum_abs : Summable (fun m : ℕ => |h m|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_) hsum1
    by_cases hm0 : m = 0
    · subst hm0; simp [hh0]
    · have h1 : (1 : ℝ) ≤ (1 + Real.log (m : ℝ)) ^ 3 :=
        one_le_pow₀ (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m) : (1 : ℝ) ≤ m)])
      calc |h m| = |h m| * 1 := (mul_one _).symm
        _ ≤ |h m| * (1 + Real.log (m : ℝ)) ^ 3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  let S3 := ∑' m : ℕ, |h m| * (1 + Real.log (m : ℝ)) ^ 3
  have hS3_nn : 0 ≤ S3 := tsum_nonneg fun m => by
    by_cases hm0 : m = 0
    · subst hm0; simp [hh0]
    · have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      positivity
  refine ⟨4 * S3 + 1, by linarith, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hrew : ∑ n ∈ Icc 1 N, g n = ∑ m ∈ Icc 1 N, h m * ∑ b ∈ Icc 1 (N / m), (1 : ℝ) / (b : ℝ) := by
    rw [sum_congr rfl (fun n _ => hconv n)]
    have := sum_Icc_mul_swap h tauDiv1 N
    rw [show (∑ n ∈ Icc 1 N, dconv h tauDiv1 n) = ∑ a ∈ Icc 1 N, h a * ∑ b ∈ Icc 1 (N / a), tauDiv1 b from this]
    apply sum_congr rfl; intro m _
    congr 1; apply sum_congr rfl; intro b hb
    have hb0 : b ≠ 0 := by have := (mem_Icc.mp hb).1; omega
    simp [tauDiv1, invId, hb0]
  rw [hrew]
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have htail : |(∑' m : ℕ, h m - ∑ m ∈ Icc 1 N, h m) * Real.log (N : ℝ)| ≤ S3 := by
    have hsplit : ∑' m : ℕ, h m - ∑ m ∈ Icc 1 N, h m = ∑' m : ℕ, if m ∈ Icc 0 N then 0 else h m := by
      have hs1 : Summable (fun m : ℕ => if m ∈ Icc 0 N then h m else 0) :=
        summable_of_ne_finset_zero (s := Icc 0 N) (fun m hm => if_neg hm)
      have hs2 : Summable (fun m : ℕ => if m ∈ Icc 0 N then 0 else h m) :=
        hsum.sub hs1 |>.congr fun m => by split_ifs <;> ring
      have hadd := hs1.tsum_add hs2
      rw [tsum_ite_finset (Icc 0 N) h] at hadd
      have hsum0 : ∑ m ∈ Icc 0 N, h m = ∑ m ∈ Icc 1 N, h m := by
        have h0 : Icc 0 N = insert 0 (Icc 1 N) := by ext x; simp only [mem_Icc, mem_insert]; omega
        rw [h0, sum_insert (by simp), hh0, zero_add]
      rw [hsum0] at hadd
      have heq : (∑' m : ℕ, ((if m ∈ Icc 0 N then h m else 0) + (if m ∈ Icc 0 N then 0 else h m))) = ∑' m : ℕ, h m := by
        congr 1; ext m; by_cases hm : m ∈ Icc 0 N <;> simp [hm]
      linarith
    rw [hsplit, abs_mul, abs_of_nonneg hlogN_nn]
    have hs_tail : Summable (fun m : ℕ => |if m ∈ Icc 0 N then 0 else h m|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => by split_ifs <;> simp) hsum_abs
    have hs_norm : Summable (fun m : ℕ => ‖if m ∈ Icc 0 N then 0 else h m‖) := by
      simpa only [Real.norm_eq_abs] using hs_tail
    have hle1 : |∑' m : ℕ, if m ∈ Icc 0 N then 0 else h m| ≤ ∑' m : ℕ, |if m ∈ Icc 0 N then 0 else h m| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_norm
    calc |∑' m : ℕ, if m ∈ Icc 0 N then 0 else h m| * Real.log (N : ℝ)
        ≤ (∑' m : ℕ, |if m ∈ Icc 0 N then 0 else h m|) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right hle1 hlogN_nn
      _ = ∑' m : ℕ, |if m ∈ Icc 0 N then 0 else h m| * Real.log (N : ℝ) := (tsum_mul_right).symm
      _ ≤ S3 := by
          refine Summable.tsum_le_tsum (fun m => ?_) (hs_tail.mul_right _) hsum1
          by_cases hm : m ∈ Icc 0 N
          · simp only [hm, ↓reduceIte, abs_zero, zero_mul]
            by_cases hm0 : m = 0
            · subst hm0; simp [hh0]
            · have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
              positivity
          · simp only [hm, ↓reduceIte]
            have hmN : N < m := by simp only [mem_Icc] at hm; omega
            have hlog_le : Real.log (N : ℝ) ≤ (1 + Real.log (m : ℝ)) ^ 3 := by
              have h1 : Real.log (N : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log hN0 (by exact_mod_cast hmN.le)
              have h2 : 0 ≤ Real.log (m : ℝ) := hlogN_nn.trans h1
              have h3 : 1 + Real.log (m : ℝ) ≤ (1 + Real.log (m : ℝ)) ^ 3 :=
                le_self_pow₀ (by linarith) (by norm_num)
              linarith
            exact mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)
  have hmain : |∑ m ∈ Icc 1 N, h m * ((∑ b ∈ Icc 1 (N / m), (1 : ℝ) / (b : ℝ)) - Real.log (N : ℝ))| ≤ 3 * S3 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∑ m ∈ Icc 1 N, |h m * ((∑ b ∈ Icc 1 (N / m), (1 : ℝ) / (b : ℝ)) - Real.log (N : ℝ))| ≤
        ∑ m ∈ Icc 1 N, 3 * (|h m| * (1 + Real.log (m : ℝ)) ^ 3) := by
      apply sum_le_sum; intro m hm
      have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
      have hmN : m ≤ N := (mem_Icc.mp hm).2
      have hq1 : 1 ≤ N / m := Nat.div_pos hmN hm1
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      have hq0 : (0 : ℝ) < ((N / m : ℕ) : ℝ) := by exact_mod_cast hq1
      have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
      have hbd1 := abs_sum_inv_sub_log_le (N / m) hq1
      have hbd2 : |Real.log ((N / m : ℕ) : ℝ) - (Real.log (N : ℝ) - Real.log (m : ℝ))| ≤ 1 := by
        rw [← Real.log_div hN0.ne' hm0.ne']
        have hle1 : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := Nat.cast_div_le
        have hlt2 : (N : ℝ) / (m : ℝ) ≤ 2 * ((N / m : ℕ) : ℝ) := by
          have hlt := Nat.lt_div_mul_add hm1 (a := N)
          have hr : (N : ℝ) < ((N / m : ℕ) : ℝ) * (m : ℝ) + (m : ℝ) := by exact_mod_cast hlt
          have hq1r : (1 : ℝ) ≤ ((N / m : ℕ) : ℝ) := by exact_mod_cast hq1
          rw [div_le_iff₀ hm0]; nlinarith
        have hlog1 : Real.log ((N / m : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / (m : ℝ)) := Real.log_le_log hq0 hle1
        have hlog2 : Real.log ((N : ℝ) / (m : ℝ)) ≤ Real.log ((N / m : ℕ) : ℝ) + Real.log 2 := by
          rw [← Real.log_mul hq0.ne' (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
          exact Real.log_le_log (by positivity) hlt2
        have hlog2_1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [abs_le]; constructor <;> linarith
      have hdiff : |(∑ b ∈ Icc 1 (N / m), (1 : ℝ) / (b : ℝ)) - Real.log (N : ℝ)| ≤ 2 + Real.log (m : ℝ) := by
        have heq : (∑ b ∈ Icc 1 (N / m), (1 : ℝ) / (b : ℝ)) - Real.log (N : ℝ) =
            ((∑ b ∈ Icc 1 (N / m), (1 : ℝ) / (b : ℝ)) - Real.log ((N / m : ℕ) : ℝ)) +
            (Real.log ((N / m : ℕ) : ℝ) - (Real.log (N : ℝ) - Real.log (m : ℝ))) - Real.log (m : ℝ) := by ring
        rw [heq]
        have t1 := abs_sub (((∑ b ∈ Icc 1 (N / m), (1 : ℝ) / (b : ℝ)) - Real.log ((N / m : ℕ) : ℝ)) +
            (Real.log ((N / m : ℕ) : ℝ) - (Real.log (N : ℝ) - Real.log (m : ℝ)))) (Real.log (m : ℝ))
        have t2 := abs_add_le ((∑ b ∈ Icc 1 (N / m), (1 : ℝ) / (b : ℝ)) - Real.log ((N / m : ℕ) : ℝ))
            (Real.log ((N / m : ℕ) : ℝ) - (Real.log (N : ℝ) - Real.log (m : ℝ)))
        rw [abs_of_nonneg hlogm_nn] at t1
        linarith
      have hcub : 2 + Real.log (m : ℝ) ≤ 3 * (1 + Real.log (m : ℝ)) ^ 3 := by
        have h1 : 1 + Real.log (m : ℝ) ≤ (1 + Real.log (m : ℝ)) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
        nlinarith
      rw [abs_mul]
      calc |h m| * |(∑ b ∈ Icc 1 (N / m), (1 : ℝ) / (b : ℝ)) - Real.log (N : ℝ)|
          ≤ |h m| * (3 * (1 + Real.log (m : ℝ)) ^ 3) := mul_le_mul_of_nonneg_left (hdiff.trans hcub) (abs_nonneg _)
        _ = 3 * (|h m| * (1 + Real.log (m : ℝ)) ^ 3) := by ring
    calc _ ≤ ∑ m ∈ Icc 1 N, 3 * (|h m| * (1 + Real.log (m : ℝ)) ^ 3) := hpt
      _ = 3 * ∑ m ∈ Icc 1 N, |h m| * (1 + Real.log (m : ℝ)) ^ 3 := (mul_sum _ _ _).symm
      _ ≤ 3 * S3 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Summable.sum_le_tsum (Icc 1 N) (fun m _ => by
            by_cases hm0 : m = 0
            · subst hm0; simp [hh0]
            · have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
              positivity) hsum1
  have hsplit_tot : (∑ m ∈ Icc 1 N, h m * ∑ b ∈ Icc 1 (N / m), (1 : ℝ) / (b : ℝ)) -
      (∑' m : ℕ, h m) * Real.log (N : ℝ) =
      (∑ m ∈ Icc 1 N, h m * ((∑ b ∈ Icc 1 (N / m), (1 : ℝ) / (b : ℝ)) - Real.log (N : ℝ))) -
      (∑' m : ℕ, h m - ∑ m ∈ Icc 1 N, h m) * Real.log (N : ℝ) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]; ring
  rw [hsplit_tot]
  have htri := abs_sub (∑ m ∈ Icc 1 N, h m * ((∑ b ∈ Icc 1 (N / m), (1 : ℝ) / (b : ℝ)) - Real.log (N : ℝ)))
      ((∑' m : ℕ, h m - ∑ m ∈ Icc 1 N, h m) * Real.log (N : ℝ))
  linarith

lemma conv_sum_asymp_2 (g h : ℕ → ℝ) (hh0 : h 0 = 0) (hconv : ∀ n, g n = dconv h tauDiv2 n)
    (hsum1 : Summable (fun m : ℕ => |h m| * (1 + Real.log (m : ℝ)) ^ 3))
    (hsum : Summable h) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      |∑ n ∈ Icc 1 N, g n - (∑' m : ℕ, h m) * (Real.log (N : ℝ)) ^ 2 / 2| ≤ C * (1 + Real.log (N : ℝ)) := by
  have hsum_abs : Summable (fun m : ℕ => |h m|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_) hsum1
    by_cases hm0 : m = 0
    · subst hm0; simp [hh0]
    · have h1 : (1 : ℝ) ≤ (1 + Real.log (m : ℝ)) ^ 3 :=
        one_le_pow₀ (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m) : (1 : ℝ) ≤ m)])
      calc |h m| = |h m| * 1 := (mul_one _).symm
        _ ≤ |h m| * (1 + Real.log (m : ℝ)) ^ 3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  let S3 := ∑' m : ℕ, |h m| * (1 + Real.log (m : ℝ)) ^ 3
  have hS3_nn : 0 ≤ S3 := tsum_nonneg fun m => by
    by_cases hm0 : m = 0
    · subst hm0; simp [hh0]
    · have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      positivity
  refine ⟨14 * S3 + 1, by linarith, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hrew : ∑ n ∈ Icc 1 N, g n = ∑ m ∈ Icc 1 N, h m * ∑ b ∈ Icc 1 (N / m), (b.divisors.card : ℝ) / (b : ℝ) := by
    rw [sum_congr rfl (fun n _ => hconv n)]
    have := sum_Icc_mul_swap h tauDiv2 N
    rw [show (∑ n ∈ Icc 1 N, dconv h tauDiv2 n) = ∑ a ∈ Icc 1 N, h a * ∑ b ∈ Icc 1 (N / a), tauDiv2 b from this]
    apply sum_congr rfl; intro m _
    congr 1; apply sum_congr rfl; intro b hb
    exact tauDiv2_eq b (mem_Icc.mp hb).1
  rw [hrew]
  have htail : |(∑' m : ℕ, h m - ∑ m ∈ Icc 1 N, h m) * ((Real.log (N : ℝ)) ^ 2 / 2)| ≤ S3 * (1 + Real.log (N : ℝ)) := by
    have hsplit : ∑' m : ℕ, h m - ∑ m ∈ Icc 1 N, h m = ∑' m : ℕ, if m ∈ Icc 0 N then 0 else h m := by
      have hs1 : Summable (fun m : ℕ => if m ∈ Icc 0 N then h m else 0) :=
        summable_of_ne_finset_zero (s := Icc 0 N) (fun m hm => if_neg hm)
      have hs2 : Summable (fun m : ℕ => if m ∈ Icc 0 N then 0 else h m) :=
        hsum.sub hs1 |>.congr fun m => by split_ifs <;> ring
      have hadd := hs1.tsum_add hs2
      rw [tsum_ite_finset (Icc 0 N) h] at hadd
      have hsum0 : ∑ m ∈ Icc 0 N, h m = ∑ m ∈ Icc 1 N, h m := by
        have h0 : Icc 0 N = insert 0 (Icc 1 N) := by ext x; simp only [mem_Icc, mem_insert]; omega
        rw [h0, sum_insert (by simp), hh0, zero_add]
      rw [hsum0] at hadd
      have heq : (∑' m : ℕ, ((if m ∈ Icc 0 N then h m else 0) + (if m ∈ Icc 0 N then 0 else h m))) = ∑' m : ℕ, h m := by
        congr 1; ext m; by_cases hm : m ∈ Icc 0 N <;> simp [hm]
      linarith
    rw [hsplit, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hlogN_nn _) (by norm_num))]
    have hs_tail : Summable (fun m : ℕ => |if m ∈ Icc 0 N then 0 else h m|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => by split_ifs <;> simp) hsum_abs
    have hs_norm : Summable (fun m : ℕ => ‖if m ∈ Icc 0 N then 0 else h m‖) := by
      simpa only [Real.norm_eq_abs] using hs_tail
    have hle1 : |∑' m : ℕ, if m ∈ Icc 0 N then 0 else h m| ≤ ∑' m : ℕ, |if m ∈ Icc 0 N then 0 else h m| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_norm
    calc _ ≤ (∑' m : ℕ, |if m ∈ Icc 0 N then 0 else h m|) * ((Real.log (N : ℝ)) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hle1 (div_nonneg (pow_nonneg hlogN_nn _) (by norm_num))
      _ = ∑' m : ℕ, |if m ∈ Icc 0 N then 0 else h m| * ((Real.log (N : ℝ)) ^ 2 / 2) := (tsum_mul_right).symm
      _ ≤ S3 := by
          refine Summable.tsum_le_tsum (fun m => ?_) (hs_tail.mul_right _) hsum1
          by_cases hm : m ∈ Icc 0 N
          · simp only [hm, ↓reduceIte, abs_zero, zero_mul]
            by_cases hm0 : m = 0
            · subst hm0; simp [hh0]
            · have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
              positivity
          · simp only [hm, ↓reduceIte]
            have hmN : N < m := by simp only [mem_Icc] at hm; omega
            have h1 : Real.log (N : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log hN0 (by exact_mod_cast hmN.le)
            have h2 : 0 ≤ Real.log (m : ℝ) := hlogN_nn.trans h1
            have hsq : (Real.log (N : ℝ)) ^ 2 ≤ (1 + Real.log (m : ℝ)) ^ 2 := pow_le_pow_left₀ hlogN_nn (by linarith) 2
            have hcub : (1 + Real.log (m : ℝ)) ^ 2 ≤ (1 + Real.log (m : ℝ)) ^ 3 := by nlinarith
            have hle : (Real.log (N : ℝ)) ^ 2 / 2 ≤ (1 + Real.log (m : ℝ)) ^ 3 := by linarith [sq_nonneg (Real.log (N : ℝ))]
            exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ ≤ S3 * (1 + Real.log (N : ℝ)) := by nlinarith
  have hmain : |∑ m ∈ Icc 1 N, h m * ((∑ b ∈ Icc 1 (N / m), (b.divisors.card : ℝ) / (b : ℝ)) - (Real.log (N : ℝ)) ^ 2 / 2)| ≤
      12 * S3 * (1 + Real.log (N : ℝ)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∑ m ∈ Icc 1 N, |h m * ((∑ b ∈ Icc 1 (N / m), (b.divisors.card : ℝ) / (b : ℝ)) - (Real.log (N : ℝ)) ^ 2 / 2)| ≤
        ∑ m ∈ Icc 1 N, (12 * (1 + Real.log (N : ℝ))) * (|h m| * (1 + Real.log (m : ℝ)) ^ 3) := by
      apply sum_le_sum; intro m hm
      have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
      have hmN : m ≤ N := (mem_Icc.mp hm).2
      have hq1 : 1 ≤ N / m := Nat.div_pos hmN hm1
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      have hq0 : (0 : ℝ) < ((N / m : ℕ) : ℝ) := by exact_mod_cast hq1
      have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
      have hlogq_nn : 0 ≤ Real.log ((N / m : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
      have hlogq_le : Real.log ((N / m : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log hq0 (by exact_mod_cast Nat.div_le_self N m)
      have hbd1 : |(∑ b ∈ Icc 1 (N / m), (b.divisors.card : ℝ) / (b : ℝ)) - (Real.log ((N / m : ℕ) : ℝ)) ^ 2 / 2| ≤
          7 * (1 + Real.log (N : ℝ)) := (tau2_sum_div (N / m) hq1).trans (by linarith)
      have hbd2 : |Real.log ((N / m : ℕ) : ℝ) - Real.log (N : ℝ)| ≤ 1 + Real.log (m : ℝ) := by
        have hlt2 : (N : ℝ) / (m : ℝ) ≤ 2 * ((N / m : ℕ) : ℝ) := by
          have hlt := Nat.lt_div_mul_add hm1 (a := N)
          have hr : (N : ℝ) < ((N / m : ℕ) : ℝ) * (m : ℝ) + (m : ℝ) := by exact_mod_cast hlt
          have hq1r : (1 : ℝ) ≤ ((N / m : ℕ) : ℝ) := by exact_mod_cast hq1
          rw [div_le_iff₀ hm0]; nlinarith
        have hlog2 : Real.log (N : ℝ) - Real.log (m : ℝ) ≤ Real.log ((N / m : ℕ) : ℝ) + Real.log 2 := by
          rw [← Real.log_div hN0.ne' hm0.ne', ← Real.log_mul hq0.ne' (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
          exact Real.log_le_log (by positivity) hlt2
        have hlog2_1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [abs_le]; constructor <;> linarith
      have hsq : |(Real.log ((N / m : ℕ) : ℝ)) ^ 2 / 2 - (Real.log (N : ℝ)) ^ 2 / 2| ≤
          (1 + Real.log (m : ℝ)) * (1 + Real.log (N : ℝ)) := by
        have hfac : (Real.log ((N / m : ℕ) : ℝ)) ^ 2 / 2 - (Real.log (N : ℝ)) ^ 2 / 2 =
            (Real.log ((N / m : ℕ) : ℝ) - Real.log (N : ℝ)) * ((Real.log ((N / m : ℕ) : ℝ) + Real.log (N : ℝ)) / 2) := by ring
        rw [hfac, abs_mul, abs_of_nonneg (a := (Real.log ((N / m : ℕ) : ℝ) + Real.log (N : ℝ)) / 2) (by linarith)]
        have havg : (Real.log ((N / m : ℕ) : ℝ) + Real.log (N : ℝ)) / 2 ≤ 1 + Real.log (N : ℝ) := by linarith
        exact mul_le_mul hbd2 havg (by linarith) (by linarith)
      have htot : |(∑ b ∈ Icc 1 (N / m), (b.divisors.card : ℝ) / (b : ℝ)) - (Real.log (N : ℝ)) ^ 2 / 2| ≤
          12 * (1 + Real.log (N : ℝ)) * (1 + Real.log (m : ℝ)) ^ 3 := by
        have htri : |(∑ b ∈ Icc 1 (N / m), (b.divisors.card : ℝ) / (b : ℝ)) - (Real.log (N : ℝ)) ^ 2 / 2| ≤
            7 * (1 + Real.log (N : ℝ)) + (1 + Real.log (m : ℝ)) * (1 + Real.log (N : ℝ)) := by
          have heq : (∑ b ∈ Icc 1 (N / m), (b.divisors.card : ℝ) / (b : ℝ)) - (Real.log (N : ℝ)) ^ 2 / 2 =
              ((∑ b ∈ Icc 1 (N / m), (b.divisors.card : ℝ) / (b : ℝ)) - (Real.log ((N / m : ℕ) : ℝ)) ^ 2 / 2) +
              ((Real.log ((N / m : ℕ) : ℝ)) ^ 2 / 2 - (Real.log (N : ℝ)) ^ 2 / 2) := by ring
          rw [heq]; exact (abs_add_le _ _).trans (add_le_add hbd1 hsq)
        have hcub1 : 1 ≤ (1 + Real.log (m : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
        have hcub2 : 1 + Real.log (m : ℝ) ≤ (1 + Real.log (m : ℝ)) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
        nlinarith
      rw [abs_mul]
      calc |h m| * _ ≤ |h m| * (12 * (1 + Real.log (N : ℝ)) * (1 + Real.log (m : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left htot (abs_nonneg _)
        _ = 12 * (1 + Real.log (N : ℝ)) * (|h m| * (1 + Real.log (m : ℝ)) ^ 3) := by ring
    calc _ ≤ ∑ m ∈ Icc 1 N, 12 * (1 + Real.log (N : ℝ)) * (|h m| * (1 + Real.log (m : ℝ)) ^ 3) := hpt
      _ = 12 * (1 + Real.log (N : ℝ)) * ∑ m ∈ Icc 1 N, |h m| * (1 + Real.log (m : ℝ)) ^ 3 := (mul_sum _ _ _).symm
      _ ≤ 12 * (1 + Real.log (N : ℝ)) * S3 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Summable.sum_le_tsum (Icc 1 N) (fun m _ => by
            by_cases hm0 : m = 0
            · subst hm0; simp [hh0]
            · have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
              positivity) hsum1
      _ = 12 * S3 * (1 + Real.log (N : ℝ)) := by ring
  have hsplit_tot : (∑ m ∈ Icc 1 N, h m * ∑ b ∈ Icc 1 (N / m), (b.divisors.card : ℝ) / (b : ℝ)) -
      (∑' m : ℕ, h m) * (Real.log (N : ℝ)) ^ 2 / 2 =
      (∑ m ∈ Icc 1 N, h m * ((∑ b ∈ Icc 1 (N / m), (b.divisors.card : ℝ) / (b : ℝ)) - (Real.log (N : ℝ)) ^ 2 / 2)) -
      (∑' m : ℕ, h m - ∑ m ∈ Icc 1 N, h m) * ((Real.log (N : ℝ)) ^ 2 / 2) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]; ring
  rw [hsplit_tot]
  have htri := abs_sub (∑ m ∈ Icc 1 N, h m * ((∑ b ∈ Icc 1 (N / m), (b.divisors.card : ℝ) / (b : ℝ)) - (Real.log (N : ℝ)) ^ 2 / 2))
      ((∑' m : ℕ, h m - ∑ m ∈ Icc 1 N, h m) * ((Real.log (N : ℝ)) ^ 2 / 2))
  nlinarith

lemma conv_sum_asymp_3 (g h : ℕ → ℝ) (hh0 : h 0 = 0) (hconv : ∀ n, g n = dconv h tauDiv3 n)
    (hsum1 : Summable (fun m : ℕ => |h m| * (1 + Real.log (m : ℝ)) ^ 3))
    (hsum : Summable h) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      |∑ n ∈ Icc 1 N, g n - (∑' m : ℕ, h m) * (Real.log (N : ℝ)) ^ 3 / 6| ≤ C * (1 + Real.log (N : ℝ)) ^ 2 := by
  have hsum_abs : Summable (fun m : ℕ => |h m|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_) hsum1
    by_cases hm0 : m = 0
    · subst hm0; simp [hh0]
    · have h1 : (1 : ℝ) ≤ (1 + Real.log (m : ℝ)) ^ 3 :=
        one_le_pow₀ (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m) : (1 : ℝ) ≤ m)])
      calc |h m| = |h m| * 1 := (mul_one _).symm
        _ ≤ |h m| * (1 + Real.log (m : ℝ)) ^ 3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  let S3 := ∑' m : ℕ, |h m| * (1 + Real.log (m : ℝ)) ^ 3
  have hS3_nn : 0 ≤ S3 := tsum_nonneg fun m => by
    by_cases hm0 : m = 0
    · subst hm0; simp [hh0]
    · have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      positivity
  refine ⟨32 * S3 + 1, by linarith, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hrew : ∑ n ∈ Icc 1 N, g n = ∑ m ∈ Icc 1 N, h m * ∑ b ∈ Icc 1 (N / m), (tau3 b : ℝ) / (b : ℝ) := by
    rw [sum_congr rfl (fun n _ => hconv n)]
    have := sum_Icc_mul_swap h tauDiv3 N
    rw [show (∑ n ∈ Icc 1 N, dconv h tauDiv3 n) = ∑ a ∈ Icc 1 N, h a * ∑ b ∈ Icc 1 (N / a), tauDiv3 b from this]
    apply sum_congr rfl; intro m _
    congr 1; apply sum_congr rfl; intro b hb
    exact tauDiv3_eq b (mem_Icc.mp hb).1
  rw [hrew]
  have htail : |(∑' m : ℕ, h m - ∑ m ∈ Icc 1 N, h m) * ((Real.log (N : ℝ)) ^ 3 / 6)| ≤ S3 * (1 + Real.log (N : ℝ)) ^ 2 := by
    have hsplit : ∑' m : ℕ, h m - ∑ m ∈ Icc 1 N, h m = ∑' m : ℕ, if m ∈ Icc 0 N then 0 else h m := by
      have hs1 : Summable (fun m : ℕ => if m ∈ Icc 0 N then h m else 0) :=
        summable_of_ne_finset_zero (s := Icc 0 N) (fun m hm => if_neg hm)
      have hs2 : Summable (fun m : ℕ => if m ∈ Icc 0 N then 0 else h m) :=
        hsum.sub hs1 |>.congr fun m => by split_ifs <;> ring
      have hadd := hs1.tsum_add hs2
      rw [tsum_ite_finset (Icc 0 N) h] at hadd
      have hsum0 : ∑ m ∈ Icc 0 N, h m = ∑ m ∈ Icc 1 N, h m := by
        have h0 : Icc 0 N = insert 0 (Icc 1 N) := by ext x; simp only [mem_Icc, mem_insert]; omega
        rw [h0, sum_insert (by simp), hh0, zero_add]
      rw [hsum0] at hadd
      have heq : (∑' m : ℕ, ((if m ∈ Icc 0 N then h m else 0) + (if m ∈ Icc 0 N then 0 else h m))) = ∑' m : ℕ, h m := by
        congr 1; ext m; by_cases hm : m ∈ Icc 0 N <;> simp [hm]
      linarith
    rw [hsplit, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hlogN_nn _) (by norm_num))]
    have hs_tail : Summable (fun m : ℕ => |if m ∈ Icc 0 N then 0 else h m|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => by split_ifs <;> simp) hsum_abs
    have hs_norm : Summable (fun m : ℕ => ‖if m ∈ Icc 0 N then 0 else h m‖) := by
      simpa only [Real.norm_eq_abs] using hs_tail
    have hle1 : |∑' m : ℕ, if m ∈ Icc 0 N then 0 else h m| ≤ ∑' m : ℕ, |if m ∈ Icc 0 N then 0 else h m| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_norm
    calc _ ≤ (∑' m : ℕ, |if m ∈ Icc 0 N then 0 else h m|) * ((Real.log (N : ℝ)) ^ 3 / 6) :=
          mul_le_mul_of_nonneg_right hle1 (div_nonneg (pow_nonneg hlogN_nn _) (by norm_num))
      _ = ∑' m : ℕ, |if m ∈ Icc 0 N then 0 else h m| * ((Real.log (N : ℝ)) ^ 3 / 6) := (tsum_mul_right).symm
      _ ≤ S3 := by
          refine Summable.tsum_le_tsum (fun m => ?_) (hs_tail.mul_right _) hsum1
          by_cases hm : m ∈ Icc 0 N
          · simp only [hm, ↓reduceIte, abs_zero, zero_mul]
            by_cases hm0 : m = 0
            · subst hm0; simp [hh0]
            · have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
              positivity
          · simp only [hm, ↓reduceIte]
            have hmN : N < m := by simp only [mem_Icc] at hm; omega
            have h1 : Real.log (N : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log hN0 (by exact_mod_cast hmN.le)
            have h2 : 0 ≤ Real.log (m : ℝ) := hlogN_nn.trans h1
            have hpow : (Real.log (N : ℝ)) ^ 3 ≤ (1 + Real.log (m : ℝ)) ^ 3 :=
              pow_le_pow_left₀ hlogN_nn (by linarith) 3
            exact mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (by linarith : 0 ≤ 1 + Real.log (m : ℝ)) 3]) (abs_nonneg _)
      _ ≤ S3 * (1 + Real.log (N : ℝ)) ^ 2 := by
          have h1le : 1 ≤ (1 + Real.log (N : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
          nlinarith
  have hmain : |∑ m ∈ Icc 1 N, h m * ((∑ b ∈ Icc 1 (N / m), (tau3 b : ℝ) / (b : ℝ)) - (Real.log (N : ℝ)) ^ 3 / 6)| ≤
      30 * S3 * (1 + Real.log (N : ℝ)) ^ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∑ m ∈ Icc 1 N, |h m * ((∑ b ∈ Icc 1 (N / m), (tau3 b : ℝ) / (b : ℝ)) - (Real.log (N : ℝ)) ^ 3 / 6)| ≤
        ∑ m ∈ Icc 1 N, (30 * (1 + Real.log (N : ℝ)) ^ 2) * (|h m| * (1 + Real.log (m : ℝ)) ^ 3) := by
      apply sum_le_sum; intro m hm
      have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
      have hmN : m ≤ N := (mem_Icc.mp hm).2
      have hq1 : 1 ≤ N / m := Nat.div_pos hmN hm1
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      have hq0 : (0 : ℝ) < ((N / m : ℕ) : ℝ) := by exact_mod_cast hq1
      have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
      have hlogq_nn : 0 ≤ Real.log ((N / m : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
      have hlogq_le : Real.log ((N / m : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log hq0 (by exact_mod_cast Nat.div_le_self N m)
      have hbd1 : |(∑ b ∈ Icc 1 (N / m), (tau3 b : ℝ) / (b : ℝ)) - (Real.log ((N / m : ℕ) : ℝ)) ^ 3 / 6| ≤
          26 * (1 + Real.log (N : ℝ)) ^ 2 :=
        (tau3_sum_div (N / m) hq1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by norm_num))
      have hbd2 : |Real.log ((N / m : ℕ) : ℝ) - Real.log (N : ℝ)| ≤ 1 + Real.log (m : ℝ) := by
        have hlt2 : (N : ℝ) / (m : ℝ) ≤ 2 * ((N / m : ℕ) : ℝ) := by
          have hlt := Nat.lt_div_mul_add hm1 (a := N)
          have hr : (N : ℝ) < ((N / m : ℕ) : ℝ) * (m : ℝ) + (m : ℝ) := by exact_mod_cast hlt
          have hq1r : (1 : ℝ) ≤ ((N / m : ℕ) : ℝ) := by exact_mod_cast hq1
          rw [div_le_iff₀ hm0]; nlinarith
        have hlog2 : Real.log (N : ℝ) - Real.log (m : ℝ) ≤ Real.log ((N / m : ℕ) : ℝ) + Real.log 2 := by
          rw [← Real.log_div hN0.ne' hm0.ne', ← Real.log_mul hq0.ne' (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
          exact Real.log_le_log (by positivity) hlt2
        have hlog2_1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [abs_le]; constructor <;> linarith
      have hcub_diff : |(Real.log ((N / m : ℕ) : ℝ)) ^ 3 / 6 - (Real.log (N : ℝ)) ^ 3 / 6| ≤
          (1 + Real.log (m : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 := by
        have hfac : (Real.log ((N / m : ℕ) : ℝ)) ^ 3 / 6 - (Real.log (N : ℝ)) ^ 3 / 6 =
            (Real.log ((N / m : ℕ) : ℝ) - Real.log (N : ℝ)) *
            (((Real.log ((N / m : ℕ) : ℝ)) ^ 2 + Real.log ((N / m : ℕ) : ℝ) * Real.log (N : ℝ) + (Real.log (N : ℝ)) ^ 2) / 6) := by ring
        rw [hfac, abs_mul, abs_of_nonneg (a := ((Real.log ((N / m : ℕ) : ℝ)) ^ 2 + Real.log ((N / m : ℕ) : ℝ) * Real.log (N : ℝ) + (Real.log (N : ℝ)) ^ 2) / 6) (by positivity)]
        have havg : ((Real.log ((N / m : ℕ) : ℝ)) ^ 2 + Real.log ((N / m : ℕ) : ℝ) * Real.log (N : ℝ) + (Real.log (N : ℝ)) ^ 2) / 6 ≤
            (1 + Real.log (N : ℝ)) ^ 2 := by nlinarith
        exact mul_le_mul hbd2 havg (by positivity) (by linarith)
      have htot : |(∑ b ∈ Icc 1 (N / m), (tau3 b : ℝ) / (b : ℝ)) - (Real.log (N : ℝ)) ^ 3 / 6| ≤
          30 * (1 + Real.log (N : ℝ)) ^ 2 * (1 + Real.log (m : ℝ)) ^ 3 := by
        have htri : |(∑ b ∈ Icc 1 (N / m), (tau3 b : ℝ) / (b : ℝ)) - (Real.log (N : ℝ)) ^ 3 / 6| ≤
            26 * (1 + Real.log (N : ℝ)) ^ 2 + (1 + Real.log (m : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 := by
          have heq : (∑ b ∈ Icc 1 (N / m), (tau3 b : ℝ) / (b : ℝ)) - (Real.log (N : ℝ)) ^ 3 / 6 =
              ((∑ b ∈ Icc 1 (N / m), (tau3 b : ℝ) / (b : ℝ)) - (Real.log ((N / m : ℕ) : ℝ)) ^ 3 / 6) +
              ((Real.log ((N / m : ℕ) : ℝ)) ^ 3 / 6 - (Real.log (N : ℝ)) ^ 3 / 6) := by ring
          rw [heq]; exact (abs_add_le _ _).trans (add_le_add hbd1 hcub_diff)
        have hcub1 : 1 ≤ (1 + Real.log (m : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
        have hcub2 : 1 + Real.log (m : ℝ) ≤ (1 + Real.log (m : ℝ)) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
        have hsqN : 0 ≤ (1 + Real.log (N : ℝ)) ^ 2 := sq_nonneg _
        nlinarith
      rw [abs_mul]
      calc |h m| * _ ≤ |h m| * (30 * (1 + Real.log (N : ℝ)) ^ 2 * (1 + Real.log (m : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left htot (abs_nonneg _)
        _ = 30 * (1 + Real.log (N : ℝ)) ^ 2 * (|h m| * (1 + Real.log (m : ℝ)) ^ 3) := by ring
    calc _ ≤ ∑ m ∈ Icc 1 N, 30 * (1 + Real.log (N : ℝ)) ^ 2 * (|h m| * (1 + Real.log (m : ℝ)) ^ 3) := hpt
      _ = 30 * (1 + Real.log (N : ℝ)) ^ 2 * ∑ m ∈ Icc 1 N, |h m| * (1 + Real.log (m : ℝ)) ^ 3 := (mul_sum _ _ _).symm
      _ ≤ 30 * (1 + Real.log (N : ℝ)) ^ 2 * S3 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Summable.sum_le_tsum (Icc 1 N) (fun m _ => by
            by_cases hm0 : m = 0
            · subst hm0; simp [hh0]
            · have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
              positivity) hsum1
      _ = 30 * S3 * (1 + Real.log (N : ℝ)) ^ 2 := by ring
  have hsplit_tot : (∑ m ∈ Icc 1 N, h m * ∑ b ∈ Icc 1 (N / m), (tau3 b : ℝ) / (b : ℝ)) -
      (∑' m : ℕ, h m) * (Real.log (N : ℝ)) ^ 3 / 6 =
      (∑ m ∈ Icc 1 N, h m * ((∑ b ∈ Icc 1 (N / m), (tau3 b : ℝ) / (b : ℝ)) - (Real.log (N : ℝ)) ^ 3 / 6)) -
      (∑' m : ℕ, h m - ∑ m ∈ Icc 1 N, h m) * ((Real.log (N : ℝ)) ^ 3 / 6) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]; ring
  rw [hsplit_tot]
  have htri := abs_sub (∑ m ∈ Icc 1 N, h m * ((∑ b ∈ Icc 1 (N / m), (tau3 b : ℝ) / (b : ℝ)) - (Real.log (N : ℝ)) ^ 3 / 6))
      ((∑' m : ℕ, h m - ∑ m ∈ Icc 1 N, h m) * ((Real.log (N : ℝ)) ^ 3 / 6))
  have hsqN : 1 ≤ (1 + Real.log (N : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
  nlinarith

theorem g1_sum_asymp {A0 : ℕ} (hA0 : 1 ≤ A0) :
    ∃ C1 > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      |∑ n ∈ Icc 1 N, g1 A0 n - ((A0.totient : ℝ) / (A0 : ℝ)) * Real.log (N : ℝ)| ≤ C1 := by
  obtain ⟨hmul, _, _, hlog, hsum, htsum⟩ := h1_euler_props hA0
  rw [← htsum]
  exact conv_sum_asymp_1 (g1 A0) (h1 A0) hmul.1
    (fun n => (dconv_inv_cancel_1 (g1 A0) (by simp [g1]) n).symm) hlog hsum

theorem g2_sum_asymp {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    ∃ C2 > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      |∑ n ∈ Icc 1 N, g2 A0 n - (∑' m : ℕ, h2 A0 m) * (Real.log (N : ℝ)) ^ 2 / 2| ≤ C2 * (1 + Real.log (N : ℝ)) := by
  obtain ⟨hmul2, _, hlog2, _, hsum2, _, _, _⟩ := h2_h3_euler_props hA0 h6
  exact conv_sum_asymp_2 (g2 A0) (h2 A0) hmul2.1
    (fun n => (dconv_inv_cancel_2 (g2 A0) (by simp [g2]) n).symm) hlog2 hsum2

theorem g3_sum_asymp {A0 : ℕ} (hA0 : 1 ≤ A0) (h6 : 6 ∣ A0) :
    ∃ C3 > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      |∑ n ∈ Icc 1 N, g3 A0 n - (∑' m : ℕ, h3 A0 m) * (Real.log (N : ℝ)) ^ 3 / 6| ≤ C3 * (1 + Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨_, hmul3, _, hlog3, _, hsum3, _, _⟩ := h2_h3_euler_props hA0 h6
  exact conv_sum_asymp_3 (g3 A0) (h3 A0) hmul3.1
    (fun n => (dconv_inv_cancel_3 (g3 A0) (by simp [g3]) n).symm) hlog3 hsum3

/-! ### 13. Exact coprime-restriction lemma for `y_r^*` -/

lemma sum_inv_totient_divisors_eq {q : ℕ} (hq : Squarefree q) :
    ∑ d ∈ q.divisors, (1 : ℝ) / (d.totient : ℝ) = (q : ℝ) / (q.totient : ℝ) := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  induction q using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      let r := m / p
      have hmul : p * r = m := Nat.mul_div_cancel' hpm
      have hcop : p.Coprime r := by
        refine hp.coprime_iff_not_dvd.mpr fun hd => hp.not_isUnit (hq p ?_)
        obtain ⟨k, hk⟩ := hd; exact ⟨k, by rw [← hmul, hk]; ring⟩
      have hr_sf : Squarefree r := (Nat.squarefree_mul hcop).mp (hmul.symm ▸ hq) |>.2
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_sf.ne_zero
      have hr_lt : r < m := by have := hp.two_le; nlinarith
      have hih := ih r hr_lt hr_sf hr_pos
      have hdiv_prod : ∑ d ∈ (p * r).divisors, (1 : ℝ) / (d.totient : ℝ) =
          (1 + 1 / (p.totient : ℝ)) * ∑ d ∈ r.divisors, (1 : ℝ) / (d.totient : ℝ) := by
        have hf : IsMul (fun n => if n = 0 then 0 else (1 : ℝ) / (n.totient : ℝ)) := by
          refine ⟨by simp, by simp, fun a b hc => ?_⟩
          by_cases ha : a = 0
          · subst ha; simp
          by_cases hb : b = 0
          · subst hb; simp
          simp only [mul_eq_zero, ha, hb, or_self, ↓reduceIte, Nat.totient_mul hc, Nat.cast_mul]; ring
        have h1 : IsMul (fun n => if n = 0 then 0 else (1 : ℝ)) :=
          ⟨by simp, by simp, fun a b _ => by by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]⟩
        have hconv := (dconv_isMul hf h1).2.2 p r hcop
        have heq : ∀ n, 1 ≤ n → dconv (fun k => if k = 0 then 0 else (1 : ℝ) / (k.totient : ℝ))
            (fun k => if k = 0 then 0 else (1 : ℝ)) n = ∑ d ∈ n.divisors, (1 : ℝ) / (d.totient : ℝ) := by
          intro n hn
          unfold dconv; apply sum_congr rfl; intro d hd
          have hdvd := (Nat.mem_divisors.mp hd).1
          have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdvd hn).ne'
          have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdvd) (Nat.pos_of_ne_zero hd0)).ne'
          simp [hd0, hq0]
        rw [heq (p * r) (Nat.mul_pos hp.pos hr_pos), heq p hp.pos, heq r hr_pos] at hconv
        rw [hconv, hp.divisors, sum_pair hp.ne_one.symm]; simp
      rw [← hmul, hdiv_prod, hih, Nat.totient_mul hcop, Nat.totient_prime hp]
      push_cast [Nat.cast_sub hp.one_le]
      have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hr_tot0 : (r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr_pos).ne'
      field_simp [hp1, hr_tot0]; ring

lemma sum_inv_totient_mul_log_eq {q : ℕ} (hq : Squarefree q) :
    ∑ d ∈ q.divisors, (1 : ℝ) / (d.totient : ℝ) * Real.log (d : ℝ) =
      ((q : ℝ) / (q.totient : ℝ)) * ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / (p : ℝ) := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  have hlog : ∀ d ∈ q.divisors, Real.log (d : ℝ) = ∑ p ∈ d.primeFactors, Real.log (p : ℝ) := by
    intro d hd
    have hdsf : Squarefree d := hq.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
    have hdpos : 0 < d := Nat.pos_of_ne_zero hdsf.ne_zero
    have hprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hdsf
    conv_lhs => rw [← hprod, Nat.cast_prod]
    rw [Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  have hrew : ∑ d ∈ q.divisors, (1 : ℝ) / (d.totient : ℝ) * Real.log (d : ℝ) =
      ∑ p ∈ q.primeFactors, Real.log (p : ℝ) * ∑ d ∈ q.divisors.filter (fun d => p ∣ d), (1 : ℝ) / (d.totient : ℝ) := by
    have h1 : ∀ d ∈ q.divisors, (1 : ℝ) / (d.totient : ℝ) * Real.log (d : ℝ) =
        ∑ p ∈ q.primeFactors, if p ∣ d then Real.log (p : ℝ) * ((1 : ℝ) / (d.totient : ℝ)) else 0 := by
      intro d hd
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdvd hqpos).ne'
      rw [hlog d hd, mul_sum, ← sum_filter]
      refine sum_congr ?_ (fun p _ => by ring)
      ext p; simp only [mem_filter, Nat.mem_primeFactors]
      constructor
      · intro hp; exact ⟨⟨hp.1, hp.2.1.trans hdvd, hqpos.ne'⟩, hp.2.1⟩
      · rintro ⟨⟨hp_pr, _, _⟩, hpd⟩; exact ⟨hp_pr, hpd, hd0⟩
    rw [sum_congr rfl h1, sum_comm]
    apply sum_congr rfl; intro p _; rw [← sum_filter, mul_sum]
  rw [hrew, mul_sum]
  apply sum_congr rfl; intro p hp
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  let r := q / p
  have hmul : p * r = q := Nat.mul_div_cancel' hp_dvd
  have hcop : p.Coprime r := hp_pr.coprime_iff_not_dvd.mpr fun hd => hp_pr.not_isUnit (hq p ⟨r / p, by rw [← hmul, mul_assoc, Nat.mul_div_cancel' hd]⟩)
  have hr_sf : Squarefree r := (Nat.squarefree_mul hcop).mp (hmul.symm ▸ hq) |>.2
  have hbij : ∑ d ∈ q.divisors.filter (fun d => p ∣ d), (1 : ℝ) / (d.totient : ℝ) =
      (1 / (p.totient : ℝ)) * ∑ e ∈ r.divisors, (1 : ℝ) / (e.totient : ℝ) := by
    rw [mul_sum]
    symm
    refine sum_bij (fun e _ => p * e) ?_ ?_ ?_ ?_
    · intro e he
      simp only [mem_filter, Nat.mem_divisors] at he ⊢
      exact ⟨⟨hmul ▸ mul_dvd_mul_left p he.1, hqpos.ne'⟩, dvd_mul_right p e⟩
    · intro e1 _ e2 _ h; exact Nat.eq_of_mul_eq_mul_left hp_pr.pos h
    · intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd
      obtain ⟨e, rfl⟩ := hd.2
      refine ⟨e, Nat.mem_divisors.mpr ⟨?_, hr_sf.ne_zero⟩, rfl⟩
      exact (mul_dvd_mul_iff_left hp_pr.ne_zero).mp (hmul.symm ▸ hd.1.1)
    · intro e he
      have he_dvd := (Nat.mem_divisors.mp he).1
      have hcop_pe : p.Coprime e := hcop.coprime_dvd_right he_dvd
      rw [Nat.totient_mul hcop_pe, Nat.cast_mul]; ring
  rw [hbij, sum_inv_totient_divisors_eq hr_sf, ← hmul, Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pr.ne_zero
  have hpt0 : (p.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hp_pr.pos).ne'
  have hrt0 : (r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hr_sf.ne_zero)).ne'
  field_simp [hp0, hpt0, hrt0]

theorem g1_coprime_sum_asymp {A0 : ℕ} (hA0 : 1 ≤ A0) :
    ∃ C > (0 : ℝ), ∀ q : ℕ, Squarefree q → q.Coprime A0 → ∀ N : ℕ, 1 ≤ N →
      |((q : ℝ) / (q.totient : ℝ)) *
          (∑ m ∈ (Icc 1 N).filter (fun m => m.Coprime q), g1 A0 m) -
        ((A0.totient : ℝ) / (A0 : ℝ)) * Real.log (N : ℝ)| ≤
        ((q : ℝ) / (q.totient : ℝ)) * (C + ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / (p : ℝ)) := by
  obtain ⟨C1, hC1, hG1⟩ := g1_sum_asymp hA0
  refine ⟨3 * C1 + 2, by linarith, fun q hq hqA N hN => ?_⟩
  let H (z : ℕ) : ℝ := ∑ m ∈ (Icc 1 z).filter (fun m => m.Coprime q), g1 A0 m
  let G (z : ℕ) : ℝ := ∑ n ∈ Icc 1 z, g1 A0 n
  have hH_nn : ∀ z, 0 ≤ H z := fun z => sum_nonneg fun m _ => by dsimp [g1]; split_ifs <;> positivity
  have hG_part : G N = ∑ d ∈ q.divisors, (1 : ℝ) / (d.totient : ℝ) * H (N / d) := by
    have hG_sf : G N = ∑ n ∈ (Icc 1 N).filter Squarefree, g1 A0 n := by
      dsimp [G]; symm
      refine sum_subset (filter_subset _ _) fun n hn hnot => ?_
      have hnsf : ¬ Squarefree n := fun h => hnot (mem_filter.mpr ⟨hn, h⟩)
      simp [g1, hnsf]
    have h1 : ∀ d ∈ q.divisors, (1 : ℝ) / (d.totient : ℝ) * H (N / d) =
        ∑ n ∈ ((Icc 1 N).filter Squarefree).filter (fun n => Nat.gcd n q = d), g1 A0 n := by
      intro d hd
      have hd_dvd := (Nat.mem_divisors.mp hd).1
      have hd_sf : Squarefree d := hq.squarefree_of_dvd hd_dvd
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sf.ne_zero
      have hdA : d.Coprime A0 := hqA.coprime_dvd_left hd_dvd
      have hH_sf : H (N / d) = ∑ m ∈ ((Icc 1 (N / d)).filter (fun m => m.Coprime q)).filter Squarefree, g1 A0 m := by
        dsimp [H]; symm
        refine sum_subset (filter_subset _ _) fun m hm hnot => ?_
        have hnsf : ¬ Squarefree m := fun h => hnot (mem_filter.mpr ⟨hm, h⟩)
        simp [g1, hnsf]
      rw [hH_sf, mul_sum]
      refine sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [mem_filter, mem_Icc] at hm ⊢
        have hdmN : d * m ≤ N := by have := (Nat.le_div_iff_mul_le hd_pos).mp hm.1.1.2; linarith [mul_comm d m]
        have hcop_dm : d.Coprime m := (hm.1.2.coprime_dvd_right hd_dvd).symm
        have hsf_dm : Squarefree (d * m) := (Nat.squarefree_mul hcop_dm).mpr ⟨hd_sf, hm.2⟩
        refine ⟨⟨⟨Nat.mul_pos hd_pos hm.1.1.1, hdmN⟩, hsf_dm⟩, ?_⟩
        have hq_eq : q = d * (q / d) := (Nat.mul_div_cancel' hd_dvd).symm
        have hm_qd : m.Coprime (q / d) := hm.1.2.coprime_dvd_right (Nat.div_dvd_of_dvd hd_dvd)
        rw [hq_eq, Nat.gcd_mul_left, hm_qd.gcd_eq_one, mul_one]
      · intro m1 _ m2 _ h; exact Nat.eq_of_mul_eq_mul_left hd_pos h
      · intro n hn
        simp only [mem_filter, mem_Icc] at hn
        have hdn : d ∣ n := hn.2 ▸ Nat.gcd_dvd_left n q
        let m := n / d
        have hmul : d * m = n := Nat.mul_div_cancel' hdn
        have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hn.1.1.1 hdn) hd_pos
        have hmN : m ≤ N / d := Nat.div_le_div_right hn.1.1.2
        have hcop_m_qd : m.Coprime (q / d) := by
          have hgcd : Nat.gcd (d * m) (d * (q / d)) = d := by rw [hmul, Nat.mul_div_cancel' hd_dvd]; exact hn.2
          rw [Nat.gcd_mul_left] at hgcd
          exact Nat.eq_of_mul_eq_mul_left hd_pos (by simpa using hgcd)
        have hcop_m_d : m.Coprime d := by
          refine Nat.coprime_of_dvd fun p hp hpm hpd => hp.not_isUnit (hn.1.2 p ?_)
          obtain ⟨a, ha⟩ := hpd; obtain ⟨b, hb⟩ := hpm
          exact ⟨a * b, by rw [← hmul, ha, hb]; ring⟩
        have hcop_mq : m.Coprime q := by
          rw [← Nat.mul_div_cancel' hd_dvd]; exact hcop_m_d.mul_right hcop_m_qd
        have hsf_m : Squarefree m := hn.1.2.squarefree_of_dvd (Nat.div_dvd_of_dvd hdn)
        exact ⟨m, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hmN⟩, hcop_mq⟩, hsf_m⟩, hmul⟩
      · intro m hm
        simp only [mem_filter] at hm
        have hcop_md : d.Coprime m := (hm.1.2.coprime_dvd_right hd_dvd).symm
        rw [(g1_isMul A0).2.2 d m hcop_md, show g1 A0 d = 1 / (d.totient : ℝ) by rw [g1, if_pos ⟨hd_sf, hdA⟩]]
    rw [sum_congr rfl h1, sum_fiberwise_of_maps_to (s := (Icc 1 N).filter Squarefree) (t := q.divisors)
      (g := fun n => Nat.gcd n q) (fun n _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n q, hq.ne_zero⟩), ← hG_sf]
  -- Now compare (q / phi(q)) * H N - G N = sum_{d | q} (1 / phi(d)) * (H N - H (N / d))
  have hdiff_eq : ((q : ℝ) / (q.totient : ℝ)) * H N - G N =
      ∑ d ∈ q.divisors, (1 : ℝ) / (d.totient : ℝ) * (H N - H (N / d)) := by
    rw [hG_part, ← sum_inv_totient_divisors_eq hq, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl; intro d _; ring
  have hdiff_nn : 0 ≤ ((q : ℝ) / (q.totient : ℝ)) * H N - G N := by
    rw [hdiff_eq]
    apply sum_nonneg; intro d _
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    dsimp [H]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => by dsimp [g1]; split_ifs <;> positivity)
    intro m hm
    simp only [mem_filter, mem_Icc] at hm ⊢
    exact ⟨⟨hm.1.1, hm.1.2.trans (Nat.div_le_self N d)⟩, hm.2⟩
  have hdiff_ub : ((q : ℝ) / (q.totient : ℝ)) * H N - G N ≤
      ((q : ℝ) / (q.totient : ℝ)) * ((2 * C1 + 2) + ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / (p : ℝ)) := by
    rw [hdiff_eq]
    have hpt : ∀ d ∈ q.divisors, H N - H (N / d) ≤ 2 * C1 + 2 + Real.log (d : ℝ) := by
      intro d hd
      have hd_dvd := (Nat.mem_divisors.mp hd).1
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hq.ne_zero)
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hsub_H : H N - H (N / d) ≤ G N - G (N / d) := by
        dsimp [H, G]
        have hIcc : Icc 1 N = Icc 1 (N / d) ∪ Ioc (N / d) N := by
          ext x; simp only [mem_Icc, mem_Ioc, mem_union]
          have hle := Nat.div_le_self N d
          constructor
          · rintro ⟨hx1, hx2⟩
            by_cases h : x ≤ N / d
            · exact Or.inl ⟨hx1, h⟩
            · exact Or.inr ⟨by omega, hx2⟩
          · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
            · exact ⟨hx1, hx2.trans hle⟩
            · exact ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hx1), hx2⟩
        have hdisj : Disjoint (Icc 1 (N / d)) (Ioc (N / d) N) := by
          rw [disjoint_left]; intro x hx1 hx2; simp only [mem_Icc, mem_Ioc] at hx1 hx2; omega
        rw [hIcc, filter_union, sum_union (disjoint_filter_filter hdisj), sum_union hdisj,
            add_sub_cancel_left, add_sub_cancel_left]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun m _ _ => by dsimp [g1]; split_ifs <;> positivity)
      have hG_diff : G N - G (N / d) ≤ 2 * C1 + 2 + Real.log (d : ℝ) := by
        have hGN := hG1 N hN
        have htot_le : (A0.totient : ℝ) / (A0 : ℝ) ≤ 1 :=
          (div_le_one (by exact_mod_cast hA0)).mpr (by exact_mod_cast Nat.totient_le A0)
        have htot_nn : 0 ≤ (A0.totient : ℝ) / (A0 : ℝ) := by positivity
        by_cases hq0 : N / d = 0
        · have hNd : N < d := Nat.div_eq_zero_iff.mp hq0 |>.resolve_left (by omega)
          have hG0 : G (N / d) = 0 := by simp [G, hq0]
          rw [hG0, sub_zero]
          have hlog_le : Real.log (N : ℝ) ≤ Real.log (d : ℝ) := Real.log_le_log hN0 (by exact_mod_cast hNd.le)
          have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
          rw [abs_le] at hGN
          have h1 : (A0.totient : ℝ) / (A0 : ℝ) * Real.log (N : ℝ) ≤ Real.log (d : ℝ) := by nlinarith
          linarith
        · have hq1 : 1 ≤ N / d := Nat.pos_of_ne_zero hq0
          have hGq := hG1 (N / d) hq1
          have hq_pos : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast hq1
          have hlt2 : (N : ℝ) / (d : ℝ) ≤ 2 * ((N / d : ℕ) : ℝ) := by
            have hlt := Nat.lt_div_mul_add hd1 (a := N)
            have hr : (N : ℝ) < ((N / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast hlt
            have hq1r : (1 : ℝ) ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast hq1
            rw [div_le_iff₀ hd0]; nlinarith
          have hlog_sub : Real.log (N : ℝ) - Real.log ((N / d : ℕ) : ℝ) ≤ Real.log (d : ℝ) + 1 := by
            have h1 : Real.log ((N : ℝ) / (d : ℝ)) ≤ Real.log (2 * ((N / d : ℕ) : ℝ)) :=
              Real.log_le_log (by positivity) hlt2
            rw [Real.log_div hN0.ne' hd0.ne', Real.log_mul (by norm_num) hq_pos.ne'] at h1
            have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
          rw [abs_le] at hGN hGq
          have hlog_d_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
          have hprod : (A0.totient : ℝ) / (A0 : ℝ) * (Real.log (N : ℝ) - Real.log ((N / d : ℕ) : ℝ)) ≤ Real.log (d : ℝ) + 1 := by
            have hnn : 0 ≤ Real.log (N : ℝ) - Real.log ((N / d : ℕ) : ℝ) :=
              sub_nonneg.mpr (Real.log_le_log hq_pos (by exact_mod_cast Nat.div_le_self N d))
            nlinarith
          linarith
      exact hsub_H.trans hG_diff
    calc ∑ d ∈ q.divisors, (1 : ℝ) / (d.totient : ℝ) * (H N - H (N / d))
        ≤ ∑ d ∈ q.divisors, (1 : ℝ) / (d.totient : ℝ) * (2 * C1 + 2 + Real.log (d : ℝ)) := by
          apply sum_le_sum; intro d hd
          exact mul_le_mul_of_nonneg_left (hpt d hd) (by positivity)
      _ = (2 * C1 + 2) * (∑ d ∈ q.divisors, (1 : ℝ) / (d.totient : ℝ)) +
          ∑ d ∈ q.divisors, (1 : ℝ) / (d.totient : ℝ) * Real.log (d : ℝ) := by
          rw [mul_sum, ← sum_add_distrib]
          apply sum_congr rfl; intro d _; ring
      _ = ((q : ℝ) / (q.totient : ℝ)) * ((2 * C1 + 2) + ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / (p : ℝ)) := by
          rw [sum_inv_totient_divisors_eq hq, sum_inv_totient_mul_log_eq hq]; ring
  have hGN := hG1 N hN
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) / (q.totient : ℝ) :=
    (one_le_div (by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq.ne_zero))).mpr
      (by exact_mod_cast Nat.totient_le q)
  have hsum_p_nn : 0 ≤ ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / (p : ℝ) :=
    sum_nonneg fun p hp => div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)) (Nat.cast_nonneg _)
  rw [abs_le] at hGN ⊢
  constructor <;> nlinarith

end
end OMAA282175H2


theorem OMA.solution : OMA.R_oeis_a282175_R1_H3_R1.H2 := by
  refine ⟨OMAPNT.prime_number_theorem, OMAA282175H2.mertens_first, ?_⟩
  intro A hA h6
  obtain ⟨_, _, _, _, _, _, h3eq, hc3_lb⟩ := OMAA282175H2.h2_h3_euler_props hA h6
  obtain ⟨C2, hC2, hG2⟩ := OMAA282175H2.g2_sum_asymp hA h6
  obtain ⟨C3, hC3, hG3⟩ := OMAA282175H2.g3_sum_asymp hA h6
  obtain ⟨C1, hC1, hG1⟩ := OMAA282175H2.g1_coprime_sum_asymp hA
  let C : ℝ := max C1 (max C2 C3)
  have hC : 0 < C := lt_of_lt_of_le hC1 (le_max_left _ _)
  have hC1_le : C1 ≤ C := le_max_left _ _
  have hC2_le : C2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC3_le : C3 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨∑' m : ℕ, OMAA282175H2.h2 A m, ∑' m : ℕ, OMAA282175H2.h3 A m, C, hC, h3eq, hc3_lb, ?_, ?_, ?_⟩
  · intro N hN
    exact (hG2 N hN).trans (mul_le_mul_of_nonneg_right hC2_le
      (by linarith [Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)]))
  · intro N hN
    exact (hG3 N hN).trans (mul_le_mul_of_nonneg_right hC3_le (sq_nonneg _))
  · intro q hq hqA N hN
    exact (hG1 q hq hqA N hN).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
