import OMAReductions.R_Erdos1002_erdos_1002_R1_H1_R1

open MeasureTheory ProbabilityTheory Set Complex
open scoped FourierTransform NNReal Real

theorem OMA.solution : OMA.R_Erdos1002_erdos_1002_R1_H1_R1.H3 := by
  let γ : ℝ≥0 := ⟨(2 * π)⁻¹, by positivity⟩
  have hg : γ ≠ 0 := by
    intro h
    have hh : (0 : ℝ) < γ := by change 0 < (2 * π)⁻¹; positivity
    simp [h] at hh
  let f : ℝ → ℂ := fun x => exp ↑(-|x|)
  have calcF (w : ℝ) :
      Integrable (fun x : ℝ => exp (↑(-2 * π * x * w) * I) * f x) ∧
      𝓕 f w = ↑(cauchyPDFReal 0 γ w) := by
    let g := fun x : ℝ => exp (↑(-2 * π * x * w) * I) * f x
    let a : ℂ := 1 - 2 * π * w * I
    let b : ℂ := -1 - 2 * π * w * I
    have ha : 0 < a.re := by simp [a]
    have hb : b.re < 0 := by simp [b]
    have hl : EqOn g (fun x : ℝ => exp (a * x)) (Iic 0) := by
      intro x hx
      simp only [g, f, abs_of_nonpos (mem_Iic.mp hx), ← exp_add, a]
      push_cast
      congr 1
      ring
    have hr : EqOn g (fun x : ℝ => exp (b * x)) (Ioi 0) := by
      intro x hx
      simp only [g, f, abs_of_pos (mem_Ioi.mp hx), ← exp_add, b]
      push_cast
      congr 1
      ring
    have il := (integrableOn_congr_fun hl measurableSet_Iic).mpr
      (integrableOn_exp_mul_complex_Iic ha 0)
    have ir := (integrableOn_congr_fun hr measurableSet_Ioi).mpr
      (integrableOn_exp_mul_complex_Ioi hb 0)
    constructor
    · simpa [g, Iic_union_Ioi] using il.union ir
    rw [Real.fourier_real_eq_integral_exp_smul]
    change (∫ x, g x) = _
    rw [← intervalIntegral.integral_Iic_add_Ioi il ir,
      setIntegral_congr_fun measurableSet_Iic hl, setIntegral_congr_fun measurableSet_Ioi hr,
      integral_exp_mul_complex_Iic ha, integral_exp_mul_complex_Ioi hb]
    have na : a ≠ 0 := fun h => by simp [h] at ha
    have nb : b ≠ 0 := fun h => by simp [h] at hb
    have np : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [ofReal_zero, mul_zero, exp_zero, cauchyPDFReal_def', sub_zero]
    rw [show (γ : ℝ) = (2 * π)⁻¹ by rfl]
    have ab : a * b = -(1 + ((w : ℂ) * (2 * π)) ^ 2) := by
      unfold a b
      linear_combination (2 * (π : ℂ) * w) ^ 2 * Complex.I_sq
    have num : 1 * b + a * -1 = -2 := by unfold a b; ring
    push_cast
    rw [div_add_div _ _ na nb, num, ab, neg_div_neg_eq, show ((γ : ℝ) : ℂ) = (2 * (π : ℂ))⁻¹ by
      rw [show (γ : ℝ) = (2 * π)⁻¹ by rfl]; push_cast; rfl, inv_inv, div_inv_eq_mul,
      show (π : ℂ)⁻¹ * (2 * π) = 2 by field_simp, div_eq_mul_inv]
  have hf : Integrable f := by simpa using (calcF 0).1
  have he : 𝓕 f = fun w => ↑(cauchyPDFReal 0 γ w) := funext fun w => (calcF w).2
  have hi : Integrable (𝓕 f) := by
    rw [he]
    exact (integrable_cauchyPDFReal 0).ofReal
  intro t
  have hp : 0 < 2 * π := by positivity
  have inv := hf.fourierInv_fourier_eq hi
    (show ContinuousAt f (t / (2 * π)) by unfold f; fun_prop)
  rw [he, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at inv
  simp only [f, abs_div, abs_of_pos hp, ← neg_div, ← ofReal_exp] at inv
  rw [← inv, cauchyMeasure_of_scale_ne_zero 0 hg, charFun_apply_real,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF _ _)
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos 0 hg x).le,
    Complex.real_smul, smul_eq_mul, mul_comm]
  have e : -2 * π * x * (-t / (2 * π)) = t * x := by field_simp
  rw [e, ofReal_mul]
