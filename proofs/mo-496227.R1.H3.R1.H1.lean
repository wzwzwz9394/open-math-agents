import OMAReductions.R_mo_496227_R1_H3_R1

/-! Two absolutely convergent Mellin integrals dominate the normalized integrand. -/

-- Credit: @bigdegenenergy

open OMA.S_mo_496227 OMA.R_mo_496227_R1_H3_R1
open Set MeasureTheory

private noncomputable def kernel (k : ℕ) (x u : ℝ) : ℝ :=
  if k % 4 = 0 then Real.cosh (x * u)
  else if x = 0 then u else Real.sinh (x * u) / x

private theorem kernel_half_bound (k : ℕ) {t : ℝ} (ht : 0 < t) :
    kernel k (1 / 2) |Real.log t| ≤ t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ) := by
  have h (u : ℝ) :
      kernel k (1 / 2) u ≤ Real.exp ((1 / 2) * u) + Real.exp (-((1 / 2) * u)) := by
    by_cases hk : k % 4 = 0
    · simp only [kernel, if_pos hk, Real.cosh_eq]
      linarith [Real.exp_pos ((1 / 2) * u), Real.exp_pos (-((1 / 2) * u))]
    · simp only [kernel, if_neg hk, show (1 / 2 : ℝ) ≠ 0 by norm_num, if_false, Real.sinh_eq]
      linarith [Real.exp_pos (-((1 / 2) * u))]
  refine (h _).trans_eq ?_
  rw [Real.rpow_def_of_pos ht, Real.rpow_def_of_pos ht, mul_neg,
    mul_comm (Real.log t) (1 / 2)]
  rcases le_total 0 (Real.log t) with hl | hl
  · rw [abs_of_nonneg hl]
  · rw [abs_of_nonpos hl, mul_neg, neg_neg, add_comm]

theorem OMA.solution : OMA.R_mo_496227_R1_H3_R1.H1 := by
  intro k hk f x hx
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let z (t : ℝ) := f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))
  let r : ℝ := (k : ℝ) / 2 - 1
  have hM (y : ℝ) : Integrable (fun t ↦ t ^ y * ‖z t‖) μ := by
    let s : ℝ := y + 1
    have hm := ((CuspForm.isStrongFEPair hk f).hasMellin (s : ℂ)).1
    change Integrable (fun t : ℝ ↦ (t : ℂ) ^ ((s : ℂ) - 1) • z t) μ at hm
    have hs : (s : ℂ) - 1 = (y : ℂ) := by push_cast [s]; ring
    rw [hs] at hm
    apply (integrableOn_congr_fun ?_ measurableSet_Ioi).mp hm.norm
    intro t ht
    change ‖(t : ℂ) ^ (y : ℂ) • z t‖ = t ^ y * ‖z t‖
    rw [← Complex.ofReal_cpow (mem_Ioi.mp ht).le, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _)]
  let B (t : ℝ) := t ^ (r + 1 / 2) * ‖z t‖ + t ^ (r + -(1 / 2)) * ‖z t‖
  have hB : Integrable B μ := (hM _).add (hM _)
  have hz : ContinuousOn (fun t ↦ (z t).re) (Ioi 0) :=
    Complex.continuous_re.comp_continuousOn
      ((show Continuous (f : UpperHalfPlane → ℂ) by fun_prop).comp_continuousOn
        UpperHalfPlane.continuousOn_ofComplex_I_mul)
  have hK : Measurable (fun t : ℝ ↦ kernel k x |Real.log t|) := by
    unfold kernel
    split_ifs <;> fun_prop
  have hr : Measurable (fun t : ℝ ↦ t ^ r) := by fun_prop
  have hsign : Measurable (fun t : ℝ ↦ if k % 4 = 0 ∨ 1 ≤ t then (1 : ℝ) else -1) := by
    by_cases h : k % 4 = 0
    · simp [h]
    · simp only [h, false_or]
      exact measurable_const.piecewise measurableSet_Ici measurable_const
  apply hB.mono'
  · exact (hsign.aestronglyMeasurable.mul
      (hr.aestronglyMeasurable.mul (hz.aestronglyMeasurable measurableSet_Ioi))).mul
        hK.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := mem_Ioi.mp ht
  have hs : |(if k % 4 = 0 ∨ 1 ≤ t then (1 : ℝ) else -1)| = 1 := by split <;> norm_num
  simp only [Real.norm_eq_abs, abs_mul, hs, one_mul]
  have hK₀ : 0 ≤ kernel k x |Real.log t| := kernel_nonneg k (abs_nonneg _) x
  change |t ^ r| * |(z t).re| * |kernel k x (|Real.log t|)| ≤ B t
  rw [abs_of_nonneg (Real.rpow_nonneg ht'.le _), abs_of_nonneg hK₀]
  have hle : kernel k x |Real.log t| ≤ t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ) :=
    (kernel_mono k (abs_nonneg _) hx.1 (by norm_num) hx.2).trans (kernel_half_bound k ht')
  calc
    _ ≤ (t ^ r * ‖z t‖) * (t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ)) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Real.rpow_nonneg ht'.le _))
        hle hK₀ (by positivity)
    _ = B t := by
      dsimp [B]
      rw [Real.rpow_add ht', Real.rpow_add ht']
      ring
