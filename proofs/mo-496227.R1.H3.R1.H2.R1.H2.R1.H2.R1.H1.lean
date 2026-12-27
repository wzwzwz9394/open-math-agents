import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MatrixGroups MeasureTheory Set
open OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1

namespace OMA.P_mo_496227_series

private noncomputable def W (t : ℝ) (j : ℕ) : ℝ :=
  (|Real.log t| / 2) ^ (2 * j) / ((2 * j).factorial : ℝ)

private theorem power_integrable (k : ℕ) (hk : 0 < (k : ℤ))
    (f : CuspForm 𝒮ℒ (k : ℤ)) (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) *
      (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re) (Ioi 0) := by
  have h := ((CuspForm.isStrongFEPair hk f).hasMellin (s : ℂ)).1
  change IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((s : ℂ) - 1) •
    f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) (Ioi 0) at h
  apply (Complex.reCLM.integrable_comp h).congr
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Filter.Eventually.of_forall (fun t ht ↦ by
    have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
    change (((t : ℂ) ^ ((s : ℂ) - 1)) •
      f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re = _
    rw [smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht',
      Complex.mul_re]
    simp)

private theorem envelope_integrable (k : ℕ) (hk : 0 < (k : ℤ))
    (f : CuspForm 𝒮ℒ (k : ℤ)) (c : ℝ) :
    let D (t : ℝ) := c * (t ^ ((k : ℝ) / 2 - 1) *
      (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re)
    IntegrableOn D (Ioi 0) ∧
      IntegrableOn (fun t ↦ |D t| * Real.cosh |Real.log t|) (Ioi 0) := by
  intro D
  refine ⟨(power_integrable k hk f ((k : ℝ) / 2)).const_mul c, ?_⟩
  let μ := volume.restrict (Ioi (0 : ℝ))
  let a (t : ℝ) := c * (t ^ ((k : ℝ) / 2 + 1 - 1) *
    (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re)
  let b (t : ℝ) := c * (t ^ ((k : ℝ) / 2 - 1 - 1) *
    (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re)
  have ha : Integrable a μ := (power_integrable k hk f ((k : ℝ) / 2 + 1)).const_mul c
  have hb : Integrable b μ := (power_integrable k hk f ((k : ℝ) / 2 - 1)).const_mul c
  change Integrable _ μ
  apply ((ha.add hb).const_mul (1 / 2 : ℝ)).abs.congr
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  refine Filter.Eventually.of_forall (fun t ht ↦ ?_)
  have ht' : 0 < t := mem_Ioi.mp ht
  change |(1 / 2 : ℝ) * (a t + b t)| = |D t| * Real.cosh |Real.log t|
  have hA : a t = D t * t := by
    dsimp [a, D]
    rw [show (k : ℝ) / 2 + 1 - 1 = ((k : ℝ) / 2 - 1) + 1 by ring,
      Real.rpow_add ht', Real.rpow_one]
    ring
  have hB : b t = D t * t⁻¹ := by
    dsimp [b, D]
    rw [sub_eq_add_neg ((k : ℝ) / 2 - 1), Real.rpow_add ht', Real.rpow_neg_one]
    ring
  rw [hA, hB, Real.cosh_abs, Real.cosh_log ht']
  rw [show (1 / 2 : ℝ) * (D t * t + D t * t⁻¹) = D t * ((t + t⁻¹) / 2) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (t + t⁻¹) / 2)]

private theorem half_mellin_series {D : ℝ → ℝ} {μ : Measure ℝ}
    (hD : Integrable D μ) (hB : Integrable (fun t ↦ |D t| * Real.cosh |Real.log t|) μ) :
    let M (j : ℕ) := ∫ t, D t * W t j ∂μ
    Summable (fun j : ℕ ↦ |M (j + 1)|) ∧
      HasSum (fun j : ℕ ↦ M (j + 1))
        ((∫ t, D t * Real.cosh (|Real.log t| / 2) ∂μ) - M 0) := by
  intro M
  let F (j : ℕ) (t : ℝ) := D t * W t j
  let B (j : ℕ) (t : ℝ) := |D t| * W t j
  have hw (t : ℝ) : HasSum (W t) (Real.cosh (|Real.log t| / 2)) := Real.hasSum_cosh _
  have hW0 (j : ℕ) (t : ℝ) : 0 ≤ W t j := by unfold W; positivity
  have hF (j : ℕ) : AEStronglyMeasurable (F j) μ :=
    hD.aestronglyMeasurable.mul (show AEStronglyMeasurable (fun t ↦ W t j) μ by unfold W; fun_prop)
  have hBsum (t : ℝ) : HasSum (fun j ↦ B j t) (|D t| * Real.cosh (|Real.log t| / 2)) :=
    (hw t).mul_left _
  have hI : Integrable (fun t ↦ ∑' j, B j t) μ := by
    simp_rw [(hBsum _).tsum_eq]
    refine hB.mono' (hD.abs.aestronglyMeasurable.mul (by fun_prop)) ?_
    exact Filter.Eventually.of_forall (fun t ↦ by
      have hc : Real.cosh (|Real.log t| / 2) ≤ Real.cosh |Real.log t| := by
        apply Real.cosh_le_cosh.mpr
        have h₀ := abs_nonneg (Real.log t)
        rw [abs_of_nonneg (by positivity : 0 ≤ |Real.log t| / 2), abs_of_nonneg h₀]
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.cosh_pos _).le)]
      exact mul_le_mul_of_nonneg_left hc (abs_nonneg _))
  have hnorm (j : ℕ) (t : ℝ) : ‖F j t‖ = B j t := by
    simp [F, B, Real.norm_eq_abs, abs_of_nonneg (hW0 j t)]
  have hBsumAE : ∀ᵐ t ∂μ, Summable (fun j ↦ B j t) :=
    Filter.Eventually.of_forall (fun t ↦ (hBsum t).summable)
  have hMS : HasSum M (∫ t, D t * Real.cosh (|Real.log t| / 2) ∂μ) :=
    hasSum_integral_of_dominated_convergence B hF
      (fun j ↦ Filter.Eventually.of_forall (fun t ↦ (hnorm j t).le)) hBsumAE hI
      (Filter.Eventually.of_forall (fun t ↦ (hw t).mul_left (D t)))
  have hBS : Summable (fun j ↦ ∫ t, B j t ∂μ) := by
    apply HasSum.summable (hasSum_integral_of_dominated_convergence B
      (fun j ↦ by simpa only [hnorm] using (hF j).norm) ?_ hBsumAE hI
      (Filter.Eventually.of_forall hBsum))
    exact fun j ↦ Filter.Eventually.of_forall (fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hW0 j t) : 0 ≤ B j t)])
  have habs : Summable (fun j ↦ |M j|) := by
    apply hBS.of_nonneg_of_le (fun j ↦ abs_nonneg (M j))
    intro j
    simpa only [M, ← hnorm, Real.norm_eq_abs] using (norm_integral_le_integral_norm (f := F j) (μ := μ))
  refine ⟨(summable_nat_add_iff 1).2 habs, ?_⟩
  simpa using (hasSum_nat_add_iff' 1).mpr hMS

theorem solution : H1 := by
  intro k hk f c
  obtain ⟨hD, hB⟩ := envelope_integrable k hk f c
  exact half_mellin_series hD hB

end OMA.P_mo_496227_series

theorem OMA.solution : OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mo_496227_series.solution
