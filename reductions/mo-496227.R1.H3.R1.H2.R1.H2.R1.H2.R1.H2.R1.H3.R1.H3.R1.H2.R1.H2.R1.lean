import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_496227 MatrixGroups Set MeasureTheory Filter
open scoped Topology

open private density μ kernel coshWeight remaining truncation envelope prefixNorm
  tailNorm moment from OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
open private kernel_nonneg kernel_le ae_above_one tailNorm_nonneg density_integrable
  envelope_nonneg weighted_integrable prefix_le prefix_measurable prefix_error
  moment_le_add moment_budget from OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

namespace OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-- One normalized eigenform has a positive central margin over every finite
sum of its negative Taylor moments. The bound uses the full Mellin density. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) → k % 4 = 0 →
    ∃ (f : LevelOneCuspForm k) (δ : ℝ), IsNormalizedHeckeEigenform f ∧ 0 < δ ∧
      ∀ r : ℕ,
        (∑ j ∈ Finset.range r, max 0 (-moment (density f) (j + 1))) + δ ≤ moment (density f) 0

/-- The prescribed Fourier and Taylor errors vanish as their cutoffs increase. -/
def H2 : Prop :=
  ∀ k : ℕ,
    (∀ A : ℝ, 0 ≤ A → Tendsto (fun N ↦ tailNorm k N A) atTop (𝓝 0)) ∧
    Tendsto (fun r ↦ ∫ t, envelope k t * remaining r t ∂μ) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro hMargin hLimits k hk hd hk4
  obtain ⟨f, δ, hf, hδ, hMargin⟩ := hMargin k hk hd hk4
  refine ⟨f, hf, ?_⟩
  intro A hA
  let D := density f
  let R := envelope k
  let W := ∫ t, R t * coshWeight t ∂μ
  have hFourier : Tendsto (fun N ↦ tailNorm k N A * W) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((hLimits k).1 A hA.1.le).mul_const W
  have hsmall : 0 < δ / 3 := by positivity
  obtain ⟨N, hN, hEsmall⟩ := ((eventually_ge_atTop k).and
    (hFourier.eventually_lt_const hsmall)).exists
  let P := truncation f N
  let E := tailNorm k N A
  let B := prefixNorm f N
  have hE : 0 ≤ E := tailNorm_nonneg hA.1.le
  have hTaylor : Tendsto (fun r ↦ B * (∫ t, R t * remaining r t ∂μ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((hLimits k).2).const_mul B
  obtain ⟨r, hBsmall⟩ := (hTaylor.eventually_lt_const hsmall).exists
  have hR0 : ∀ᵐ t ∂μ, 0 ≤ R t := ae_above_one.mono fun t ht ↦ envelope_nonneg k ht
  have hPbd : ∀ᵐ t ∂μ, |P t| ≤ B * R t := ae_above_one.mono fun t ht ↦ prefix_le f ht
  have hErr : ∀ᵐ t ∂μ, |D t - P t| ≤ E * R t :=
    ae_above_one.mono fun _ ht ↦ prefix_error hA hN ht
  have hDbd : ∀ᵐ t ∂μ, |D t| ≤ (B + E) * R t := by
    filter_upwards [hPbd, hErr] with t hp he
    calc
      _ = |P t + (D t - P t)| := by ring_nf
      _ ≤ |P t| + |D t - P t| := abs_add_le _ _
      _ ≤ _ := by rw [add_mul]; linarith
  have hDm : AEStronglyMeasurable D μ :=
    ((density_integrable hk f ((k : ℝ) / 2)).mono_set (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
  have hPm : AEStronglyMeasurable P μ := prefix_measurable f
  have hRm : AEStronglyMeasurable R μ := by unfold R envelope; fun_prop
  have hRbd : ∀ᵐ t ∂μ, |R t| ≤ 1 * R t :=
    hR0.mono fun t ht ↦ by simp [abs_of_nonneg ht]
  have hKm (j : ℕ) : AEStronglyMeasurable (fun t ↦ kernel t j) μ := by unfold kernel; fun_prop
  have hRi (j : ℕ) : Integrable (fun t ↦ R t * kernel t j) μ :=
    weighted_integrable hRm (hKm j) hRbd (fun t ↦ kernel_nonneg t j) (fun t ↦ kernel_le t j)
  have hPi (j : ℕ) : Integrable (fun t ↦ P t * kernel t j) μ :=
    weighted_integrable hPm (hKm j) hPbd (fun t ↦ kernel_nonneg t j) (fun t ↦ kernel_le t j)
  have hDi (j : ℕ) : Integrable (fun t ↦ D t * kernel t j) μ :=
    weighted_integrable hDm (hKm j) hDbd (fun t ↦ kernel_nonneg t j) (fun t ↦ kernel_le t j)
  have hMR (j : ℕ) : 0 ≤ moment R j :=
    integral_nonneg_of_ae (hR0.mono fun t ht ↦ mul_nonneg ht (kernel_nonneg t j))
  have hCompare (j : ℕ) : moment D j ≤ moment P j + E * moment R j :=
    moment_le_add (hDi j) (hPi j) (hRi j) (hErr.mono fun t ht ↦ by
      linarith [le_abs_self (D t - P t)])
  have hHead (j : ℕ) :
      max 0 (-moment P (j + 1)) ≤ max 0 (-moment D (j + 1)) + E * moment R (j + 1) := by
    apply max_le
    · exact add_nonneg (le_max_left _ _) (mul_nonneg hE (hMR _))
    · linarith [hCompare (j + 1), le_max_right (0 : ℝ) (-moment D (j + 1))]
  have hs := Finset.sum_le_sum (s := Finset.range r) (fun j _ ↦ hHead j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hBudget := mul_le_mul_of_nonneg_left (moment_budget k r hRi) hE
  rw [mul_add] at hBudget
  change _ ≤ E * W at hBudget
  change E * W < δ / 3 at hEsmall
  have hDmargin := hMargin r
  change (∑ j ∈ Finset.range r, max 0 (-moment D (j + 1))) + δ ≤ moment D 0 at hDmargin
  refine ⟨N, r, hN, ?_⟩
  change (∑ j ∈ Finset.range r, max 0 (-moment P (j + 1))) +
    B * (∫ t, R t * remaining r t ∂μ) + E * W < moment P 0
  linarith only [hDmargin, hs, hBudget, hCompare 0, hEsmall, hBsmall]

end OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
