import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set MeasureTheory Filter
open scoped Topology

open private μ kernel coshWeight remaining envelope tailNorm mode ratio from OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
open private kernel_hasSum remaining_nonneg remaining_le ae_above_one
  ratio_lt_one tailNorm_nonneg envelope_nonneg envelope_integrable geom_bound from OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

namespace OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2

private theorem fourier_error_tendsto (k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    Tendsto (fun N ↦ tailNorm k N A) atTop (𝓝 0) := by
  have hratio : 0 ≤ ratio := (Real.exp_pos _).le
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hratio ratio_lt_one).comp
    (tendsto_sub_atTop_nat k)
  have hlim : Tendsto (fun N : ℕ ↦ tailNorm k k A * ratio ^ (N - k)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using hpow.const_mul (tailNorm k k A)
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ tailNorm_nonneg hA) _ hlim
  filter_upwards [eventually_ge_atTop k] with N hN
  have hg := geom_bound (Nat.le_refl k) (N - k)
  rw [Nat.add_sub_of_le hN] at hg
  calc
    tailNorm k N A = (A / (1 - ratio)) * (((N + 1 : ℕ) : ℝ) ^ k * mode N 1) := by
      unfold tailNorm
      ring
    _ ≤ (A / (1 - ratio)) * ((((k + 1 : ℕ) : ℝ) ^ k * mode k 1) * ratio ^ (N - k)) :=
      mul_le_mul_of_nonneg_left hg (div_nonneg hA (sub_nonneg.mpr ratio_lt_one.le))
    _ = tailNorm k k A * ratio ^ (N - k) := by
      unfold tailNorm
      ring

private theorem remaining_tendsto (t : ℝ) :
    Tendsto (fun r ↦ remaining r t) atTop (𝓝 0) := by
  have h := (kernel_hasSum t).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have he (r : ℕ) : remaining r t = coshWeight t - ∑ j ∈ Finset.range (r + 1), kernel t j := by
    rw [Finset.sum_range_succ', show kernel t 0 = 1 by simp [kernel]]
    unfold remaining
    ring
  simp_rw [he]
  simpa only [Function.comp_apply, sub_self] using
    (tendsto_const_nhds (x := coshWeight t)).sub h

private theorem taylor_error_tendsto (k : ℕ) :
    Tendsto (fun r ↦ ∫ t, envelope k t * remaining r t ∂μ) atTop (𝓝 0) := by
  have hm (r : ℕ) : AEStronglyMeasurable (fun t ↦ envelope k t * remaining r t) μ := by
    unfold envelope remaining coshWeight kernel
    fun_prop
  have h := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun r t ↦ envelope k t * remaining r t) (f := fun _ ↦ 0)
    (fun t ↦ envelope k t * coshWeight t) hm (envelope_integrable k)
    (fun r ↦ ae_above_one.mono fun t ht ↦ by
      have h0 := envelope_nonneg k ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (remaining_nonneg r t))]
      exact mul_le_mul_of_nonneg_left (remaining_le r t) h0)
    (Eventually.of_forall fun t ↦ by
      simpa only [mul_zero] using (remaining_tendsto t).const_mul (envelope k t))
  simpa only [integral_zero] using h

end OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro k
  exact ⟨OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2.fourier_error_tendsto k,
    OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2.taylor_error_tendsto k⟩
