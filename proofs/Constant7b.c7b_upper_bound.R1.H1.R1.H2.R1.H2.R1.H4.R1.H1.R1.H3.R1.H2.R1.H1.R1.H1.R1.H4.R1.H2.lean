import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1

-- Step Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2: hypothesis H2 of reduction Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1
-- Credit: @benfavre

namespace OMA.PC7b

open MeasureTheory Filter Set
open scoped Topology

noncomputable def halfPeriod : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)

def periodCoeff (n : ℕ) : ℚ :=
  (∏ j ∈ Finset.range n, ((1 / 2 : ℚ) + (j : ℚ))) / (n.factorial : ℚ)

def periodApprox (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.range N, periodCoeff n / (↑(4 * n + 1) : ℚ)

theorem asc_half (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2 : ℝ) = ∏ j ∈ Finset.range n, ((1 / 2 : ℝ) + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

theorem coeff_eq (n : ℕ) : Ring.choose ((1 / 2 : ℝ) + n - 1) n = (periodCoeff n : ℝ) := by
  rw [← Ring.multichoose_eq]
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, asc_half, nsmul_eq_mul] at h
  simp only [periodCoeff]
  push_cast
  rw [eq_div_iff (by positivity), mul_comm]
  exact h

theorem coeff_nonneg (n : ℕ) : (0 : ℝ) ≤ (periodCoeff n : ℝ) := by
  have : (0 : ℚ) ≤ periodCoeff n :=
    div_nonneg (Finset.prod_nonneg fun j _ => by positivity) (Nat.cast_nonneg _)
  exact_mod_cast this

theorem pointwise {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n => (periodCoeff n : ℝ) * t ^ (4 * n)) (1 / Real.sqrt (1 - t ^ 4)) := by
  have hs := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)
  have h4 : t ^ 4 < 1 := by
    have := ht.2
    have := ht.1
    nlinarith [pow_lt_one₀ ht.1.le ht.2 (by norm_num : (4 : ℕ) ≠ 0)]
  have hy : (t ^ 4 : ℝ) ∈ EMetric.ball (0 : ℝ) 1 := by
    change (t ^ 4 : ℝ) ∈ Metric.eball (0 : ℝ) 1
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact ENNReal.ofReal_lt_one.2 h4
  have := hs.hasSum hy
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at this
  have e1 : (fun n => (periodCoeff n : ℝ) * t ^ (4 * n)) =
      fun n : ℕ => Ring.choose ((1 / 2 : ℝ) + n - 1) n * (t ^ 4) ^ n := by
    funext n
    rw [coeff_eq, pow_mul]
  rw [e1, Real.sqrt_eq_rpow]
  exact this

theorem int_pow (n : ℕ) : ∫ t in Ioo (0 : ℝ) 1, t ^ (4 * n) = 1 / (4 * n + 1 : ℝ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  push_cast
  simp

theorem int_partial (N : ℕ) :
    ∫ t in Ioo (0 : ℝ) 1, ∑ n ∈ Finset.range N, (periodCoeff n : ℝ) * t ^ (4 * n) =
      (periodApprox N : ℝ) := by
  rw [integral_finsetSum]
  · simp only [periodApprox]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, int_pow]
    ring
  · intro n _
    exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self

theorem integrable_F : IntegrableOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Ioo (0 : ℝ) 1) := by
  have hg : IntegrableOn (fun t : ℝ => (1 - t) ^ (-(1 / 2) : ℝ)) (Ioo (0 : ℝ) 1) := by
    have h1 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 := h1.comp_sub_left 1
    simp only [sub_zero, sub_self] at h2
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h2.symm
  refine hg.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
  have h0 : 0 < 1 - t := by linarith [ht.2]
  have h4 : t ^ 4 ≤ t := by
    have := ht.1.le
    have := ht.2.le
    nlinarith [pow_le_pow_of_le_one ht.1.le ht.2.le (by norm_num : 1 ≤ 4)]
  have hs : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.2 h0
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow,
    one_div]
  exact inv_anti₀ hs (Real.sqrt_le_sqrt (by linarith))

theorem periodH2 : Tendsto (fun N => (periodApprox N : ℝ)) atTop (𝓝 halfPeriod) := by
  have h := integral_tendsto_of_tendsto_of_monotone
    (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (f := fun N t => ∑ n ∈ Finset.range N, (periodCoeff n : ℝ) * t ^ (4 * n))
    (F := fun t => 1 / Real.sqrt (1 - t ^ 4))
    (fun N => integrable_finsetSum _ fun n _ =>
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self)
    integrable_F
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
      monotone_nat_of_le_succ fun n => by
        rw [Finset.sum_range_succ]
        exact le_add_of_nonneg_right (mul_nonneg (coeff_nonneg n) (pow_nonneg ht.1.le _)))
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => (pointwise ht).tendsto_sum_nat)
  simp only [int_partial] at h
  exact h

end OMA.PC7b

theorem OMA.solution : OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  unfold OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2
  exact OMA.PC7b.periodH2
