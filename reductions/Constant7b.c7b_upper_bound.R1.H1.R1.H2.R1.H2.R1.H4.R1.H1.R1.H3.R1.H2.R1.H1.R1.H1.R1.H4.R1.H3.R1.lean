import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The parity hits on the rational partial sums follow from strict parity hits on the real
-- limits pi and omega: the series converge (Machin series, binomial series of the lemniscate
-- integral), so a strict real inequality holds for all late partial sums.
-- The three hypotheses are the three parity classes of the real hits.

open MeasureTheory Filter
open scoped Topology

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1

private noncomputable def halfPeriod : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)

private def atanTerm (x : ℚ) (n : ℕ) : ℚ :=
  (-1) ^ n * x ^ (2 * n + 1) / (↑(2 * n + 1) : ℚ)

private def piApprox (N : ℕ) : ℚ :=
  16 * (∑ n ∈ Finset.range N, atanTerm 5⁻¹ n) -
    4 * (∑ n ∈ Finset.range N, atanTerm 239⁻¹ n)

private theorem piApprox_tendsto :
    Tendsto (fun N => (piApprox N : ℝ)) atTop (𝓝 Real.pi) := by
  have hl := (Real.hasSum_arctan (x := (5 : ℝ)⁻¹) (by norm_num [Real.norm_eq_abs])).tendsto_sum_nat
  have hr := (Real.hasSum_arctan (x := (239 : ℝ)⁻¹) (by norm_num [Real.norm_eq_abs])).tendsto_sum_nat
  have h := ((tendsto_const_nhds (x := (16 : ℝ))).mul hl).sub
    ((tendsto_const_nhds (x := (4 : ℝ))).mul hr)
  have hf : 16 * Real.arctan (5 : ℝ)⁻¹ - 4 * Real.arctan (239 : ℝ)⁻¹ = Real.pi := by
    linarith [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]
  rw [← hf]
  simpa [piApprox, atanTerm] using h

private def periodCoeff (n : ℕ) : ℚ :=
  (∏ j ∈ Finset.range n, ((1 / 2 : ℚ) + (j : ℚ))) / (n.factorial : ℚ)

private def periodApprox (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.range N, periodCoeff n / (↑(4 * n + 1) : ℚ)

private lemma integrableOn_rpow_one_sub {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ => (1 - t) ^ p) (Set.Ioo (0 : ℝ) 1) volume := by
  have hint : IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hint' : IntervalIntegrable (fun t : ℝ => (1 - t) ^ p) volume 0 1 := by
    simpa [sub_zero, sub_self] using (hint.comp_sub_left 1).symm
  have hIoc : IntegrableOn (fun t : ℝ => (1 - t) ^ p) (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint'
  exact hIoc.mono_set Set.Ioo_subset_Ioc_self

private theorem coeff_cast (n : ℕ) :
    (periodCoeff n : ℝ) = Ring.multichoose (1 / 2 : ℝ) n := by
  have hp (n : ℕ) : (ascPochhammer ℕ n).smeval (1 / 2 : ℝ) =
      ∏ j ∈ Finset.range n, ((1 / 2 : ℝ) + (j : ℝ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add, ih,
          Finset.prod_range_succ]
        simp only [Polynomial.smeval_X, Polynomial.smeval_natCast, pow_zero, pow_one, nsmul_eq_mul, mul_one]
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) n
  rw [nsmul_eq_mul, hp] at h
  push_cast [periodCoeff]
  apply (div_eq_iff (by positivity)).mpr
  simpa only [mul_comm] using h.symm

private theorem coeff_nonneg (n : ℕ) : 0 ≤ (periodCoeff n : ℝ) := by
  push_cast [periodCoeff]
  exact div_nonneg (Finset.prod_nonneg fun j _ => by positivity) (by positivity)

private theorem pointwise_series (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ => (periodCoeff n : ℝ) * t ^ (4 * n))
      (1 / Real.sqrt (1 - t ^ 4)) := by
  have ht4 : t ^ 4 < 1 := by
    simpa using pow_lt_pow_left₀ ht.2 ht.1.le (by decide : 4 ≠ 0)
  have hball : t ^ 4 ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, Real.enorm_eq_ofReal_abs,
      abs_of_nonneg (pow_nonneg ht.1.le 4), ENNReal.ofReal_lt_one]
    exact ht4
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum_sub hball
  simpa only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    ← Ring.multichoose_eq, ← coeff_cast, ← pow_mul, Real.sqrt_eq_rpow] using h

private theorem periodApprox_tendsto :
    Tendsto (fun N => (periodApprox N : ℝ)) atTop (𝓝 halfPeriod) := by
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let f (n : ℕ) (t : ℝ) := (periodCoeff n : ℝ) * t ^ (4 * n)
  let F (N : ℕ) (t : ℝ) := ∑ n ∈ Finset.range N, f n t
  have hF_cont (N) : Continuous (F N) := by
    unfold F
    exact continuous_finsetSum _ fun n _ => by dsimp [f]; fun_prop
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun N => F N t) atTop
      (𝓝 (1 / Real.sqrt (1 - t ^ 4))) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo] with t ht
    exact (pointwise_series t ht).tendsto_sum_nat
  have hbound : ∀ N, ∀ᵐ t ∂μ, ‖F N t‖ ≤ (1 - t) ^ (-(1 : ℝ) / 2) := by
    intro N
    filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo] with t ht
    have hterm (n : ℕ) : 0 ≤ f n t :=
      mul_nonneg (coeff_nonneg n) (pow_nonneg ht.1.le _)
    have hN : 0 ≤ F N t := Finset.sum_nonneg fun n _ => hterm n
    rw [Real.norm_eq_abs, abs_of_nonneg hN]
    have hs := pointwise_series t ht
    have hsum : F N t ≤ 1 / Real.sqrt (1 - t ^ 4) := by
      rw [← hs.tsum_eq]
      exact hs.summable.sum_le_tsum _ (fun n _ => hterm n)
    refine hsum.trans ?_
    have ht4 : t ^ 4 ≤ t := by
      conv_rhs => rw [← pow_one t]
      exact pow_le_pow_of_le_one ht.1.le ht.2.le (by decide : 1 ≤ 4)
    have hp : 0 < 1 - t := sub_pos.mpr ht.2
    have hv := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp)
      (Real.sqrt_le_sqrt (sub_le_sub_left ht4 1))
    calc
      _ ≤ 1 / Real.sqrt (1 - t) := hv
      _ = (1 - t) ^ (-(1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hp.le, neg_div]
  have hdom := tendsto_integral_filter_of_dominated_convergence (F := F)
    (fun t => (1 - t) ^ (-(1 : ℝ) / 2))
    (Eventually.of_forall fun N => (hF_cont N).aestronglyMeasurable)
    (Eventually.of_forall hbound) (integrableOn_rpow_one_sub (by norm_num)) hlim
  have hIntegral (N : ℕ) : ∫ t, F N t ∂μ = (periodApprox N : ℝ) := by
    have hInt (n : ℕ) :
        Integrable (fun t : ℝ => f n t) μ := by
      have hcont : Continuous (fun t : ℝ => f n t) := by dsimp [f]; fun_prop
      exact (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    rw [show F N = fun t => ∑ n ∈ Finset.range N, f n t by rfl,
      integral_finsetSum _ (fun n _ => hInt n)]
    push_cast [periodApprox]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (∫ t in Set.Ioo (0 : ℝ) 1, (periodCoeff n : ℝ) * t ^ (4 * n)) =
      (periodCoeff n : ℝ) / (4 * (n : ℝ) + 1)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv]
  simp_rw [hIntegral] at hdom
  exact hdom

/-- Strict real parity hit of height `B` in parity class `(u, v)`. -/
private def realHit (B : ℕ) (u v : ℤ) : Prop :=
  ∃ q p r : ℤ, 0 < q ∧ q ≤ (2 * (B : ℤ)) ^ (8 * 10 ^ 9 : ℕ) ∧
    q % 2 = 1 ∧ p % 2 = u ∧ r % 2 = v ∧
    |(q : ℝ) * Real.pi - (p : ℝ)| < 1 / (4 * (B : ℝ)) ∧
    |(q : ℝ) * halfPeriod - (r : ℝ)| < 1 / (4 * (B : ℝ))

private def rationalHit (B : ℕ) (pParity rParity : ℤ) : Prop :=
  ∃ q p r : ℤ, 0 < q ∧ q ≤ (2 * (B : ℤ)) ^ (8 * 10 ^ 9 : ℕ) ∧
    q % 2 = 1 ∧ p % 2 = pParity ∧ r % 2 = rParity ∧
    ∀ᶠ n : ℕ in atTop,
      |(q : ℚ) * piApprox n - (p : ℚ)| ≤ 1 / (4 * (B : ℚ)) ∧
      |(q : ℚ) * periodApprox n - (r : ℚ)| ≤ 1 / (4 * (B : ℚ))

private theorem late_le {s : ℕ → ℚ} {x : ℝ} (hs : Tendsto (fun N => (s N : ℝ)) atTop (𝓝 x))
    (q p : ℤ) (B : ℕ) (h : |(q : ℝ) * x - (p : ℝ)| < 1 / (4 * (B : ℝ))) :
    ∀ᶠ n : ℕ in atTop, |(q : ℚ) * s n - (p : ℚ)| ≤ 1 / (4 * (B : ℚ)) := by
  have ht : Tendsto (fun n => |(q : ℝ) * (s n : ℝ) - (p : ℝ)|) atTop
      (𝓝 |(q : ℝ) * x - (p : ℝ)|) :=
    ((tendsto_const_nhds.mul hs).sub tendsto_const_nhds).abs
  filter_upwards [ht.eventually (gt_mem_nhds h)] with n hn
  have key : (((|(q : ℚ) * s n - (p : ℚ)|) : ℚ) : ℝ) < (((1 / (4 * (B : ℚ))) : ℚ) : ℝ) := by
    push_cast
    exact hn
  exact (Rat.cast_lt.mp key).le

private theorem toRational (B : ℕ) (u v : ℤ) (h : realHit B u v) : rationalHit B u v := by
  obtain ⟨q, p, r, hq, hQ, hqm, hpm, hrm, hp, hr⟩ := h
  refine ⟨q, p, r, hq, hQ, hqm, hpm, hrm, ?_⟩
  filter_upwards [late_le piApprox_tendsto q p B hp, late_le periodApprox_tendsto q r B hr]
    with n h1 h2
  exact ⟨h1, h2⟩

-- Odd q, odd p, even r.
def H1 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∀ B : ℕ, 0 < B → ∃ q p r : ℤ, 0 < q ∧ q ≤ (2 * (B : ℤ)) ^ (8 * 10 ^ 9 : ℕ) ∧
    q % 2 = 1 ∧ p % 2 = 1 ∧ r % 2 = 0 ∧
    |(q : ℝ) * Real.pi - (p : ℝ)| < 1 / (4 * (B : ℝ)) ∧
    |(q : ℝ) * ω - (r : ℝ)| < 1 / (4 * (B : ℝ))

-- Odd q, even p, odd r.
def H2 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∀ B : ℕ, 0 < B → ∃ q p r : ℤ, 0 < q ∧ q ≤ (2 * (B : ℤ)) ^ (8 * 10 ^ 9 : ℕ) ∧
    q % 2 = 1 ∧ p % 2 = 0 ∧ r % 2 = 1 ∧
    |(q : ℝ) * Real.pi - (p : ℝ)| < 1 / (4 * (B : ℝ)) ∧
    |(q : ℝ) * ω - (r : ℝ)| < 1 / (4 * (B : ℝ))

-- Odd q, odd p, odd r.
def H3 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  ∀ B : ℕ, 0 < B → ∃ q p r : ℤ, 0 < q ∧ q ≤ (2 * (B : ℤ)) ^ (8 * 10 ^ 9 : ℕ) ∧
    q % 2 = 1 ∧ p % 2 = 1 ∧ r % 2 = 1 ∧
    |(q : ℝ) * Real.pi - (p : ℝ)| < 1 / (4 * (B : ℝ)) ∧
    |(q : ℝ) * ω - (r : ℝ)| < 1 / (4 * (B : ℝ))

theorem main : H1 → H2 → H3 → OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3 B hB
  exact ⟨toRational B 1 0 (h1 B hB), toRational B 0 1 (h2 B hB), toRational B 1 1 (h3 B hB)⟩

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
