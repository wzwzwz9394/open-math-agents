import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! The positive-discriminant Selmer bound from the mean and curve count. -/
-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Filter
open scoped BigOperators Topology

open private positiveLocus selmerExcess from OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
open private density from OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

private noncomputable def cubicScale (n : ℕ) : ℝ := (n : ℝ) ^ (5 / 2 : ℝ)

private noncomputable def curveCount (n : ℕ) : ℝ := (positiveLocus (4 * n ^ 3)).ncard

private noncomputable def excessSum (n : ℕ) : ℝ :=
  ∑ᶠ E : positiveLocus (4 * n ^ 3), selmerExcess E.1

/-- Bhargava–Shankar, Section 4.2, for curves of positive discriminant.
The mean number of nontrivial 5-Selmer classes tends to five. -/
def H1 : Prop :=
  Tendsto (fun n => excessSum n / curveCount n) atTop (𝓝 (5 : ℝ))

/-- The unweighted count of curves of positive discriminant at cubic heights. -/
def H2 : Prop :=
  Tendsto (fun n => curveCount n / cubicScale n) atTop (𝓝 density)

private lemma zeta_pos : 0 < (riemannZeta 10).re := by
  let s : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (10 : ℕ)
  have h10 : riemannZeta (10 : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ (10 : ℕ) := by
    simpa using zeta_nat_eq_tsum_of_gt_one (k := 10) (by decide)
  have hcast : (s : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ (10 : ℕ) := by
    rw [show (s : ℂ) = ∑' n : ℕ, ((1 / (n : ℝ) ^ (10 : ℕ) : ℝ) : ℂ) from
      Complex.ofReal_tsum (fun n : ℕ => 1 / (n : ℝ) ^ (10 : ℕ))]
    congr 1
    ext n
    push_cast
    rfl
  rw [h10, ← hcast, Complex.ofReal_re]
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (10 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have h1 : (1 : ℝ) / (1 : ℕ) ^ (10 : ℕ) ≤ s :=
    hsum.le_tsum 1 (fun n _ => by positivity)
  norm_num at h1
  linarith

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hMean hCount ε hε
  change Tendsto (fun n => excessSum n / curveCount n) atTop (𝓝 (5 : ℝ)) at hMean
  change Tendsto (fun n => curveCount n / cubicScale n) atTop (𝓝 density) at hCount
  have hd : 0 < density := by
    unfold density
    exact div_pos (by positivity) zeta_pos
  have hScale (n : ℕ) (hn : 1 ≤ n) : 0 < cubicScale n := by
    unfold cubicScale
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hlim : Tendsto (fun n => excessSum n / cubicScale n) atTop (𝓝 (5 * density)) := by
    apply (hMean.mul hCount).congr'
    filter_upwards [hCount.eventually_const_lt (half_lt_self hd),
      eventually_ge_atTop (1 : ℕ)] with n hn h1
    have hc := (mul_pos (half_pos hd) (hScale n h1)).trans
      ((lt_div_iff₀ (hScale n h1)).mp hn)
    exact div_mul_div_cancel₀ hc.ne'
  have hlimit : 5 * density < (5 + ε) * density := by
    nlinarith [mul_pos hε hd]
  filter_upwards [hlim.eventually_lt_const hlimit, eventually_ge_atTop (1 : ℕ)] with n hn h1
  exact ((div_lt_iff₀ (hScale n h1)).mp hn).le

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
