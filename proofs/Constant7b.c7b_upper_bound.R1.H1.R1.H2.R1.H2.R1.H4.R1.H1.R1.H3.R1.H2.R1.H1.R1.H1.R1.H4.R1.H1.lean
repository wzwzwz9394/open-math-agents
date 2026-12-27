import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1

-- Step Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H1: hypothesis H1 of reduction Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1
-- Credit: @amp2600
-- H1 := Tendsto (fun N => (piApprox N : ℝ)) atTop (𝓝 Real.pi)

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  let term := fun (x : ℚ) (n : ℕ) =>
    (-1) ^ n * x ^ (2 * n + 1) / (↑(2 * n + 1) : ℚ)
  let partialSum := fun (x : ℚ) (N : ℕ) => ∑ n ∈ Finset.range N, term x n
  have castPartial (x : ℚ) (hx : ‖(x : ℝ)‖ < 1) :
      Tendsto (fun N => (partialSum x N : ℝ)) atTop (𝓝 (Real.arctan x)) := by
    simpa [partialSum, term] using (Real.hasSum_arctan hx).tendsto_sum_nat
  have h₁ := castPartial (5⁻¹) (by norm_num [Real.norm_eq_abs])
  have h₂ := castPartial (239⁻¹) (by norm_num [Real.norm_eq_abs])
  change Tendsto (fun N => ((16 * partialSum 5⁻¹ N - 4 * partialSum 239⁻¹ N : ℚ) : ℝ))
    atTop (𝓝 Real.pi)
  have hπ : 16 * Real.arctan 5⁻¹ - 4 * Real.arctan 239⁻¹ = Real.pi := by
    linarith [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]
  simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_inv, hπ] using
    (h₁.const_mul 16).sub (h₂.const_mul 4)
