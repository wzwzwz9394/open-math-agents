-- Credit: @Zihanbubu
-- Source: https://oeis.org/A078605

import OMAReductions.R_oeis_a078605_R1_H2_R1
import Mathlib
open Filter
open scoped Topology
private theorem criterion (f : ℕ → ℝ)
    (hs : Summable (fun n => f (n+2) - f n))
    (ht : Tendsto (fun n => f (n+1) - f n) atTop (𝓝 0)) :
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  let g : ℕ → ℝ := fun n => f n + f (n+1)
  have hd (n : ℕ) : dist (g n) (g n.succ) = ‖f (n+2) - f n‖ := by
    rw [Real.dist_eq, Real.norm_eq_abs, ← abs_neg]
    congr 1
    dsimp [g]
    ring
  have hc : CauchySeq g := cauchySeq_of_summable_dist (by
    simpa only [hd] using hs.norm)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L / 2, ?_⟩
  have hh := (hL.sub ht).div_const 2
  simp only [sub_zero] at hh
  apply Tendsto.congr' _ hh
  filter_upwards [] with n
  dsimp [g]
  ring

theorem OMA.solution : OMA.R_oeis_a078605_R1_H2_R1.H1 := criterion
