-- Credit: @Eloitor (parent reduction)
-- Source: https://www.erdosproblems.com/685
import OMAReductions.R_Erdos685_erdos_685_parts_i_R3_H1_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos685_erdos_685_parts_i_R3_H1_R1.H2 := by
  intro ε _ hε δ _
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn k hk hk'
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  have : (k : ℝ) < (k : ℝ) := lt_of_le_of_lt (hk'.trans h1) hk
  exact (lt_irrefl _ this).elim
