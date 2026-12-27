-- Credit: @jmillertasirio
-- Credit: @Eloitor (parent reduction)
-- Source: https://www.erdosproblems.com/685
import OMAReductions.R_Erdos685_erdos_685_parts_i_R3_H2_R1_H2_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos685_erdos_685_parts_i_R3_H2_R1_H2_R1.H2 := by
  intro ε _ hε τ _
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn k hk hk4
  have h : (n : ℝ) ≤ (n : ℝ) ^ ε := by
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := by simp
      _ ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hε.le
  have hnk : n < k := by exact_mod_cast (lt_of_le_of_lt h hk)
  have hk' : k ≤ k ^ 4 := Nat.le_self_pow (by decide) k
  omega
