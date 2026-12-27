import OMAReductions.R_Erdos685_erdos_685_parts_i_R3_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
open Filter

-- A nonempty interval between these two powers forces ε below 1/2.
private theorem exponent_bound {x y ε : ℝ} (hx : 1 ≤ x) (hlo : x ^ ε < y)
    (hhi : y ≤ x ^ (1 - ε)) : ε < 1 / 2 := by
  have h : ε < 1 - ε := lt_of_not_ge fun h =>
    (not_lt_of_ge (Real.rpow_le_rpow_of_exponent_le hx h)) (hlo.trans_le hhi)
  linarith

theorem OMA.solution : OMA.R_Erdos685_erdos_685_parts_i_R3_H2_R1_H1_R1.H2 := by
  intro ε _ hε τ hτ
  refine ⟨τ, ⟨hτ, le_rfl⟩, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn k hlo hhi
  have h := exponent_bound (by exact_mod_cast hn : (1 : ℝ) ≤ n) hlo hhi
  exact (not_lt_of_ge (by linarith : (1 : ℝ) / 2 ≤ ε) h).elim
