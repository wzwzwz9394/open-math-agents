import OMAReductions.R_oeis_a363097_R2
import Mathlib

-- Credit: @jmillertasirio
open OMA.S_oeis_a363097

set_option maxRecDepth 4000 in
private theorem lower : (List.range' 1 100).all
    (fun n => decide (5 * n < 4 * a n)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a363097_R2.H1 := by
  intro n hn hu
  have hm : n ∈ List.range' 1 100 := by rw [List.mem_range'_1]; omega
  have h : 5 * n < 4 * a n := of_decide_eq_true (List.all_eq_true.mp lower n hm)
  have hr : (5 : ℝ) * n < 4 * (a n : ℝ) := by exact_mod_cast h
  linarith
