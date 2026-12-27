import OMAReductions.R_oeis_a287877_R1
import Mathlib

-- Credit: @manolosake

open OMA.S_oeis_a287877

set_option maxRecDepth 20000 in
private theorem small_run : ∀ n : ℕ, n < 100 → (f^[9]) n ≤ 9 := by
  have hc : (List.range 100).all (fun n => decide ((f^[9]) n ≤ 9)) = true := by
    decide +kernel
  intro n hn
  have h := List.all_eq_true.mp hc n (List.mem_range.mpr hn)
  exact of_decide_eq_true h

theorem OMA.solution : OMA.R_oeis_a287877_R1.H1 := by
  intro n hn
  exact ⟨8, small_run n hn⟩
