import OMAStatements.S_oeis_a227720
import Mathlib

open OMA.S_oeis_a227720 PowerSeries Real Int Finset
theorem k n : a (n+1) = (12*n^2+33*n+22)/4 := by
  have h : 1/(2*n+3:ℝ) < 1 := by
    field_simp
    linarith
  have ⟨h,g⟩ : 4/(12*n^2+33*n+21) < s (n+1) ∧ s (n+1) < 4/(12*n^2+33*n+20) := by
    rw [show s (n+1) = 2*(n+1)*(1/2*log ((1+1/(2*n+3))/(1-1/(2*n+3))))-(2*n+1)/(2*(n+1)) by
      rw [s]
      push_cast
      rw [show (1+1/(2*n+3:ℝ))/(1-1/(2*n+3)) = 1+1/(n+1) by
        field_simp
        ring_nf
        field_simp
        ring]
      ring]
    constructor
    grw [← sum_range_le_log_div (by positivity) h 3]
    swap
    grw [log_div_le_sum_range_add (by positivity) h 3,show 1-(1/(2*n+3:ℝ))^2 = 4*(n+1)*(n+2)/(2*n+3)^2 by
      field_simp
      ring]
    all_goals
      simp [sum_range_succ]
      rw [← sub_pos]
      field_simp
      ring_nf
      positivity
  have : 0 < s (n+1) := h.trans' (by positivity)
  rw [a,round_eq,← natCast_mul_floor_div_cancel four_ne_zero]
  congr
  simp [floor_eq_iff]
  field_simp at *
  constructor <;> linarith
theorem OMA.solution : type_of% @OMA.S_oeis_a227720.main := by
  constructor
  · rintro (_|_|_|_|_|_|_|n) h <;> grind [k]
  ext (_|_|_|_|_|_|n) <;> simp [k,pow_succ, mul_add, ← mul_assoc, coeff_X, -eq_intCast, ← map_ofNat C] <;> grind
