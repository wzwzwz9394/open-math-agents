import OMAStatements.S_oeis_a089574
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_oeis_a089574.main := by
  intro m
  have h : OMA.S_oeis_a089574.P (m + 1) = OMA.S_oeis_a089574.P m +
      (5 + 27 * m.choose 1 + 54 * m.choose 2 + 51 * m.choose 3 + 23 * m.choose 4 + 4 * m.choose 5) := by
    simp only [OMA.S_oeis_a089574.P, Nat.choose_succ_succ', Nat.choose_zero_right]
    ring
  rw [h, Nat.add_sub_cancel_left]
  simp [OMA.S_oeis_a089574.a]
