import OMAStatements.S_oeis_a233419
import Mathlib

/-
Take h = 2 m + 1 odd with k dividing 2 h. Put c = m^3 + h (m + B + 1), so h divides 8 c + 1.
Let L be a multiple of the totient of h that is at least the bit length of c, and v = c + 2^L c:
its binary weight is twice that of c, so it is even, and v is 2 c mod h.
Then the second odious number at index 2 v + 2 is 2 (4 v + 1), and h divides 4 v + 1.
-/

open Nat OMA.S_oeis_a233419 in
theorem OMA.solution : type_of% @OMA.S_oeis_a233419.main := by
  intro k _ B
  obtain ⟨m, d⟩ : ∃ m, k ∣ 2 * (2 * m + 1) := by
    rcases k.even_or_odd' with ⟨h, rfl | rfl⟩
    exacts [⟨h / 2, 1, by omega⟩, ⟨h, 2, by omega⟩]
  set c := m ^ 3 + 2 * m * (m + B + 1) + m + B + 1
  set l := (digits 2 c).length
  have := digits_append_zeroes_append_digits (k := φ (2 * m + 1) * l - l) (n := c) one_lt_two (by omega : 0 < c)
  rw [Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ (totient_pos.2 (by omega))), pow_mul] at this
  set v := c + (2 ^ φ (2 * m + 1)) ^ l * c
  refine ⟨2 * v + 2, by omega, (by simp [secondOdious, (fun n => by simp [odious, weight, mul_add_div]; omega : ∀ n, odious (2 * n + 2) = 2 * (2 * n) + 2 + weight n % 2), show weight v = 2 * weight c by simp [weight, ← this]; ring, show weight (2 * v) = weight v by cases v <;> simp [weight]]; omega : secondOdious (2 * v + 2) = 2 * (4 * v + 1)) ▸ d.trans (mul_dvd_mul_left 2 (((((ModEq.pow_totient (by simp)).pow l).mul_right c).add_left c).mul_left 4 |>.add_right 1 |>.dvd_iff dvd_rfl |>.2 ⟨4 * m ^ 2 + 6 * m + 9 + 8 * B, by ring⟩))⟩
