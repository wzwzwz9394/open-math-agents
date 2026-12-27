import OMAStatements.S_oeis_a214526
import Mathlib

open OMA.S_oeis_a214526 List

theorem E r : steps (r + 1) = steps r ++ replicate (r / 2 + 1) (dir r) := by simp [steps, range_succ]

theorem A (k : ℕ) : (steps (4 * k)).length = 4 * k ^ 2 + 2 * k ∧ (steps (4 * k)).sum = k • (-1, -1) := by
  induction k
  · simp [steps]
  simp_all [mul_add, E, dir]
  grind

theorem B (r m : ℕ) (a : m ≤ (steps r).length) (b : 0 < m) : ∃ L q : ℤ, |m - (2 * q + 1) * L| ≤ L ∧ (2 * L - 1) ^ 2 ≤ m ∧ m + 1 ≤ (2 * L + 1) ^ 2 ∧ 0 < L ∧ |((steps r).take m).sum.1| + |((steps r).take m).sum.2| = L + |m - (2 * q + 1) * L| := by
  induction r with
  | zero => grind [steps]
  | succ r h =>
    by_cases g : m ≤ (steps r).length
    · simpa [E, take_append, g] using h g
    obtain ⟨s, rfl⟩ := Nat.le.dest (le_of_not_ge g)
    simp [E, take_append, take_of_length_le] at *
    obtain ⟨k, rfl | rfl | rfl | rfl⟩ : ∃ k, r = 4 * k ∨ r = 4 * k + 1 ∨ r = 4 * k + 2 ∨ r = 4 * k + 3 := ⟨r / 4, by omega⟩ <;> simp [E, A, dir] at *
    by_cases s ≤ 2 * k
    exacts [⟨k, 2 * k + 1, by grind⟩, ⟨k + 1, 2 * k, by grind⟩, ⟨k + 1, 2 * k, by grind⟩, ⟨k + 1, 2 * k + 1, by grind⟩, ⟨k + 1, 2 * k + 2, by grind⟩]

theorem OMA.solution : type_of% @OMA.S_oeis_a214526.main := by
  rintro (_ | m) h
  · grind
  have k r : r ≤ (steps r).length := by
    induction r <;> grind [E]
  obtain ⟨L, q, _, _, _, _, e⟩ := B (m + 1) m (by grind) (by omega)
  have : layer (m + 1) = L := by
    rw [layer, Int.ceil_eq_iff]
    have := Real.sqrt_nonneg (m + 1)
    have := Real.sq_sqrt (m + 1).cast_nonneg
    rify at *
    constructor <;> nlinarith
  simp [a, pos, this, e]
  rw [← Int.sub_mul_emod_self_left m _ q]
  obtain h | h : m - 2 * L * q = 2 * L ∨ m - 2 * L * q < 2 * L := by grind
  · simp [h]
    grind
  · grind [Int.emod_eq_of_lt (by grind) h]
