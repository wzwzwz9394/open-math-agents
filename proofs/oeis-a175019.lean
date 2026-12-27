import OMAStatements.S_oeis_a175019
import Mathlib

open OMA.S_oeis_a175019 Finset

-- Every x is n² + 2s with s ≤ 2n + 1, and then `half x` is n + 1 (s odd), n (s = 2n) or n - 1 (other even s):
-- one strong induction on the recurrence. So `positions n` is three explicit progressions of step 4.
theorem P (x : ℕ) : ∀ n s, s < 2 * n + 2 → x = n * n + 2 * s → half x = if s % 2 = 1 then n + 1 else if s = 2 * n then n else n - 1 := by
  induction x using Nat.strong_induction_on with | _ x i
  obtain _ | _ | y := x
  iterate 2 rintro (_ | n) s h e <;> grind [half]
  have j := i (y + 2 - (2 * half y + 1)) (by omega)
  replace i := i y (by omega)
  rw [half]
  rintro (_ | n) s h e
  · cases y <;> grind [half]
  have := (⟨i (n - 1) (2 * n - 1), i (n + 1) (s - 1), j n s, j n (s - 2), j (n + 2) 0⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  cases n <;> simp only [mul_add, add_mul] at * <;> grind (splits := 25)

theorem OMA.solution : type_of% @OMA.S_oeis_a175019.main := by
  have C x : ∃ n, ∃ s < 2 * n + 2, x = n * n + 2 * s := by
    induction x using Nat.twoStepInduction with
    | zero => use 0; simp
    | one => use 1; simp
    | more x i =>
      obtain ⟨n, s, h, i⟩ := i
      by_cases s = 2 * n + 1
      · exact ⟨n + 2, 0, by grind⟩
      · exact ⟨n, s + 1, by grind⟩
  have s n : positions n = (range (2 * n + 2)).image fun t => if t < n then n * n + 3 + 4 * t - 2 * n else if t = n then n * n + 4 * n else n * n + 4 * t - 2 * n - 3 := by
    ext i
    simp [positions, a]
    constructor
    · rintro rfl
      obtain ⟨n, s, h, e⟩ := C i
      have := P i n s h e
      split_ifs at this <;> rw [this]
      exacts [⟨s / 2, by grind⟩, ⟨n, by grind⟩, ⟨n + s / 2, by cases n <;> grind⟩]
    · rintro ⟨t, h, e⟩
      have := P i n (2 * n)
      have := P i (n - 1) (2 * t + 1)
      have := P i (n + 1) (2 * (t - n - 1))
      cases n <;> grind
  simp only [s, IsGreatest, IsLeast]
  refine ⟨by simp, fun n => ?_, fun n => ?_, ?_⟩
  · rw [Set.encard_coe_eq_coe_finsetCard, card_image_of_injOn, card_range]
    intro x _ y _ _
    grind [two_mul_le_add_sq n 1]
  · simp [mem_upperBounds]
    exact ⟨⟨2 * n + 1, by grind⟩, by grind⟩
  rintro (_ | n) h
  · simp at h
  simp [mem_lowerBounds]
  exact ⟨⟨0, by grind⟩, by grind⟩
