import OMAReductions.R_mo_506313_R1

open scoped BigOperators
open OMA.S_mo_506313

private lemma two_mul_choose_two : ∀ n : ℕ, 2 * Nat.choose (n + 2) 2 = (n + 1) * (n + 2)
  | 0 => by decide
  | n + 1 => by
    have ih := two_mul_choose_two n
    have hch : Nat.choose (n + 3) 2 = Nat.choose (n + 2) 1 + Nat.choose (n + 2) 2 :=
      Nat.choose_succ_succ (n + 2) 1
    rw [Nat.choose_one_right] at hch
    linarith

theorem OMA.solution : OMA.R_mo_506313_R1.H1 := by
  refine ⟨fun t => ?_, fun n => ?_⟩
  · unfold laguerreTwo
    rw [Finset.sum_range_one]
    norm_num
  · unfold laguerreTwo
    rw [Finset.sum_eq_single 0]
    · simp only [pow_zero, Nat.zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, one_mul]
      have h2 := two_mul_choose_two n
      have h2r : (2 : ℝ) * (Nat.choose (n + 2) 2 : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
        exact_mod_cast h2
      linarith
    · intro k _ hk0
      rw [zero_pow hk0]
      ring
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) hnot
