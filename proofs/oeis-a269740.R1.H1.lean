import OMAReductions.R_oeis_a269740_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6
-- Step oeis-a269740.R1.H1. Credit: OEIS A269740 and its authors.

open OMA.S_oeis_a269740

theorem OMA.solution : OMA.R_oeis_a269740_R1.H1 := by
  intro d hd
  let a := Nat.ofDigits 10 (List.replicate d 1)
  have ha : digitSum a = d := by
    have hl : List.replicate d 1 ∈
        {L : List ℕ | L.length = d ∧ ∀ x ∈ L, x < 10} := by simp
    simpa [digitSum, a] using
      (Nat.sum_digits_ofDigits_eq_sum (by decide : 1 < 10) hl)
  have hapos : 0 < a := by
    by_contra hn
    have : a = 0 := by omega
    simp [this, digitSum] at ha
    omega
  apply Set.infinite_of_forall_exists_gt
  intro n
  refine ⟨10 ^ (n + 1) * a, ⟨by positivity, ?_⟩, ?_⟩
  · unfold digitSum
    rw [Nat.digits_base_pow_mul (by decide : 1 < 10) hapos]
    simpa [digitSum] using ha
  · have hn : n + 1 < 10 ^ (n + 1) := Nat.lt_pow_self (by decide)
    have hp : 10 ^ (n + 1) ≤ 10 ^ (n + 1) * a := Nat.le_mul_of_pos_right _ hapos
    omega

