import OMAReductions.R_oeis_a087596_R1_H2_R1
import Mathlib

private lemma digits10_length_of_bounds :
    ∀ m p : ℕ, 10 ^ m ≤ p → p < 10 ^ (m + 1) → (Nat.digits 10 p).length = m + 1
  | 0, p, hlo, hhi => by
      have hp0 : p ≠ 0 := by simp at hlo; omega
      have hdiv : p / 10 = 0 := Nat.div_eq_of_lt (by simpa using hhi)
      rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hp0), hdiv]
      simp
  | m + 1, p, hlo, hhi => by
      have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hlo
      have hdiv_lo : 10 ^ m ≤ p / 10 := by
        rw [Nat.le_div_iff_mul_le (by decide : 0 < 10)]
        simpa [pow_succ] using hlo
      have hdiv_hi : p / 10 < 10 ^ (m + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
        simpa [pow_succ] using hhi
      rw [Nat.digits_def' (by decide : 1 < 10) hp_pos]
      simp [digits10_length_of_bounds m (p / 10) hdiv_lo hdiv_hi]

theorem OMA.solution : OMA.R_oeis_a087596_R1_H2_R1.H1 := by
  intro n p hn hlo hhi
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using digits10_length_of_bounds m p (by simpa using hlo) hhi
