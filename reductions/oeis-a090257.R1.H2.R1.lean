import OMAReductions.R_oeis_a090257_R1

namespace OMA.R_oeis_a090257_R1_H2_R1

open OMA.S_oeis_a090257

/-- Evaluates the exact greedy square states `s 1 = (11, 1)` and `s 2 = (1181, 81)` and certifies prime-producing squares for `1 ≤ n ≤ 2` (`81` and `729`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 2 →
    ∃ m : ℕ, 0 < m ∧ IsSquare m ∧
      ((s n).1 * 10 ^ (Nat.digits 10 m).length + m).Prime

/-- Remaining open tail `2 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ m : ℕ, 0 < m ∧ IsSquare m ∧
      ((s n).1 * 10 ^ (Nat.digits 10 m).length + m).Prime

theorem main : H1 → H2 → OMA.R_oeis_a090257_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 2
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a090257_R1_H2_R1
