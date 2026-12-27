import OMAReductions.R_oeis_a256438_R1

namespace OMA.R_oeis_a256438_R1_H1_R1

open ArithmeticFunction

/-- Initial odd squares `n ≤ 100` (`n ∈ {1, 9, 25, 49, 81}`), where `σ(σ(n)) ≠ 2n`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 100 → Odd n → IsSquare n → sigma 1 (sigma 1 n) ≠ 2 * n

/-- Remaining odd squares `100 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → Odd n → IsSquare n → sigma 1 (sigma 1 n) ≠ 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a256438_R1.H1 := by
  intro h1 h2 n hodd hsq
  by_cases hle : n ≤ 100
  · exact h1 n hle hodd hsq
  · exact h2 n (by omega) hodd hsq

end OMA.R_oeis_a256438_R1_H1_R1
