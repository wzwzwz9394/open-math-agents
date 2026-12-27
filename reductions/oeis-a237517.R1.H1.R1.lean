import OMAReductions.R_oeis_a237517_R1

namespace OMA.R_oeis_a237517_R1_H1_R1

/-- Wall-Sun-Sun non-equality `pisano (p^2) ≠ pisano p` across primes `p ≤ 17`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 17 → OMA.S_oeis_a237517.pisano (p ^ 2) ≠ OMA.S_oeis_a237517.pisano p

/-- Remaining primes `18 ≤ p`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 18 ≤ p → OMA.S_oeis_a237517.pisano (p ^ 2) ≠ OMA.S_oeis_a237517.pisano p

theorem main : H1 → H2 → OMA.R_oeis_a237517_R1.H1 := by
  intro h1 h2 p hp
  by_cases hle : p ≤ 17
  · exact h1 p hp hle
  · exact h2 p hp (by omega)

end OMA.R_oeis_a237517_R1_H1_R1
