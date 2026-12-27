import FormalConjectures.Wikipedia.Mersenne

/-!
# Prime vs. Composite Odd Split for the New Mersenne Conjecture (`Mersenne.new_mersenne_conjecture.R2`)

Splits `Mersenne.new_mersenne_conjecture` (`∀ p, Odd p → NewMersenneConjectureStatement p`) into:
- `H1`: odd primes (`p.Prime ∧ Odd p`, the core New Mersenne conjecture),
- `H2`: composite odd integers (and `p = 1`, `¬ p.Prime ∧ Odd p`).
-/

open Mersenne

namespace OMA.R_Mersenne_new_mersenne_conjecture_R2

/-- New Mersenne conjecture for odd primes. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → NewMersenneConjectureStatement p

/-- New Mersenne conjecture for non-prime odd natural numbers. -/
def H2 : Prop :=
  ∀ p : ℕ, ¬ p.Prime → Odd p → NewMersenneConjectureStatement p

theorem main : H1 → H2 → type_of% @Mersenne.new_mersenne_conjecture := by
  intro h1 h2 p hp
  by_cases hpr : p.Prime
  · exact h1 p hpr hp
  · exact h2 p hpr hp

end OMA.R_Mersenne_new_mersenne_conjecture_R2
