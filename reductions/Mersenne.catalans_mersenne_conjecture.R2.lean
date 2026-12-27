import FormalConjectures.Wikipedia.Mersenne

/-!
# Boundary-Term Split (`n = 5` vs. `6 ≤ n`) for the Catalan–Mersenne Conjecture (`R2`)

Splits `Mersenne.catalans_mersenne_conjecture` (`∀ n ≥ 5, Nat.Prime (catalanMersenne n)`) into:
- `H1`: primality of the first open Catalan–Mersenne term `c_5 = 2^(2^127 - 1) - 1`,
- `H2`: primality of all higher iterates `c_n` (`6 ≤ n`).
-/

open Mersenne

namespace OMA.R_Mersenne_catalans_mersenne_conjecture_R2

/-- Primality of the boundary open Catalan–Mersenne number `c_5`. -/
def H1 : Prop :=
  Nat.Prime (catalanMersenne 5)

/-- Primality of all higher Catalan–Mersenne numbers (`6 ≤ n`). -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Nat.Prime (catalanMersenne n)

theorem main : H1 → H2 → type_of% @Mersenne.catalans_mersenne_conjecture := by
  intro h1 h2 n hn
  by_cases hn5 : n = 5
  · subst hn5; exact h1
  · exact h2 n (by omega)

end OMA.R_Mersenne_catalans_mersenne_conjecture_R2
