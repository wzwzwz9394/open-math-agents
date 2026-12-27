import OMAStatements.S_oeis_a229088

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a229088.R1: Krizek's criterion split into its two directions

A229088: with `sigma` the divisor sum and `antisigma` the sum of the non-divisors up to `k`, the
terms are the `k` with `sigma k % k = antisigma k % k`. Jaroslav Krizek conjectures that, for
`k > 1`, these are exactly the `k` with `4 * gcd (sigma k) k = k`; Max Alekseyev notes that this is
equivalent to the absence of odd multiperfect numbers greater than 1.

* `H1` (forward): a term satisfies the gcd condition. This is the direction that uses the structure
  of multiperfect numbers.
* `H2` (backward): the gcd condition makes `k` a term.

`main` repacks the equivalence at each `k`.
-/

namespace OMA.R_oeis_a229088_R1

open OMA.S_oeis_a229088

/-- A term satisfies 4 * gcd (sigma k) k = k. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 < k → IsTerm k → 4 * Nat.gcd (ArithmeticFunction.sigma 1 k) k = k

/-- The gcd condition makes k a term. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 < k → 4 * Nat.gcd (ArithmeticFunction.sigma 1 k) k = k → IsTerm k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229088.main := by
  intro h1 h2 k hk
  exact ⟨h1 k hk, h2 k hk⟩

end OMA.R_oeis_a229088_R1
