import OMAStatements.S_oeis_a226014
import Mathlib

-- Reduction oeis-a226014.R1: a two-branch primality criterion in base 10.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHAT THE CRITERION SAYS. For odd n > 1 whose base-10 order divides n - 1 - that is, for base-10
-- Fermat pseudoprimes and primes alike - the conjecture asserts primality as soon as ONE of two
-- unrelated extra conditions holds: either n - 1 is the cycle length of the odd-part map
-- t ↦ oddpart(t + n) at 1, times a positive power of two, or n + 1 is itself a power of two. These
-- are different conditions about different objects, so they are split here, one per step.
--
-- THE GLUE ALSO RESTATES THE HYPOTHESIS USABLY. The problem writes the Fermat condition as
-- `orderOf (10 : ZMod n) ∣ n - 1`. Through `orderOf_dvd_iff_pow_eq_one` that is exactly
-- `(10 : ZMod n) ^ (n - 1) = 1`, the pseudoprime form, and the steps below are stated that way:
-- a prover then never has to compute or bound a multiplicative order, only to use a congruence.
-- This matters more than it looks, because in `ZMod n` the order of a NON-unit is zero and `0 ∣ m`
-- forces `m = 0`, so the original form silently also encodes that `gcd(n, 10) = 1`; the power form
-- keeps that information in a usable shape.
--
-- WHY THE SECOND BRANCH IS THE SHARP ONE. If `n + 1 = 2 ^ x` then `n` is a Mersenne number
-- `2 ^ x - 1`, and composite Mersenne numbers are plentiful - 2047 = 23 · 89 is the first with odd
-- exponent. So H1 is the assertion that no composite Mersenne number is a base-10 Fermat
-- pseudoprime, which is a concrete statement about a thin family rather than a statement about all
-- integers, and is the branch where a counterexample, if one exists, would be found. H2 is the
-- branch carrying the iterated odd-part map, whose cycle length at 1 is tied to the order of 2
-- modulo n: writing s = oddpart(t + n) gives 2^v · s ≡ t (mod n), so one circuit of the cycle
-- multiplies by 2 to the total valuation, and the cycle closes exactly when that total reaches the
-- order of 2 modulo n. The condition in H2 therefore ties the base-2 and base-10 orders together,
-- which is where its strength comes from.

namespace OMA.R_oeis_a226014_R1

/-- **The Mersenne branch.** No composite `n` with `n + 1` a power of two is a base-10 Fermat
pseudoprime.

Here `n = 2 ^ x - 1`, so the claim is about Mersenne numbers only. Composite ones are common, the
first with odd exponent being `2047 = 23 · 89`, so this is a genuine assertion and not a vacuous
one: it says that for every composite Mersenne number `n`, `10 ^ (n - 1) ≢ 1 (mod n)`. Note that
`ord_n(2) = x` for such `n`, so the base-2 side is completely explicit and the content is entirely
about how the base-10 order interacts with the factorisation of `2 ^ x - 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → (10 : ZMod n) ^ (n - 1) = 1 →
    (∃ x : ℕ, 0 < x ∧ n + 1 = 2 ^ x) → n.Prime

/-- **The cycle-length branch.** If `n - 1` is the cycle length of the odd-part map at `1` times a
positive power of two, and `n` is a base-10 Fermat pseudoprime, then `n` is prime.

The map `t ↦ (t + n) / 2 ^ v₂(t + n)` sends odd residues to odd residues and, since `t < n` gives
`oddpart(t + n) < n`, its orbit of `1` is a finite cycle; the `sInf` in the statement is that
cycle's length. Writing `s` for the image of `t` we have `2 ^ v · s ≡ t (mod n)`, so traversing the
cycle multiplies by `2` raised to the sum of the valuations, and the cycle closes precisely when
that sum reaches `ord_n(2)`. The hypothesis thus says `n - 1` is a power-of-two multiple of the
number of steps in that circuit, linking the base-2 and base-10 structure of `n`; proving it forces
primality is the open content of this branch. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → (10 : ZMod n) ^ (n - 1) = 1 →
    (∃ x : ℕ, 0 < x ∧
      n - 1 = sInf {k : ℕ | 0 < k ∧
        (fun t : ℕ => (t + n) / 2 ^ (t + n).factorization 2)^[k] 1 = 1} * 2 ^ x) →
    n.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a226014.main := by
  intro h1 h2 n hn hodd hord hcond
  rw [orderOf_dvd_iff_pow_eq_one] at hord
  rcases hcond with hA | hB
  · exact h2 n hn hodd hord hA
  · exact h1 n hn hodd hord hB

end OMA.R_oeis_a226014_R1
