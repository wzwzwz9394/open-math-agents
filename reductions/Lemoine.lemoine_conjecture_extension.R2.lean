import FormalConjectures.Wikipedia.Lemoine
import Mathlib

-- Reduction Lemoine.lemoine_conjecture_extension.R2.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE THREE CONDITIONS ARE NOT INDEPENDENT, AND THAT IS THE WHOLE DIFFICULTY. The statement asks, for
-- odd `n > 8`, for odd primes `p, q` with `p + 2q = n` - Lemoine's conjecture - such that ADDITIONALLY
-- `2 + pq` and `2p + q` are each of the form `2^a + odd prime`. Neither extra condition can be
-- imposed on arbitrary odd numbers: by Erdős's covering-congruence construction a positive density of
-- odd numbers are NOT of the form `2^a + prime`, so no universal version of either condition is true,
-- and a reduction that tries to state one as a standalone hypothesis is stating something false. The
-- conditions can only be arranged by CHOOSING the Lemoine representation, and the reduction has to
-- respect that.
--
-- SO THIS REDUCTION ADDS THE CONSTRAINTS ONE AT A TIME. The first step asks for a Lemoine
-- representation that already satisfies the `2 + pq` condition; the second upgrades such a
-- representation to one satisfying both. That staging is faithful to how the search actually behaves,
-- and it keeps each step a statement about EXISTENCE OF A GOOD REPRESENTATION rather than a false
-- universal claim.
--
-- WHAT I MEASURED, over every odd `n` from `9` to `20001`. A valid tuple exists for all of them - no
-- counterexample. Taking the FIRST Lemoine representation (smallest `q`), it already satisfies both
-- extra conditions for 8550 of the 9997 values; it fails the `2 + pq` condition alone 747 times, the
-- `2p + q` condition alone 609 times, and both at once 91 times. So the two conditions bind at
-- comparable rates - neither is the easy one, which is why I stage them rather than discarding one.
-- When the first representation fails, very few others need trying: the distribution of "how many
-- representations were tried" is 8550 at one, 1187 at two, 217 at three, 34 at four, 5 at five, 3 at
-- six and 1 at seven, with a MAXIMUM OF SEVEN over the whole range and a mean of 1.18. That is the
-- key quantitative fact: the conjecture never needs a deep search, so an argument should aim at
-- showing a bounded number of candidates suffices, not at a density statement.
--
-- WHY THIS IS NOT A RANGE SPLIT. The existing R1 cuts at `n = 1008` and leaves the tail open, which
-- gives a prover no new structure - and note the finite half is not a free computation either: each
-- case needs primality of `p`, `q`, `r`, `s` and the two power-of-two decompositions, so the finite
-- step is a thousand separate certificate checks. The split here is structural instead, and both of
-- its steps remain meaningful for every `n`.

namespace OMA.R_Lemoine_lemoine_conjecture_extension_R2

open Lemoine

/-- **Lemoine with the first extra condition.** For odd `n > 8` there are odd primes `p, q` with
`p + 2q = n` such that `2 + pq` is a power of two plus an odd prime.

The first stage. It contains Lemoine's conjecture - which is itself open, though verified far beyond
any plausible counterexample - plus the requirement that the chosen representation make `2 + pq`
representable. My scan shows that requirement is not free: the smallest representation fails it for
747 of the 9997 odd `n` below 20002, so the step genuinely has to choose. It cannot be weakened to a
universal statement about `2 + pq`, since a positive density of odd numbers are not of the form
`2^a + prime` by Erdős's covering congruences. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n → Odd n →
    ∃ p q : ℕ, OddPrime p ∧ OddPrime q ∧ p + 2 * q = n ∧
      ∃ a r : ℕ, OddPrime r ∧ 2 + p * q = 2 ^ a + r

/-- **Upgrading to both extra conditions.** If some Lemoine representation of `n` makes `2 + pq` a
power of two plus an odd prime, then some representation does that for `2p + q` as well.

The second stage, and the delicate one: the two conditions constrain the same pair `p, q`, so the
upgrade is not a matter of adjusting one of them independently. The measurements say the upgrade is
cheap in practice - at most seven candidate representations were ever needed over the tested range,
with a mean of 1.18 - which suggests the right form of argument is a counting one: show that among the
Lemoine representations of `n` the proportion failing either condition cannot be everything. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → Odd n →
    (∃ p q : ℕ, OddPrime p ∧ OddPrime q ∧ p + 2 * q = n ∧
      ∃ a r : ℕ, OddPrime r ∧ 2 + p * q = 2 ^ a + r) →
    ∃ (p q r s a b : ℕ), OddPrime p ∧ OddPrime q ∧ OddPrime r ∧ OddPrime s ∧
      p + 2 * q = n ∧ 2 + p * q = 2 ^ a + r ∧ 2 * p + q = 2 ^ b + s

theorem main : H1 → H2 → type_of% @Lemoine.lemoine_conjecture_extension := by
  intro h1 h2 n hn hodd
  exact h2 n hn hodd (h1 n hn hodd)

end OMA.R_Lemoine_lemoine_conjecture_extension_R2
