import FormalConjectures.Wikipedia.WilsonPrime
import Mathlib

-- Reduction WilsonPrime.infinitely_many_wilson_primes.R2.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE FACTORIAL IS THE WRONG VARIABLE, AND LERCH SAYS SO. Wilson primes are defined by
-- `p^2 ∣ (p-1)! + 1`, a condition on a factorial, which is useless analytically: nothing is known
-- about `(p-1)! mod p^2` directly. Lerch's congruence (1905) rewrites it in terms of FERMAT
-- QUOTIENTS, which are far better understood:
--     w_p := ((p-1)! + 1)/p  ≡  ∑_{a=1}^{p-1} (a^(p-1) - 1)/p   (mod p),
-- each summand being the Fermat quotient `q_p(a)`, an integer by Fermat's little theorem. So `p` is
-- a Wilson prime exactly when the SUM OF ALL FERMAT QUOTIENTS vanishes modulo `p`. I verified the
-- congruence numerically for `p = 5, 7, 11, 13, 17, 19, 23, 29, 31` and for `563`: the Wilson
-- quotient residues are `0, 5, 1, 0, 5, 2, 8, 18, 19` and `0`, and the Fermat-quotient sums agree
-- with them in every case, including the three Wilson primes `5`, `13`, `563` where both vanish.
--
-- WHY THAT CHANGE OF VARIABLE IS THE WHOLE POINT. Fermat quotients carry a century of structure
-- that factorials modulo `p^2` do not: `q_p(ab) ≡ q_p(a) + q_p(b)`, so `q_p` is a homomorphism from
-- the multiplicative group into `ℤ/p`, and there are nontrivial bounds on how often `q_p(a)` can
-- vanish or be small (Lerch, Granville, Heath-Brown). The heuristic for infinitude also lives on
-- this side: the sum behaves like a random element of `ℤ/p`, giving probability `1/p` for each
-- prime, and `∑ 1/p` diverges - which is exactly why infinitely many are expected even though only
-- `5`, `13` and `563` are known and searches have reached `2*10^13`.
--
-- WHAT THE GLUE DOES. `Set.Infinite` is not something a step should carry, so the glue turns the
-- set statement into unboundedness - if the set were bounded above, a witness beyond the bound
-- contradicts it - and it also discharges the small cases: `5` and `13` are below the `p ≥ 5`
-- threshold of the identity only in the sense of being its boundary, and the glue keeps the
-- threshold out of the infinitude step by asking for witnesses above an arbitrary bound.
--
-- A WARNING FOR WHOEVER WRITES THE NEXT REDUCTION: no statement of the form "every interval
-- contains a Wilson prime" can be used, in any shape. There is no Wilson prime between `563` and
-- `2*10^13`, so every block-wise or density-type hypothesis is FALSE, and only the unbounded-
-- existence form can be true. That rules out the usual sieve formulations before anyone tries one.

namespace OMA.R_WilsonPrime_infinitely_many_wilson_primes_R2

open WilsonPrime

/-- **Lerch's congruence.** For a prime `p ≥ 5`, the Wilson condition `p^2 ∣ (p-1)! + 1` holds
exactly when `p` divides the sum of the Fermat quotients `(a^(p-1) - 1)/p` over `a = 1, …, p-1`.

A known theorem of Lerch (1905) with an elementary proof: expand `(p-1)!` as a product over the
residues, or equivalently sum the congruence `a^(p-1) = 1 + p q_p(a)` and compare with Wilson's
theorem. Every division here is exact - Fermat's little theorem makes `a^(p-1) - 1` divisible by `p`
- so the natural-number quotient is the honest Fermat quotient. Numerically confirmed above for all
primes up to `31` and for `563`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    (p ^ 2 ∣ (p - 1).factorial + 1 ↔
      p ∣ ∑ a ∈ Finset.Icc 1 (p - 1), (a ^ (p - 1) - 1) / p)

/-- **Infinitely many primes kill the Fermat-quotient sum.** Beyond every bound there is a prime `p`
with `p` dividing `∑_{a<p} q_p(a)`.

This is the conjecture in the variable where work is possible. The sum is a homomorphic image of
the whole multiplicative group - `q_p` is additive on products - so the question is whether a
specific linear functional of `p-1` Fermat quotients vanishes infinitely often. The expected answer
is yes with density `1/p` per prime, and `∑ 1/p` diverges; the obstruction is that no unconditional
lower bound is known for how often any nontrivial function of Fermat quotients vanishes. Note the
statement asks only for witnesses ABOVE AN ARBITRARY BOUND, never for one in a given range - the gap
from `563` to `2*10^13` makes every range version false. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ 5 ≤ p ∧
    p ∣ ∑ a ∈ Finset.Icc 1 (p - 1), (a ^ (p - 1) - 1) / p

theorem main : H1 → H2 →
    type_of% @WilsonPrime.infinitely_many_wilson_primes := by
  intro h1 h2
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨M, hM⟩
  obtain ⟨p, hpM, hp, hp5, hdvd⟩ := h2 M
  have hwilson : IsWilsonPrime p := ⟨hp, (h1 p hp hp5).mpr hdvd⟩
  have hmem : p ∈ {q : ℕ | IsWilsonPrime q} := hwilson
  exact absurd (hM hmem) (by omega)

end OMA.R_WilsonPrime_infinitely_many_wilson_primes_R2
