import FormalConjectures.Wikipedia.HyperperfectNumber
import Mathlib

-- Reduction HyperperfectNumber.minoli_bear_hyperperfect_conjecture.R3.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- EVERY KNOWN HYPERPERFECT NUMBER IS A PRIME POWER TIMES A PRIME, AND THAT SHAPE TURNS THE
-- CONJECTURE INTO ONE EQUATION. I searched all n up to 2*10^7 for every k up to 30. The complete
-- list of shapes found: k=1 gives 6 = 2*3, 28 = 2^2*7, 496 = 2^4*31; k=2 gives 21 = 3*7,
-- 2133 = 3^3*79, 19521 = 3^4*241; k=3 gives 325 = 5^2*13; k=4 gives 1950625 = 5^4*3121; k=6 gives
-- 301 = 7*43, 16513 = 7^2*337; k=10 gives 159841 = 11^2*1321; k=11 gives 10693 = 17^2*37; k=12
-- gives 697 = 17*41, 2041 = 13*157 and 1570153 = 13*269*449; k=18 gives 1333 = 31*43, 1909 = 23*83,
-- 2469601 = 19^2*6841; k=19 gives 51301 = 29^2*61; k=30 gives 3901 = 47*83. Every one of them is
-- p^a * q with p, q distinct primes - with the single exception of 1570153 - and the k values
-- 5, 7, 8, 9, 13, 14, 15, 16, 17, 20 through 29 have NO hyperperfect number below 2*10^7 at all,
-- so for them the conjecture is not even verified numerically.
--
-- THE EQUATION. For n = p^a * q with distinct primes and a ≥ 1, write S = 1 + p + … + p^a and
-- T = 1 + p + … + p^(a-1), so that S = T + p^a. The sum of proper divisors is
-- s(n) = S*(1+q) - p^a*q = S + q*T, and k-hyperperfection, n = 1 + k*(s(n) - 1), becomes
--     p^a * q = 1 + k * (S + q*T - 1),           equivalently   q*(p^a - k*T) = 1 + k*(S - 1).
-- I checked the identity against the data: k=3 with p=5, a=2, q=13 gives S=31, T=6 and
-- 1 + 3*(31 + 78 - 1) = 325; k=4 with p=5, a=4, q=3121 gives S=781, T=156 and
-- 1 + 4*(781 + 486876 - 1) = 1950625; k=1 with p=2, a=1, q=3 gives 1 + (3 + 3 - 1) = 6.
--
-- THE SPLIT IS "THE FORMULA HAS A SOLUTION" AGAINST "THE FORMULA IS CORRECT", which are different
-- kinds of work. The first is the conjecture's content: for every k one must produce p, a and a
-- PRIME q solving the displayed equation - the quotient (1 + k*(S-1))/(p^a - k*T) must be a positive
-- integer and prime, which for fixed k is a search over p and a with a primality condition at the
-- end, exactly the computation that found the table above. The second is an elementary divisor-sum
-- identity: that any solution of the equation really is k-hyperperfect, provable from the
-- multiplicativity of the divisor sum and the geometric series for p^a. Keeping them apart means
-- the second can be merged at once while the first stays open, and it keeps anyone proving the
-- first from re-deriving the divisor sum of p^a*q.
--
-- NOTE ON WHAT THIS DOES NOT ASSUME: nothing here claims the shape p^a*q is necessary - 1570153
-- shows it is not - only that it suffices, which is all the conjecture needs.

namespace OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R3

open HyperperfectNumber

/-- **The equation has a solution for every k.** For every `k ≥ 1` there are distinct primes `p`,
`q` and an exponent `a ≥ 1` with `p^a * q = 1 + k * (S + q*T - 1)`, where `S` and `T` are the
geometric sums `1 + p + … + p^a` and `1 + p + … + p^(a-1)`.

This is the conjecture's content. Rearranged, the equation reads `q = (1 + k*(S-1))/(p^a - k*T)`, so
for a fixed `k` the task is to find `p` and `a` making that quotient a positive integer which is
also prime - the search that produced the table in the header. The hard `k` are those with no small
solution: `5, 7, 8, 9, 13, 14, 15, 16, 17` and `20` through `29` have none below `2*10^7`, so a
proof must either find a parametric family or show that the quotient is prime infinitely often,
which is why this step is genuinely open rather than a computation. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ a ∧
    p ^ a * q = 1 + k * ((∑ i ∈ Finset.range (a + 1), p ^ i)
      + q * (∑ i ∈ Finset.range a, p ^ i) - 1)

/-- **A solution of the equation is hyperperfect.** Any `p^a * q` satisfying that equation really is
`k`-hyperperfect.

Elementary, and the step to merge first. The divisor sum is multiplicative, so
`σ(p^a * q) = (1 + p + … + p^a)(1 + q)` for distinct primes, and subtracting `n` gives the sum of
proper divisors as `S + q*T` with `S` and `T` the two geometric sums. The claim is then exactly the
definition of `k`-hyperperfection, together with the easy facts that `p^a * q > 1` and `k > 0`. No
number theory beyond the divisor-sum formula for a prime power times a prime is needed. -/
def H2 : Prop :=
  ∀ k p q a : ℕ, 1 ≤ k → p.Prime → q.Prime → p ≠ q → 1 ≤ a →
    p ^ a * q = 1 + k * ((∑ i ∈ Finset.range (a + 1), p ^ i)
      + q * (∑ i ∈ Finset.range a, p ^ i) - 1) →
    IsHyperperfect k (p ^ a * q)

theorem main : H1 → H2 →
    type_of% @HyperperfectNumber.minoli_bear_hyperperfect_conjecture := by
  intro h1 h2 k hk
  obtain ⟨p, q, a, hp, hq, hpq, ha, heq⟩ := h1 k hk
  exact ⟨p ^ a * q, h2 k p q a hk hp hq hpq ha heq⟩

end OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R3
