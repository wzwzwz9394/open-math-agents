import OMAStatements.S_oeis_a230243
import Mathlib

-- Reduction oeis-a230243.R2 of Sun's conjecture: for every n > 4 some prime p < n has both
-- 3p + 8 and (p-1)n + 1 prime.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE SHAPE OF THE PROBLEM. There are two independent ingredients. The SOURCE set
-- S = {p prime : 3p + 8 prime} must be large, and among the elements of S below n at least one
-- must send n to a prime (p-1)n + 1. The existing reduction R1 cuts the range of n at 1004, which
-- separates nothing: both halves are the same statement. This reduction separates the two
-- ingredients instead, with an EXPLICIT density threshold so that the hard half has something
-- concrete to work with rather than an unquantified "there are many candidates".
--
-- WHY A FIXED FINITE CANDIDATE SET CANNOT WORK, which is the first thing an attacker should know.
-- It is tempting to pick a few members of S, say 3, 5, 11, 13, 31, and try to show one of
-- 2n+1, 4n+1, 10n+1, 12n+1, 30n+1 is always prime. I tested exactly that: of the n in
-- [32, 200000], there are 78147 for which ALL of those five forms are composite, the first being
-- n = 32. Worse, residues obstruct the obvious choices: for n ≡ 1 (mod 3) the form 2n+1 is
-- divisible by 3, and for n ≡ 2 (mod 3) both 4n+1 and 10n+1 are, so only two of the five survive
-- there. The witness genuinely has to range over a growing set of primes: the smallest valid p
-- reaches 1951 at n = 75179 in my search.
--
-- COMPUTATION. I verified the conjecture for every n from 5 to 200000 - a witness exists in all of
-- them - and measured the source set: |S ∩ [1,n)| is 70, 358, 2243 and 3937 at n = 10^3, 10^4,
-- 10^5 and 2 * 10^5, against n / log² n = 21.0, 117.9, 754.4, 1342.4, so the ratio is 3.33, 3.04,
-- 2.97, 2.93 - converging to the Hardy-Littlewood constant for the pair (p, 3p+8), about 2.9.
-- The threshold in H1 below uses the safe constant 1, which holds at every n in the verified range
-- except n = 5, where the count is 1 against a bound of 1.93; the glue therefore handles n = 5 by
-- the explicit witness p = 3, with 3·3+8 = 17 and 2·5+1 = 11 both prime.

namespace OMA.R_oeis_a230243_R2

/-- **The source set is large.** For every `n > 5`, at least `n / log² n` primes `p < n` have
`3p + 8` prime.

This is a Hardy-Littlewood statement about the single pair `(p, 3p + 8)` - no reference to the
conjecture's second condition - and the constant is deliberately slack: the true count is about
`2.9 n / log² n`, so the inequality here has a factor of nearly three to spare, and a proof of any
positive-proportion lower bound of this order suffices. It is nonetheless open, being of the same
nature as the twin prime conjecture; sieve methods give the matching upper bound and a lower bound
only for almost-primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n →
    (n : ℝ) / Real.log n ^ 2 ≤
      (((Finset.range n).filter fun p => p.Prime ∧ (3 * p + 8).Prime).card : ℝ)

/-- **A large source set always hits a prime value.** If at least `n / log² n` primes `p < n` have
`3p + 8` prime, then one of them also has `(p-1)n + 1` prime.

This is the open content of the conjecture, now with a usable hypothesis attached. The heuristic
is strongly in its favour: each candidate `p` makes `(p-1)n + 1` prime with probability of order
`1 / log n`, and the candidates are plentiful, so the expected number of successes is of order
`n / log³ n`, which is enormous - failure would require a conspiracy among a growing set of
linear forms in `n`. Making that rigorous is the difficulty: the values `(p-1)n + 1` all lie in
the single residue class `1 mod n`, so a proof must count primes in a fixed class with modulus `n`
up to `n²`, which is precisely the Linnik range where unconditional results are weakest. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n →
    (n : ℝ) / Real.log n ^ 2 ≤
      (((Finset.range n).filter fun p => p.Prime ∧ (3 * p + 8).Prime).card : ℝ) →
    ∃ p : ℕ, p < n ∧ p.Prime ∧ (3 * p + 8).Prime ∧ ((p - 1) * n + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230243.main := by
  intro h1 h2 n hn
  by_cases h5 : n = 5
  · subst h5
    exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · have hlt : 5 < n := by omega
    exact h2 n hlt (h1 n hlt)

end OMA.R_oeis_a230243_R2
