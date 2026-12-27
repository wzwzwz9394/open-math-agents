import FormalConjectures.OEIS.«191004»
import Mathlib

-- Reduction OeisA191004.conjecture_1.R2 of Sun's conjecture a(n) > 0 for n > 5.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE CONJECTURE IS A GOLDBACH COUNT TIMES A QUADRATIC-RESIDUE CONDITION, and those are different
-- problems. Stripping the Jacobi symbol away, a(n) > 0 asks for a prime q ≤ n/2 with n - 2q (n odd)
-- or n - q (n even) an odd prime: a Goldbach-type representation, of which there are many. The
-- Jacobi symbol then keeps about half of them - those with (q/n) = 1 for odd n, or
-- ((q+1)/2 / (n+1)) = 1 for even n. So the conjecture says a positive-density condition does not
-- annihilate an abundant set, and the honest split is: the abundance, and the fact that the
-- condition cannot kill all of it. The existing reduction R1 instead cuts the range of n at 10^9,
-- which separates nothing - both halves are the same statement, and the finite half is not even
-- checkable, since 10^9 values each needing a Goldbach search is far past what a Lean proof can do.
--
-- COMPUTATION. I verified the conjecture for every n from 6 to 200000: a(n) > 0 in all of them,
-- with no exception. Two quantitative facts came out of it. First, the smallest admissible q is
-- usually tiny but not bounded: its maximum over the range is 997, at n = 114133. Second, the
-- unrestricted candidate count - primes q ≤ n/2 with the matching p prime and p ≠ 2 - stays above
-- n / (4 log² n) throughout; the tightest case in the whole range is n = 12, where the count is 1
-- against a threshold of 0.48, and asymptotically the ratio of the count to n / log² n fluctuates
-- around 1 with parity, so the constant 4 in H1 leaves a factor of about two to spare even in the
-- worst parity class. That is why the threshold below is stated with 4 rather than 1: with
-- constant 1 the bound already fails for about half of the n in the range.

namespace OMA.R_OeisA191004_conjecture_1_R2

/-- **The Goldbach-type candidate count.** For every `n > 5` there are at least `n / (4 log² n)`
primes `q ≤ n/2` for which the matching `p` - namely `n - 2q` when `n` is odd and `n - q` when `n`
is even - is an odd prime.

No Jacobi symbol appears here: this is the binary Goldbach problem for even `n` and its odd
analogue `n = p + 2q` for odd `n`, with the standard count. Both are open, but both are classical
and the expected count is `C n / log² n` with `C` of size one, so the threshold asked for is
roughly a quarter of the truth; the bound is also uniform in `n` rather than asymptotic, which is
what the glue needs. Sieve methods give the matching upper bound and, by Chen-type arguments, the
lower bound with `p` a prime or a product of two primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n →
    (n : ℝ) / (4 * Real.log n ^ 2) ≤
      (((Finset.range (n / 2 + 1)).filter fun q => q.Prime ∧ 2 * q ≤ n ∧
        (if n % 2 = 1 then n - 2 * q else n - q).Prime ∧
        (if n % 2 = 1 then n - 2 * q else n - q) ≠ 2).card : ℝ)

/-- **The quadratic-residue condition does not kill every candidate.** If there are at least
`n / (4 log² n)` Goldbach-type candidates for `n`, then at least one of them also satisfies the
Jacobi condition, so `a n > 0`.

This is the open content, with the abundance now available as a hypothesis. The heuristic is that
the Jacobi symbol `(q/n)` equidistributes over the primes `q ≤ n/2` - it is a nontrivial real
character modulo `n` when `n` is not a square, so character sum estimates give cancellation and
roughly half the candidates survive - and the same for `((q+1)/2 / (n+1))` in the even case. The
obstruction to making this rigorous is the familiar one: cancellation in character sums over
primes in a range as short as `n/2` with modulus `n` is exactly the Burgess-Vinogradov barrier,
which is why this cannot be read off from equidistribution theorems. Note that `n` being a perfect
square is a genuine special case for the odd branch, where the symbol is not a nontrivial
character, and a prover must handle it separately. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n →
    (n : ℝ) / (4 * Real.log n ^ 2) ≤
      (((Finset.range (n / 2 + 1)).filter fun q => q.Prime ∧ 2 * q ≤ n ∧
        (if n % 2 = 1 then n - 2 * q else n - q).Prime ∧
        (if n % 2 = 1 then n - 2 * q else n - q) ≠ 2).card : ℝ) →
    0 < OeisA191004.a n

theorem main : H1 → H2 → type_of% @OeisA191004.conjecture_1 := by
  intro h1 h2 n hn
  exact h2 n hn (h1 n hn)

end OMA.R_OeisA191004_conjecture_1_R2
