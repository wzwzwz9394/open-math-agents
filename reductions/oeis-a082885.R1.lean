import OMAStatements.S_oeis_a082885
import Mathlib

-- Reduction oeis-a082885.R1 of the A082885 conjecture: the sums of the large-gap primes and of
-- all primes have ratio e.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHERE e COMES FROM. A082885 collects the primes p whose gap to the next prime exceeds log p.
-- Under Cramér's model the normalised gaps are exponential with mean one, so a proportion
-- exp(-1) of primes qualify; Gallagher's theorem derives the same density from the Hardy-
-- Littlewood prime k-tuples conjecture. If the density is θ then the i-th term of A082885 is
-- about the (i/θ)-th prime, so a(i)/p(i) is about (1/θ)(1 + log(1/θ)/log i), which tends to
-- 1/θ = e. The conjecture is therefore exactly the Cramér-Gallagher density statement, repackaged
-- as a ratio of partial sums - and the ratio of sums has the same limit as the ratio of terms,
-- because a ratio of sums of positive quantities is a weighted average of the term ratios. That
-- last step is what the glue needs, and it is the reason this reduction splits the way it does.
--
-- COMPUTATION, and a warning about the numerics. I segment-sieved to 3 * 10^9, collecting both
-- series. The ratio of partial sums at N = 10^3, 10^4, 10^5, 10^6, 10^7 and 5 * 10^7 terms is
-- 2.792464, 2.802713, 2.919645, 2.784128, 2.799586, 2.801084, against e = 2.718282 - about three
-- per cent HIGH and not visibly falling, which naive testing would read as a refutation. It is
-- not: over the same range the density of A082885 in the primes is 0.380577 at 1.44 * 10^8 primes,
-- still above exp(-1) = 0.367879, and the term ratio carries the correction
-- (1/θ)(1 + log(1/θ)/log i), which at i = 5 * 10^7 contributes a factor 1.055 and predicts 2.77.
-- Both corrections die only like 1/log i, so convergence to e is extremely slow and no feasible
-- computation can confirm it; that is a fact worth recording before anyone spends a lease trying.

namespace OMA.R_oeis_a082885_R1

open Filter Finset
open scoped Topology

/-- **The i-th large-gap prime is asymptotically `e` times the i-th prime.** Writing `q i` for the
`i`-th prime whose gap to the next prime exceeds its logarithm, `q i / p i → e`.

This is the whole arithmetic content. It is equivalent to the Cramér-Gallagher statement that the
primes with larger-than-average gap have relative density `exp(-1)` in the primes, together with
the regularity of `p i ~ i log i` that converts a density into a ratio of ranks: a set of primes
of relative density `θ` has its `i`-th element near the `(i/θ)`-th prime. The predicate is spelled
out in full - `p` prime and `log p` below the distance to `Nat.find (Nat.exists_infinite_primes
(p+1))`, the least prime above `p` - so that this step does not depend on the statement file. -/
def H1 : Prop :=
  Tendsto (fun i : ℕ =>
      (Nat.nth (fun p : ℕ => p.Prime ∧
        Real.log p < ((Nat.find (Nat.exists_infinite_primes (p + 1)) : ℝ) - (p : ℝ))) i : ℝ)
        / (Nat.nth Nat.Prime i : ℝ))
    atTop (𝓝 (Real.exp 1))

/-- **A ratio of sums with positive denominators inherits the limit of the ratio of terms.** If
`v i > 0`, the partial sums of `v` diverge and `u i / v i → L`, then
`(∑_{i<N} u i) / (∑_{i<N} v i) → L`.

This is the Toeplitz, or weighted Cesàro, principle: the ratio of sums is the average of the term
ratios `u i / v i` weighted by `v i / ∑ v`, and those weights are nonnegative, sum to one, and
have each individual weight tending to zero because the denominators diverge. It is pure analysis,
with no arithmetic in it, and it is stated here for arbitrary sequences precisely so that it can
be reused: every OEIS conjecture that compares the partial sums of a subsequence of the primes
with the partial sums of the primes needs exactly this lemma, and it is the only thing standing
between the density statement and the stated form of this conjecture. -/
def H2 : Prop :=
  ∀ (u v : ℕ → ℝ) (L : ℝ), (∀ i, 0 < v i) →
    Tendsto (fun N : ℕ => ∑ i ∈ range N, v i) atTop atTop →
    Tendsto (fun i : ℕ => u i / v i) atTop (𝓝 L) →
    Tendsto (fun N : ℕ => (∑ i ∈ range N, u i) / (∑ i ∈ range N, v i)) atTop (𝓝 L)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a082885.main := by
  intro h1 h2
  have hvpos : ∀ i : ℕ, (0 : ℝ) < (Nat.nth Nat.Prime i : ℝ) := by
    intro i
    exact_mod_cast (Nat.prime_nth_prime i).pos
  have hdiv : Tendsto (fun N : ℕ => ∑ i ∈ range N, (Nat.nth Nat.Prime i : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2le : ∀ i ∈ range N, (1 : ℝ) ≤ (Nat.nth Nat.Prime i : ℝ) := by
      intro i _
      exact_mod_cast (Nat.prime_nth_prime i).one_lt.le
    calc (N : ℝ) = ∑ _i ∈ range N, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ range N, (Nat.nth Nat.Prime i : ℝ) := Finset.sum_le_sum h2le
  exact h2 _ _ _ hvpos hdiv h1

end OMA.R_oeis_a082885_R1
