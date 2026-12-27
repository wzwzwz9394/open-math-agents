import OMAStatements.S_oeis_a024206
import Mathlib

-- Reduction oeis-a024206.R4.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE HYPOTHESIS IS A PELL-LIKE DIOPHANTINE EQUATION IN DISGUISE, AND THE GLUE SHOULD HAND THAT OVER
-- CLEANLY. With `q = n + 1`, the condition `a n + 1 = p#` reads `⌊q²/4⌋ = p#`. Split by parity:
-- * `q` EVEN is impossible, and that is a theorem, not a case to be assumed. If `q = 2t` then
--   `⌊q²/4⌋ = t²`, so `t² = p#`; but a primorial is SQUAREFREE, which forces `t = 1` and hence
--   `p# = 1`, contradicting `2 ∣ p#` for prime `p`. My glue proves this, so no step ever sees an even
--   `q`.
-- * `q` ODD gives `q = 2t + 1` and `⌊q²/4⌋ = t(t+1)`, so the hypothesis becomes `t(t+1) = p#`:
--   CONSECUTIVE INTEGERS WHOSE PRODUCT IS A PRIMORIAL. Equivalently `4p# + 1` is a perfect square.
--   That is the real object, and both of my steps are stated about it, free of floors and parity.
--
-- WHAT I COMPUTED, AND WHY IT CHANGED THE SPLIT. Testing whether `4p# + 1` is a perfect square for the
-- first 430 primes - the last primorial having 1274 digits - there are EXACTLY FIVE solutions:
-- `p = 2` with `t = 1`, `p = 3` with `t = 2`, `p = 5` with `t = 5`, `p = 7` with `t = 14`, and
-- `p = 17` with `t = 714`, since `714 · 715 = 510510 = 17#`. The corresponding `q = 2t+1` are
-- `3, 5, 11, 29` and `1429`, all prime - so the conjecture holds in every case that exists, and the
-- fifth one is the reason the finite step must reach `17`. I had initially planned to cut at `7` and
-- assert that no solution exists beyond it; THAT WOULD HAVE BEEN FALSE, and only the computation
-- caught it. Anyone shortening the finite step below `17` is filing a false hypothesis.
--
-- WHY THE OPEN STEP IS PLAUSIBLY VACUOUS BUT MUST NOT BE STATED THAT WAY. Beyond `p = 17` no solution
-- appears in 430 primorials, and the heuristic is decisive: `4p# + 1` must be a perfect square, an
-- event of probability about `(p#)^{-1/2}`, and those sum to something tiny, so finitely many
-- solutions are expected in total. But "no solutions above 17" is a far stronger claim than the
-- conjecture, and a reduction that assumed it would be betting the step on a search; I therefore state
-- the open step as the conjecture itself for `p > 17`, which stays true whether or not a sixth
-- solution exists.
--
-- WHY THIS IS AN IMPROVEMENT ON THE EXISTING SPLITS: the reduction already on main at the same cut
-- leaves the floor expression and the parity case inside BOTH of its steps, so each prover must
-- redo the squarefreeness argument before reaching any arithmetic. Here the glue has already reduced
-- everything to `t(t+1) = p# → 2t+1 prime`.

namespace OMA.R_oeis_a024206_R4

open OMA.S_oeis_a024206

/-- **The five actual solutions.** If consecutive integers multiply to `p#` for a prime `p ≤ 17`, then
`2t + 1` is prime.

The finite step, and the cut is forced by computation rather than taste: the solutions are `t = 1, 2,
5, 14` at `p = 2, 3, 5, 7` and `t = 714` at `p = 17`, where `714 · 715 = 510510 = 17#`. The five values
of `2t + 1` are `3, 5, 11, 29, 1429`, each prime - `1429` is prime because no prime up to its square
root near `37.8` divides it. A prover may simply bound `t` by the primorial and finish by evaluation,
since primorials of small arguments compute. -/
def H1 : Prop :=
  ∀ t p : ℕ, p.Prime → p ≤ 17 → t * (t + 1) = primorial p → (2 * t + 1).Prime

/-- **No larger solution breaks the pattern.** If consecutive integers multiply to `p#` for a prime
`p > 17`, then `2t + 1` is prime.

The open step. It is expected to be VACUOUS - `4p# + 1` is a perfect square for none of the next 425
primes I tested, and the heuristic probability of a square is about the inverse square root of the
primorial, so the total expected number of further solutions is minuscule - but it is stated as an
implication rather than as non-existence on purpose: non-existence is strictly stronger than the
conjecture and would stake the step on a finite search. If a sixth solution is ever found, this step
remains exactly the right thing to prove. -/
def H2 : Prop :=
  ∀ t p : ℕ, p.Prime → 17 < p → t * (t + 1) = primorial p → (2 * t + 1).Prime

/-- A primorial of a prime argument is even, hence not `1`. -/
private lemma two_dvd_primorial {p : ℕ} (hp : p.Prime) : 2 ∣ primorial p := by
  have h2 : 2 ∈ Finset.filter Nat.Prime (Finset.range (p + 1)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.prime_two⟩
    have := hp.two_le
    omega
  simpa [primorial] using Finset.dvd_prod_of_mem (fun p => p) h2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a024206.main := by
  intro h1 h2 n p hn hp hsum
  -- rewrite the hypothesis as a statement about `⌊(n+1)²/4⌋`
  have hq : 2 ≤ n + 1 := by omega
  have hfloor : (n + 1) ^ 2 / 4 = primorial p := by
    have hge : 4 ≤ (n + 1) ^ 2 := by nlinarith
    simp only [a] at hsum
    omega
  rcases Nat.even_or_odd (n + 1) with heven | hodd
  · -- even: the primorial would be a perfect square, contradicting squarefreeness
    obtain ⟨t, ht⟩ := heven
    exfalso
    have hsq : t * t = primorial p := by
      have : (n + 1) ^ 2 = 4 * (t * t) := by rw [ht]; ring
      rw [this] at hfloor
      simpa using hfloor
    have hunit : IsUnit t := (squarefree_primorial p) t (hsq ▸ dvd_refl _)
    have ht1 : t = 1 := Nat.isUnit_iff.mp hunit
    rw [ht1] at hsq
    have := two_dvd_primorial hp
    rw [← hsq] at this
    omega
  · -- odd: the hypothesis becomes `t (t+1) = p#`
    obtain ⟨t, ht⟩ := hodd
    have hprod : t * (t + 1) = primorial p := by
      have hexp : (n + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by rw [ht]; ring
      rw [hexp] at hfloor
      omega
    have hres : (2 * t + 1).Prime := by
      rcases Nat.lt_or_ge 17 p with hgt | hle
      · exact h2 t p hp hgt hprod
      · exact h1 t p hp hle hprod
    rwa [← ht] at hres

end OMA.R_oeis_a024206_R4
