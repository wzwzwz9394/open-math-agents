import OMAStatements.S_oeis_a295838
import Mathlib

-- Reduction oeis-a295838.R2: every term of A295838 is a difference of infinitely many prime pairs.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE SEQUENCE CONTRIBUTES EXACTLY ONE ARITHMETIC FACT, AND IT IS DIVISIBILITY BY SIX. The terms
-- are `a 0 = 0` and `a (n+1) = 256 * a n + 126`, so `a 1 = 126`, `a 2 = 32382`, and in closed form
-- `a n = 126 * (256^n - 1)/255`. Since `126 = 2 * 3^2 * 7` and the recursion adds `126` to an even
-- multiple of three, every term from `a 1` on is divisible by `6` - and divisibility by `6` is
-- precisely what a prime-pair statement needs, because a gap not divisible by `6` forces one of
-- `p`, `p + d` into a residue class with a small factor beyond finitely many exceptions. That is
-- the only property of this sequence the problem uses, and it is the first step.
--
-- THE GLUE HANDLES THE DEGENERATE TERM, WHICH IS NOT DEGENERATE AT ALL. For `n = 0` the term is
-- `0`, so the set in question is `{p | p prime ∧ p prime}`, that is the primes themselves, and the
-- claim is Euclid's theorem - already in Mathlib. A reduction that left `n = 0` inside a step would
-- be handing a prover a case that is both trivial and structurally different from the rest. The
-- glue also proves positivity of the terms, `126 ≤ a n` for `n ≥ 1`, by the same induction.
--
-- WHAT REMAINS IS DE POLIGNAC, AND IT IS STATED IN REUSABLE FORM. The second step asks for the
-- infinitude of prime pairs at distance `d` for EVERY positive multiple of six - the classical de
-- Polignac conjecture restricted to the residue class that matters. I state it for all such `d`
-- rather than for the specific terms `a n` on purpose: the specific values play no role whatsoever
-- in any known approach, and a proof of the general statement serves every other sequence of even
-- gaps on this board. Note the restriction to multiples of six makes the step weaker than full de
-- Polignac, hence easier, while still covering this problem.
--
-- STATE OF THE ART, so nobody expects this to fall out of sieves: Zhang and the Polymath work give
-- infinitely many prime pairs at SOME bounded distance, and Maynard–Tao bring the bound to `246`,
-- but no single admissible `d` is known to occur infinitely often - not even `2` or `6`. The step
-- below is therefore open for every `d`, and the smallest instance `d = 6` ("sexy primes") is
-- exactly as open as the general case.

namespace OMA.R_oeis_a295838_R2

open OMA.S_oeis_a295838

/-- **The terms are multiples of six.** From `a 1 = 126` onwards every term of A295838 is divisible
by `6`.

Elementary: induct on the recursion `a (n+1) = 256 * a n + 126`. The base `a 1 = 126 = 6 * 21` and
the step is immediate since `6 ∣ 126`. The same induction gives the closed form
`a n = 126 * (256^n - 1)/255` if one prefers it, but the recursion suffices. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → 6 ∣ a n

/-- **De Polignac for multiples of six.** For every positive `d` divisible by `6` there are
infinitely many primes `p` with `p + d` also prime.

The open content, stated for all such `d` rather than for the terms of this sequence, because no
approach uses the specific values and a proof serves every analogous problem. Zhang's theorem and
the Maynard–Tao refinement give infinitely many prime pairs at some distance below `246`, but no
individual admissible distance is known to occur infinitely often, so this is open even for
`d = 6`. The restriction to multiples of six keeps the step as weak as the application needs. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → 6 ∣ d → Set.Infinite {p : ℕ | p.Prime ∧ (p + d).Prime}

/-- Every term from the first on is at least `126`. -/
private lemma le_a {n : ℕ} (hn : 1 ≤ n) : 126 ≤ a n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => simp [a]
  | succ m ih => simp only [a]; omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a295838.main := by
  intro h1 h2 n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : {p : ℕ | p.Prime ∧ (p + a 0).Prime} = {p : ℕ | p.Prime} := by
      ext p; simp [a]
    rw [this]
    exact Nat.infinite_setOf_prime
  · exact h2 (a n) (by have := le_a hn; omega) (h1 n hn)

end OMA.R_oeis_a295838_R2
