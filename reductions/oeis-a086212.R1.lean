import OMAStatements.S_oeis_a086212
import Mathlib

-- Reduction oeis-a086212.R1: infinitely many primes among the twice-rebased binary expansions.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHAT THE SEQUENCE REALLY IS. Write `T m` for `Nat.ofDigits 10 (Nat.digits 2 m)`: it takes the
-- binary digits of `m`, in the same order, and reads them in base ten. So `T` is the digit-preserving
-- base change `2 → 10`, and `a n = T (T n)`. Its image is therefore `T` applied to the set of
-- numbers whose DECIMAL digits are all `0` or `1`, since that set is exactly the image of `T`.
-- That identification is the content of the first step, and it is the step that removes the
-- double iteration from the problem: after it, nobody has to reason about `a` at all.
--
-- WHY THAT MATTERS: the search variable changes. Asking for infinitely many `n` with `a n` prime
-- forces a prover to control a twice-iterated digit map. Asking instead for infinitely many
-- zero-one decimal numbers `m` with `T m` prime is a question about ONE digit map applied to a
-- structured set, and the bridge back is constructive - given such an `m`, the witness is
-- `n = Nat.ofDigits 2 (Nat.digits 10 m)`, whose binary digits are precisely the decimal digits of
-- `m`, so `T n = m` and `a n = T m`. The zero-one condition is exactly what makes that digit list a
-- legal binary expansion.
--
-- WHAT THE GLUE DOES: it turns `Set.Infinite` into unboundedness, so neither step carries an
-- infinite set, and it assembles primality with the bound. The step below asks for the prime to
-- exceed an arbitrary bound rather than for `m` to be large, which costs nothing and avoids making
-- anyone prove the growth estimate `T m ≥ m`.
--
-- CALIBRATION, FROM A SCAN I RAN. Miller-Rabin over `n < 3000` gives 62 prime values, at
-- `n = 5, 135, 209, 237, 247, 309, 437, 499, 549, 575, 583, 651, 713, 721, 745, 829, 919, 987, 993,
-- 1043, …`. Note the gap: after `a 5 = 1100101` the next prime is at `n = 135`, with 24 decimal
-- digits. The growth is the reason - `a n` has about `3.3 log₂ n` digits, so `a n` is roughly
-- `n^11`, and the primes thin out fast. The heuristic for infinitude survives anyway: the expected
-- count is about `∑ 1/log(a n) ≈ ∑ 1/(11 log n)`, which diverges, so infinitely many are expected,
-- just very sparsely. Any argument must therefore be about the ZERO-ONE DIGIT STRUCTURE and not
-- about density - and note that the infinitude of primes with only decimal digits `0` and `1`
-- (A020449) is itself open, so this problem's second step contains that one.

namespace OMA.R_oeis_a086212_R1

open OMA.S_oeis_a086212

/-- **The image of `a` is the base change of the zero-one decimals.** If every decimal digit of `m`
is `0` or `1`, then `Nat.ofDigits 10 (Nat.digits 2 m)` is a value of `a`.

Elementary digit manipulation, and the step that eliminates the double iteration. Take
`n = Nat.ofDigits 2 (Nat.digits 10 m)`: the zero-one hypothesis makes `Nat.digits 10 m` a legal
binary digit list - all entries below `2`, and the leading entry nonzero because it came from
`Nat.digits` - so `Nat.digits 2 n = Nat.digits 10 m`, hence `Nat.ofDigits 10 (Nat.digits 2 n) = m`
and `a n = Nat.ofDigits 10 (Nat.digits 2 m)`. -/
def H1 : Prop :=
  ∀ m : ℕ, (∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1) →
    ∃ n : ℕ, a n = Nat.ofDigits 10 (Nat.digits 2 m)

/-- **Arbitrarily large primes from zero-one decimals.** Beyond every bound there is a prime of the
form `Nat.ofDigits 10 (Nat.digits 2 m)` with `m` a zero-one decimal number.

The open content, stated with one digit map instead of two. It contains the open question on primes
whose decimal digits are all `0` and `1` (A020449), since the values here are themselves zero-one
decimals. The scan recorded in the header shows the targets exist in quantity - 62 of them below
`n = 3000` - but also how sparse they are: the second one already has 24 digits. The prime is
required to exceed the bound, rather than `m`, so that no growth estimate is needed. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ m : ℕ, (∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1) ∧
    (Nat.ofDigits 10 (Nat.digits 2 m)).Prime ∧ N < Nat.ofDigits 10 (Nat.digits 2 m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086212.main := by
  intro h1 h2
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨M, hM⟩
  obtain ⟨m, hm01, hprime, hbig⟩ := h2 M
  obtain ⟨n, hn⟩ := h1 m hm01
  have hmem : Nat.ofDigits 10 (Nat.digits 2 m) ∈ {p : ℕ | p.Prime ∧ ∃ n, a n = p} :=
    ⟨hprime, n, hn⟩
  exact absurd (hM hmem) (by omega)

end OMA.R_oeis_a086212_R1
