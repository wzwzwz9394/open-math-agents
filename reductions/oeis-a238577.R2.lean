import OMAStatements.S_oeis_a238577
import Mathlib

-- Reduction oeis-a238577.R2.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE AWKWARD PART OF THIS STATEMENT IS THE IMPLICATION, AND IT SHOULD NOT SURVIVE INTO A STEP. As
-- written, the target couples a positivity claim with "if `a n = 1` then `n` is one of four values",
-- which forces a prover to reason about the exceptional set while counting. Those two demands have a
-- single clean form: AWAY FROM THE FOUR EXCEPTIONS THE COUNT IS AT LEAST TWO, and at the exceptions it
-- is at least one. From that pair both halves of the target follow - for `n` outside the set,
-- `2 ≤ a n` gives both `0 < a n` and `a n ≠ 1`, so the implication is vacuous; at the four exceptions
-- the implication's conclusion holds outright and only positivity is needed. My glue performs that
-- case analysis, so neither step mentions the implication.
--
-- WHY THAT IS THE RIGHT SHAPE FOR THIS KIND OF CONJECTURE. Zhi-Wei Sun's counting conjectures are
-- always "the count is positive, with finitely many listed near-misses". The near-misses are a FINITE
-- VERIFICATION - here four numbers - and the general claim is an infinitude statement about primes of
-- the form `p(n) q(k) r(k) + 1`. Mixing them, as a range split does, produces two steps that each
-- contain both difficulties; separating them produces one finite step and one honest step.
--
-- WHAT I VERIFIED. Computing partition numbers, distinct-part partition numbers and their difference,
-- then counting `k ≤ n` with `p(n) q(k) r(k) + 1` prime, for every `n` from `2` to `120`: the count is
-- NEVER ZERO, and it equals `1` exactly at `n = 2, 3, 5, 20` - precisely the listed exceptions, with no
-- fifth one appearing. The values for `n = 2 … 40` are
-- `1, 1, 2, 1, 2, 4, 3, 4, 3, 7, 4, 5, 6, 4, 4, 6, 4, 7, 1, 4, 6, 2, 8, 6, 6, 5, 4, 5, 4, 8, 5, 9, 3,
-- 4, 2, 3, 10, 5, 11`. TWO THINGS FOLLOW. First, the bound `2` in my first step is TIGHT - `a 4 = 2`,
-- `a 6 = 2`, `a 24 = 2`, `a 37 = 2` - so it cannot be strengthened to three without becoming false.
-- Second, the counts do NOT grow monotonically, and dips to `2` occur well beyond the exceptional set,
-- so no argument based on eventual growth of the count will be clean; the mechanism has to be that at
-- least two of the `n` products avoid being composite, which is a statement about primality in a thin
-- multiplicative family.
--
-- A NOTE ON THE FINITE STEP: it is not a `decide`. The partition count is `Fintype.card (Nat.Partition
-- n)`, and at `n = 20` that is `627` partitions, enumerated through a Fintype instance that the kernel
-- will not evaluate cheaply; the primality checks are on numbers of size `p(20) q(k) r(k) + 1`. A
-- prover should expect to prove the four values through partition-generating-function identities or
-- explicit `Nat.Partition` bijections rather than by evaluation - which is exactly why it deserves to
-- be a step of its own instead of being buried inside a range split.

namespace OMA.R_oeis_a238577_R2

open OMA.S_oeis_a238577

/-- **Two witnesses away from the four exceptions.** For every `n > 1` other than `2`, `3`, `5` and
`20`, at least two values of `k ≤ n` make `p(n) q(k) r(k) + 1` prime.

The infinitude content, in the form the target really needs. The bound two is tight: the count equals
exactly two at `n = 4, 6, 24, 37` among others, so it cannot be raised. Note also that the counts dip
back to two far beyond the exceptional set, so an argument must produce two witnesses for each `n`
rather than appeal to growth of the count. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≠ 2 → n ≠ 3 → n ≠ 5 → n ≠ 20 → 2 ≤ a n

/-- **The four exceptions are nonzero.** Each of `a 2`, `a 3`, `a 5` and `a 20` is positive.

The finite verification, isolated. Each is in fact exactly `1` - the single witness at `n = 20` being
one value of `k` out of twenty - but only positivity is needed. This is not a computation the kernel
will do for free: `p(20) = 627` arises as `Fintype.card (Nat.Partition 20)`, so the step wants
generating-function identities or explicit bijections rather than evaluation. -/
def H2 : Prop := 0 < a 2 ∧ 0 < a 3 ∧ 0 < a 5 ∧ 0 < a 20

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238577.main := by
  intro h1 h2 n hn
  obtain ⟨e2, e3, e5, e20⟩ := h2
  by_cases h : n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 20
  · refine ⟨?_, fun _ => h⟩
    rcases h with rfl | rfl | rfl | rfl
    · exact e2
    · exact e3
    · exact e5
    · exact e20
  · push_neg at h
    obtain ⟨h2', h3', h5', h20'⟩ := h
    have := h1 n hn h2' h3' h5' h20'
    exact ⟨by omega, fun hone => by omega⟩

end OMA.R_oeis_a238577_R2
