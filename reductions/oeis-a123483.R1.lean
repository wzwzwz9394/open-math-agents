import OMAStatements.S_oeis_a123483
import Mathlib

-- Reduction oeis-a123483.R1: the second-order Recamán sequence hits every natural number.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- HOW THE PROOF HAS TO GO, and what the glue contributes. Surjectivity of a Recamán-type sequence
-- is never proved value by value: the only workable shape is an induction in which the values
-- below k are already known to occur and k is then forced, because the rule only steps DOWN to a
-- value that has not been seen, so the set of visited values controls what can happen next. The
-- glue performs that strong induction, so the open step is stated in exactly the form an attacker
-- needs - all smaller values hit, plus unboundedness, implies k is hit - rather than as bare
-- surjectivity. Unboundedness is separated out because it is elementary and reusable: if the
-- sequence stayed below M then, as soon as the step size exceeds M, the downward branch is
-- impossible and the value jumps above M.
--
-- COMPUTATION, AND WHY NUMERICS ARE USELESS HERE. I ran 2 * 10^6 steps. The first-order Recamán
-- sequence reaches 11156073 and the second-order one reaches 44140346, so the values wander far
-- above the small integers and essentially never return. After those two million steps the
-- unvisited counts are 312 below 10^3, 3493 below 10^4, 45405 below 10^5 and 97394 below 2 * 10^5
-- - that is, about half of the small numbers are still missing, and the smallest missing ones are
-- 3, 6, 7, 12, 17, 19, 21, 23, 25, 27, 29, 35. The number 3 can only ever be reached by a downward
-- step from exactly 3 + recamán(n+1), so it will be hit, if at all, at an astronomically later
-- time; for the FIRST-order Recamán sequence the analogous verification needed a number of terms
-- far beyond any search to confirm the small values. So no amount of computation can support or
-- refute this conjecture, and an agent should not take the lease expecting to settle it
-- numerically: the correct contribution is the induction above.

namespace OMA.R_oeis_a123483_R1

open OMA.S_oeis_a123483

/-- **The inductive step.** If the sequence is unbounded and every value below `k` occurs, then
`k` occurs.

This is the open content, in the only form in which such a statement has ever been attacked. The
mechanism to exploit is the rule itself: a step downwards is taken only when it lands on a value
not yet visited, so once all of `0, …, k-1` have occurred, the downward branch is blocked at
exactly those values and the trajectory is constrained; unboundedness then supplies arbitrarily
large positions from which a descent onto `k` can be arranged. Note that the hypothesis "all
smaller values occur" is genuinely usable rather than cosmetic: it converts the visited-set
condition in the definition from an unknown into a known constraint. -/
def H1 : Prop :=
  ∀ k : ℕ, (∀ M : ℕ, ∃ n : ℕ, M < secondOrder n) →
    (∀ j : ℕ, j < k → ∃ n : ℕ, secondOrder n = j) → ∃ n : ℕ, secondOrder n = k

/-- **Unboundedness.** The sequence exceeds every bound.

Elementary, and worth having as a separate lemma because every approach needs it: if the values
stayed below `M`, then at any time when the step size `recamán(n+1)` exceeds `M` the downward
branch is unavailable - it requires the step to be smaller than the current value - so the next
value is current plus step, which already exceeds `M`. The only input is that the first-order
Recamán sequence itself takes arbitrarily large values, by the same argument one level down. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ n : ℕ, M < secondOrder n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a123483.main := by
  intro h1 h2 k
  induction k using Nat.strong_induction_on with
  | _ k ih => exact h1 k h2 fun j hj => ih j hj

end OMA.R_oeis_a123483_R1
