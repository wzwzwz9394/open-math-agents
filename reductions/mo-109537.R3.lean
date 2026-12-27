import OMAStatements.S_mo_109537
import Mathlib

-- Reduction mo-109537.R3: the expected signed count of outward pivotal edges diverges.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE SECOND CONJUNCT IS FREE, and this reduction removes it. The question asks both that the mean
-- tends to infinity and that it is eventually positive; the second follows from the first, since a
-- real sequence tending to infinity is eventually larger than any constant. The glue derives it,
-- so neither step below mentions positivity and nobody has to prove the same thing twice.
--
-- WHAT REMAINS, and why the square case is singled out. After that, the content is the divergence
-- of the expected signed count for each fixed aspect ratio. The case a = 1 - square boxes - is the
-- delicate one and deserves to be a step of its own: there the box has a left-right symmetry, so
-- the signed count measures a genuine asymmetry between the two radial directions rather than
-- anything inherited from the shape, and the sign of the limit is exactly what the MathOverflow
-- question doubts. For a > 1 the box is wider than tall, crossings are long and the pivotal edges
-- cluster near the narrow direction, so the heuristic for divergence is much more robust. Both
-- steps are stated with the statement's own expected signed count - the average over crossing
-- configurations of the difference between outward and inward oriented pivotal pairs, measured by
-- squared radius - rather than with a proxy ordering such as comparing x-coordinates, which is not
-- the same functional and would not close the problem.

namespace OMA.R_mo_109537_R3

open OMA.S_mo_109537
open Filter

/-- **The square case.** For square boxes the expected signed count of outward pivotal edges tends
to infinity.

This is the heart of the question. In a square box at criticality the left-right and top-bottom
symmetries mean that the signed count is not biased by the geometry of the box, so its divergence
is a statement about the pivotal edges themselves: that an excess of them sits at larger squared
radius than their partners. The MathOverflow question asks precisely whether that excess is even
positive, so a prover should be prepared for the answer to be negative - a proof that the mean
tends to minus infinity for square boxes refutes the conjecture, and that is the cheapest possible
refutation, since the other step is not then needed. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => expectedSignedCount n n) atTop atTop

/-- **The strictly rectangular case.** For every aspect ratio `a > 1` the expected signed count in
the `⌊a n⌋ × n` box tends to infinity.

Here the box is wider than it is tall, so crossings are long and thin and the pivotal edges
concentrate where the crossing is constrained. The heuristic for divergence is stronger than in the
square case - the number of pivotal edges itself grows like a positive power of `n` by the
four-arm exponent, and the asymmetry between the two radial directions no longer has to overcome a
symmetry of the box - but it is still open, and a proof here does not give the square case, since
the limit `a → 1` is not uniform. -/
def H2 : Prop :=
  ∀ a : ℝ, 1 < a → Tendsto (fun n : ℕ => expectedSignedCount ⌊a * (n : ℝ)⌋₊ n) atTop atTop

theorem main : H1 → H2 → type_of% @OMA.S_mo_109537.main := by
  intro h1 h2 a ha
  have h1' : Tendsto (fun n : ℕ => expectedSignedCount n n) atTop atTop := h1
  have hdiv : Tendsto (fun n : ℕ => expectedSignedCount ⌊a * (n : ℝ)⌋₊ n) atTop atTop := by
    rcases eq_or_lt_of_le ha with heq | hlt
    · have hfloor : ∀ n : ℕ, ⌊a * (n : ℝ)⌋₊ = n := by
        intro n
        rw [← heq, one_mul, Nat.floor_natCast]
      simpa only [hfloor] using h1' 
    · exact h2 a hlt
  exact ⟨hdiv, hdiv.eventually_gt_atTop 0⟩

end OMA.R_mo_109537_R3
