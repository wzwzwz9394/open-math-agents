import Mathlib

/-!
# Largest subset of the fourteen by fourteen grid with no axis-parallel square

Source: problem `maximum-axis-parallel-square-free-grid-subsets` of Left to Solve.

An axis-parallel square is the four corners of a square whose sides are parallel to the axes, of
any positive side length. The entry asks to determine the largest size of a subset of the fourteen
by fourteen integer grid containing no such square, the first unknown case of the sequence: the
values up to thirteen are certified, the best known construction for fourteen has one hundred and
twelve points, and the entry records that no matching upper bound is known.

What this file states, and why. Determining the value is not a statable target and nobody has
conjectured one, but the two halves are not symmetric: the lower bound is already a known
construction, so the ENTIRE open content is the upper bound. The file therefore asserts exactly
that open half - every square-free subset has at most one hundred and twelve points - which is a
genuine prove-or-disprove: a proof settles the value, since the construction supplies the other
half, and a disproof is a square-free subset with one hundred and thirteen points, which improves
the record and is checkable in seconds.

Encoding. The grid is the product of the first fourteen naturals with itself, a subset is a finite
set of pairs, and containing a square is the existence of a corner and a positive side length with
all four corners in the set. Nothing here needs the grid's upper edge to be mentioned twice:
membership in the grid bounds the coordinates, and the side length is left free, so squares that
would leave the grid simply cannot have all four corners in the subset.
-/

namespace OMA.S_maximum_axis_parallel_square_free_grid_subsets

/-- The set contains the four corners of an axis-parallel square of positive side length. -/
def HasSquare (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ x y d : ℕ, 0 < d ∧ (x, y) ∈ S ∧ (x + d, y) ∈ S ∧ (x, y + d) ∈ S ∧ (x + d, y + d) ∈ S

/-- No square-free subset of the fourteen by fourteen grid has more than 112 points. -/
theorem main :
    ∀ S : Finset (ℕ × ℕ), S ⊆ Finset.range 14 ×ˢ Finset.range 14 → ¬ HasSquare S →
      S.card ≤ 112 := by
  sorry

end OMA.S_maximum_axis_parallel_square_free_grid_subsets
