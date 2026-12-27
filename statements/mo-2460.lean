import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

/-!
# Two open extremal problems in finite geometry

Source: https://mathoverflow.net/questions/2460 (Spinorbundle, CC BY-SA)
Credit: @PianothShaveck

The question asks for a list of interesting unsolved problems in
one's field. Here are two in algebraic graph theory, phrased as
collision problems. Count ordered pairs of walks of length one or
two with the same ordered pair of distinct endpoints. Allow the
same walk twice. No regularity is imposed.

* On 99 vertices with average degree 14, can the count be 38808?
* On 3250 vertices with average degree 57, can it be 10559250?

Why these numbers? They are universal lower bounds at the given
densities. The first attainment question is exactly Conway's 99-graph
problem, the second is exactly the missing Moore graph problem.
They ask when local incidence specifications, two short routes per
ordered pair or just one, can be realized globally. A solution of
either optimization problem would thus settle a specific existence
question about strongly regular graphs. Compare the warning in Greg
Muller's answer about innocuous reformulations of difficult problems.

For the status and parameters see arXiv:2610.16266 on Conway's
problem and arXiv:2606.29183 on the remaining diameter-two Moore
case (also arXiv:2210.09577 on the earlier nonexistence claim).
The list is given here with its mathematical content: sharp targets
in the sense of equality tests, not claims that equality is attainable.
-/

namespace OMA.S_mo_2460

open SimpleGraph

def routes {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x y : Fin n) : ℤ :=
  if x = y then 0 else
    (Fintype.card (G.commonNeighbors x y) : ℤ) + if G.Adj x y then 1 else 0

def collisions {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℤ :=
  ∑ x, ∑ y, (routes G x y)^2

def challenge (n k l μ : ℕ) (b : ℤ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∑ x, G.degree x) = n * k →
    b ≤ collisions G ∧ (collisions G = b ↔ G.IsSRGWith n k l μ)

theorem main : challenge 99 14 1 2 38808 ∧ challenge 3250 57 0 1 10559250 := by
  sorry

end OMA.S_mo_2460
