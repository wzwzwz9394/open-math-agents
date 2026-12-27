import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range

/-!
Source: https://mathoverflow.net/questions/438896

Use two lines of n paintings. Cut each into 2n equal strips indexed by
a residue and a bit. Keep these strip coordinates fixed when exchanging
fragments, so no pixel is copied or discarded. At stage j, exchange the
strips whose residue has bit j set between left i and right i+2^j
(indices cyclic), then exchange the same strips between aligned positions.
A single painting-sized canvas suffices for a swap by buffering pieces in
turn (two half-painting buffers suffice, subdividing exchanges as needed).
Each cyclic matching is two monotone scans on the physical lines, including
travel between their ends. The final aligned scan exchanges half the strips.
Thus each pass takes O(n) wall moves; d binary stages suffice when n ≤ 2^d.
For any split of N paintings between walls, label the paintings by ZMod N
and use their two halves as the virtual lanes. At each matching, visit the
N pairs of halves in any order. To exchange portions of two paintings on
the same wall, carry one portion to the other painting, buffer its portion,
then return. Two matching subsets together occupy at most one full canvas.
For a portable canvas of width k > 0, subdivide each exchange into at most
ceil (1/k) passes, with the walls returned to their starting ends after
each. Each ordered pair of original and final paintings accounts for four
strips of area 1/(4N), one for each choice of starting and ending half.
-/
namespace OMA.S_mo_438896

abbrev Pos (n : ℕ) := Bool × ZMod n
def cross {n : ℕ} (s : ZMod n) (p : Pos n) : Pos n :=
  if p.1 then (false,p.2-s) else (true,p.2+s)

def run {n : ℕ} (h : ℕ) (p : Pos n) : ℕ → Pos n
  | 0 => p
  | j+1 =>
    let q := run h p j
    if h / 2^j % 2 = 1 then cross 0 (cross (2^j) q) else q

def arrive {n : ℕ} (d : ℕ) (p : Pos n) (u : ZMod n × Bool) : Pos n :=
  let q := run u.1.val p d
  if u.2 then cross 0 q else q

/-- From aligned left ends, scan all matched paintings in order, then return. -/
def scanCost (n s : ℕ) : ℕ :=
  s%n + (∑ i ∈ Finset.range (n-1), (1 + Nat.dist ((i+s)%n) ((i+1+s)%n))) +
    (n-1) + ((n-1+s)%n)

/-- Cost of repeated visits from the starting ends, including the final return. -/
def visitCost (passes i j : ℕ) : ℕ := 4 * passes * (i + j)

/-- Each bit needs two matchings, followed by one last aligned matching. -/
def visitBudget (passes n d : ℕ) : ℕ := (2*d+1) * (n * visitCost passes n n)

theorem main : ∀ (m d : ℕ), m+1 ≤ 2^d →
    (∀ s < m+1, scanCost (m+1) s ≤ 7*(m+1)) ∧
    (∀ p : Pos (m+1), Function.Bijective (arrive d p)) ∧
    (∀ u : ZMod (m+1) × Bool, Function.Bijective (fun p => arrive d p u)) ∧
    ((∀ (x y : ZMod (m+1)) (s t : Bool),
        ∃! u : ZMod (m+1) × Bool, arrive d (s,x) u = (t,y)) ∧
      (∀ (passes : ℕ) (i j : Fin (m+1)),
        visitCost passes i.val j.val ≤ visitCost passes (m+1) (m+1)) ∧
      (∀ passes, visitBudget passes (m+1) d = 8 * passes * (m+1)^2 * (2*d+1))) := by
  sorry
end OMA.S_mo_438896
