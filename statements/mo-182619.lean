import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite

/-!
Source: https://mathoverflow.net/questions/182619

We use distinct vertex labels and unordered children. Allocation assigns
disjoint sets of child labels to the parents in increasing label order.
A tree is encoded by its root and its successive labelled levels. Each
nonroot label appears once, in the block belonging to its unique parent.
Height counts edges. Empty final levels have just one encoding.
-/
namespace OMA.S_mo_182619

def Allocation {n : ℕ} (d : ℕ) : ℕ → Finset (Fin n) → Type
  | 0, U => Fin (if U = ∅ then 1 else 0)
  | p+1, U => (A : U.powerset) ×
      (Fin (if A.val.card ≤ d then 1 else 0) × Allocation d p (U \ A.val))

def Forest {n : ℕ} (d : ℕ) : ℕ → ℕ → Finset (Fin n) → Type
  | 0, _, U => Fin (if U = ∅ then 1 else 0)
  | h+1, p, U => (A : U.powerset) ×
      (Allocation d p A.val × Forest d h A.val.card (U \ A.val))

def Tree (d h n : ℕ) := (r : Fin n) × Forest d h 1 (Finset.univ.erase r)

def distributions (d : ℕ) : ℕ → ℕ → ℕ
  | 0, u => if u = 0 then 1 else 0
  | p+1, u => ∑ j ∈ Finset.range (u+1),
      u.choose j * ((if j ≤ d then 1 else 0) * distributions d p (u-j))

def forests (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, u => if u = 0 then 1 else 0
  | h+1, p, u => ∑ j ∈ Finset.range (u+1),
      u.choose j * (distributions d p j * forests d h j (u-j))

theorem main : ∀ d h v : ℕ,
    (∑ n ∈ Finset.range (v+1), Nat.card (Tree d h n)) =
      ∑ n ∈ Finset.range (v+1), n * forests d h 1 (n-1) := by
  sorry

end OMA.S_mo_182619
