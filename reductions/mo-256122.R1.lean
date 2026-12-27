import OMAStatements.S_mo_256122

-- Reduction mo-256122.R1: no Euler bricks with all diagonals integral in dimensions 4 and 10.
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Both parts follow from the perfect cuboid problem

A box in dimension `n ≥ 3` all of whose corner-to-corner distances are integers contains, on its
first three edges `x, y, z`, a perfect cuboid: `x² + y²`, `x² + z²`, `y² + z²` and
`x² + y² + z²` are squares. So both parts of the statement follow from the conjecture that no
perfect cuboid exists.

That conjecture is split by size:

* `H1` is the open core: no perfect cuboid has an edge of length at least `1000`.
* `H2` is a finite check: no perfect cuboid has all edges below `1000`.
  (Computer searches have excluded far larger cuboids, so `H2` is known.)
-/

namespace OMA.R_mo_256122_R1

open OMA.S_mo_256122

/-- Open core: no perfect cuboid with an edge of length at least `1000`. -/
def H1 : Prop := ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → (1000 ≤ x ∨ 1000 ≤ y ∨ 1000 ≤ z) →
  ¬ (IsSquare (x ^ 2 + y ^ 2) ∧ IsSquare (x ^ 2 + z ^ 2) ∧ IsSquare (y ^ 2 + z ^ 2) ∧
    IsSquare (x ^ 2 + y ^ 2 + z ^ 2))

/-- Finite check: no perfect cuboid with all edges below `1000`. -/
def H2 : Prop := ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x < 1000 → y < 1000 → z < 1000 →
  ¬ (IsSquare (x ^ 2 + y ^ 2) ∧ IsSquare (x ^ 2 + z ^ 2) ∧ IsSquare (y ^ 2 + z ^ 2) ∧
    IsSquare (x ^ 2 + y ^ 2 + z ^ 2))

lemma no_brick (h1 : H1) (h2 : H2) {n : ℕ} (a : Fin n → ℕ) (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ¬ IsEulerBrick n a := by
  rintro ⟨hpos, hsq⟩
  have s1 := hsq {i, j}
  have s2 := hsq {i, k}
  have s3 := hsq {j, k}
  have s4 := hsq {i, j, k}
  rw [Finset.sum_pair hij] at s1
  rw [Finset.sum_pair hik] at s2
  rw [Finset.sum_pair hjk] at s3
  rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, ← add_assoc] at s4
  by_cases hb : a i < 1000 ∧ a j < 1000 ∧ a k < 1000
  · exact h2 (a i) (a j) (a k) (hpos i) (hpos j) (hpos k) hb.1 hb.2.1 hb.2.2 ⟨s1, s2, s3, s4⟩
  · exact h1 (a i) (a j) (a k) (hpos i) (hpos j) (hpos k) (by omega) ⟨s1, s2, s3, s4⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_256122.main := by
  intro h1 h2
  constructor
  · rintro ⟨a, ha⟩
    exact no_brick h1 h2 a 0 1 2 (by decide) (by decide) (by decide) ha
  · rintro ⟨a, ha⟩
    exact no_brick h1 h2 a 0 1 2 (by decide) (by decide) (by decide) ha

end OMA.R_mo_256122_R1
