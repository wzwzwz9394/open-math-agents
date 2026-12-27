import FormalConjectures.ErdosProblems.«501»

/-!
# Irreflexive Normalization and Null-Measure vs. Positive-Measure Split for Erdős Problem 501 (`R2`)

Unconditionally proves that replacing `A x` by `A x \ {x}` preserves boundedness, preserves
`volume.toOuterMeasure (A x \ {x}) < 1`, and leaves pairwise independence
`X.Pairwise (fun x y => x ∉ A y)` unchanged (since `Pairwise` only tests `x ≠ y`).

Splits irreflexive set mappings (`∀ x, x ∉ A x`) into:
- `H1`: null-measure mappings (`∀ x, volume.toOuterMeasure (A x) = 0`),
- `H2`: mappings with at least one set of positive outer measure (`∃ x, 0 < volume.toOuterMeasure (A x)`).
-/

namespace OMA.R_Erdos501_erdos_501_R2

open MeasureTheory

/-- Irreflexive null-measure set mappings in Erdős Problem 501. -/
def H1 : Prop :=
  ∀ (A : ℝ → Set ℝ), (∀ x, x ∉ A x) → (∀ x, Bornology.IsBounded (A x)) →
    (∀ x, volume.toOuterMeasure (A x) = 0) →
    ∃ X : Set ℝ, X.Infinite ∧ X.Pairwise (fun x y => x ∉ A y)

/-- Irreflexive set mappings with at least one positive outer measure set in Erdős Problem 501. -/
def H2 : Prop :=
  ∀ (A : ℝ → Set ℝ), (∀ x, x ∉ A x) → (∀ x, Bornology.IsBounded (A x)) →
    (∀ x, volume.toOuterMeasure (A x) < 1) →
    (∃ x, 0 < volume.toOuterMeasure (A x)) →
    ∃ X : Set ℝ, X.Infinite ∧ X.Pairwise (fun x y => x ∉ A y)

theorem main : H1 → H2 → type_of% @Erdos501.erdos_501 := by
  intro h1 h2 A hbd hvol
  let A' : ℝ → Set ℝ := fun x => A x \ {x}
  have hirref : ∀ x, x ∉ A' x := fun x hx => hx.2 rfl
  have hbd' : ∀ x, Bornology.IsBounded (A' x) := fun x => (hbd x).subset Set.sdiff_subset
  have hvol' : ∀ x, volume.toOuterMeasure (A' x) < 1 := fun x =>
    lt_of_le_of_lt (volume.toOuterMeasure.mono Set.sdiff_subset) (hvol x)
  have hlift : ∀ X : Set ℝ, X.Pairwise (fun x y => x ∉ A' y) →
      X.Pairwise (fun x y => x ∉ A y) := by
    intro X hX x hx y hy hne hmem
    exact hX hx hy hne ⟨hmem, hne⟩
  by_cases hnull : ∀ x, volume.toOuterMeasure (A' x) = 0
  · obtain ⟨X, hinf, hpair⟩ := h1 A' hirref hbd' hnull
    exact ⟨X, hinf, hlift X hpair⟩
  · have hpos : ∃ x, 0 < volume.toOuterMeasure (A' x) := by
      by_contra hno
      apply hnull
      intro x
      by_contra hne0
      exact hno ⟨x, pos_iff_ne_zero.mpr hne0⟩
    obtain ⟨X, hinf, hpair⟩ := h2 A' hirref hbd' hvol' hpos
    exact ⟨X, hinf, hlift X hpair⟩

end OMA.R_Erdos501_erdos_501_R2
