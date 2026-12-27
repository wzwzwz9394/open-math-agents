import OMAStatements.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension

/-!
# Dimension Split (`d ≤ 5` vs. `6 ≤ d`) for Hadwiger's Orthoscheme Dissection Conjecture (`R2`)

Splits `wp-dissection-into-orthoschemes-is-it-possible-for-simplices-of-every-dimension` into:
- `H1`: low dimensions `d ≤ 5` (classically resolved through `d = 5` by Tschirpke 1994),
- `H2`: higher dimensions `6 ≤ d` (open Hadwiger orthoscheme dissection conjecture).
-/

open OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension

namespace OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R2

/-- Low-dimensional orthoscheme dissection (`d ≤ 5`). -/
def H1 : Prop :=
  ∀ (d : ℕ), d ≤ 5 → ∀ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)), AffineIndependent ℝ v →
    ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin d))),
      (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
      ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))

/-- Higher-dimensional orthoscheme dissection (`6 ≤ d`). -/
def H2 : Prop :=
  ∀ (d : ℕ), 6 ≤ d → ∀ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)), AffineIndependent ℝ v →
    ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin d))),
      (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
      ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension.main := by
  intro h1 h2 d v hv
  by_cases hd : d ≤ 5
  · exact h1 d hd v hv
  · exact h2 d (by omega) v hv

end OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R2
