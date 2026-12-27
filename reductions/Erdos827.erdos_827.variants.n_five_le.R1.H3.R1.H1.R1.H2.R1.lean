import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H1_R1
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.H1.R1.H2.R1 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.H1.R1.H2
-- Credit: @cubeysoft

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H1_R1_H2_R1

open Erdos827 EuclideanGeometry Finset
open scoped Classical

/- Refine @jfsagasti's 17-extension case. Each extension contributes
three colours. Each colour occurs at most six times by the two-circle
bound on each of the three chords. Counting incidences and pairs of
frequent colours forces at least 25 unordered pairs with disjoint
colour sets. Without a rainbow five, each such pair has a collision
involving a triangle through both extensions. H2 retains the original
hypotheses and restricts the residual case to 50 such ordered pairs. -/
def H1 : Prop := ∀ T Z : Finset ℝ², T.card = 3 → Z.card = 17 → Disjoint T Z →
    InGeneralPosition (↑(T ∪ Z) : Set ℝ²) →
    (∀ u ∈ Z, HasDistinctCircumradii (insert u T)) →
    (¬ ∃ Y ⊆ T ∪ Z, Y.card = 5 ∧ HasDistinctCircumradii Y) →
    50 ≤ ∑ u ∈ Z, (Z.filter (fun v =>
      (v ≠ u ∧ ∀ B ∈ T.powersetCard 2, ∀ C ∈ T.powersetCard 2, ∀ r : ℝ,
        OnCircleOfRadius (insert u B) r → ¬ OnCircleOfRadius (insert v C) r) ∧
      ∃ A ⊆ insert u (insert v T), ∃ D ⊆ insert u (insert v T),
        A.card = 3 ∧ D.card = 3 ∧ A ≠ D ∧ u ∈ A ∧ v ∈ A ∧
        ∃ r : ℝ, OnCircleOfRadius A r ∧ OnCircleOfRadius D r)).card

def H2 : Prop := ∀ T Z : Finset ℝ², T.card = 3 → Z.card = 17 → Disjoint T Z →
    InGeneralPosition (↑(T ∪ Z) : Set ℝ²) →
    (∀ u ∈ Z, HasDistinctCircumradii (insert u T)) →
    (∀ u ∈ Z, ∃ v ∈ Z, v ≠ u ∧
      ∀ B ∈ T.powersetCard 2, ∀ C ∈ T.powersetCard 2, ∀ r : ℝ,
        OnCircleOfRadius (insert u B) r → ¬ OnCircleOfRadius (insert v C) r) →
    (50 ≤ ∑ u ∈ Z, (Z.filter (fun v =>
      (v ≠ u ∧ ∀ B ∈ T.powersetCard 2, ∀ C ∈ T.powersetCard 2, ∀ r : ℝ,
        OnCircleOfRadius (insert u B) r → ¬ OnCircleOfRadius (insert v C) r) ∧
      ∃ A ⊆ insert u (insert v T), ∃ D ⊆ insert u (insert v T),
        A.card = 3 ∧ D.card = 3 ∧ A ≠ D ∧ u ∈ A ∧ v ∈ A ∧
        ∃ r : ℝ, OnCircleOfRadius A r ∧ OnCircleOfRadius D r)).card) →
    ∃ Y ⊆ T ∪ Z, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H1_R1.H2 := by
  intro count extend T Z ht hz disj gp clean partners
  by_contra no
  exact no (extend T Z ht hz disj gp clean partners (count T Z ht hz disj gp clean no))

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H1_R1_H2_R1
