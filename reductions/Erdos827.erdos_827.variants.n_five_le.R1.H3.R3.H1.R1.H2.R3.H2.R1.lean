import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R3
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R3.H2.R1 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R3.H2
-- Credit: @cubeysoft

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R3_H2_R1

open Erdos827 EuclideanGeometry Finset
open scoped Classical

/- Refine @samuelmichelich's capped case. For every prescribed pair, H1
counts at least 199 rainbow quartets and finds nine whose exterior pairs
are disjoint. The direction classes have size at most 22 off the pair.
In a maximum matching of size m, failure of a two-edge augmentation
leaves 35-m vertices with at most m(m+1) ordered edges. For m ≤ 8 the
direction count gives at least 85, exceeding 72. H2 asks for the fifth
point conclusion with this local information for every pair. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∀ (c : ℝ²) (α β γ : ℝ), α ^ 2 + β ^ 2 ≠ 0 →
    (X.filter (fun x =>
      α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
        2 * β * (x 0 - c 0) * (x 1 - c 1) = γ)).card ≤ 24) →
  ∀ a ∈ X, ∀ b ∈ X, a ≠ b →
    199 ≤ ((X.powersetCard 4).filter (fun Q =>
      a ∈ Q ∧ b ∈ Q ∧ HasDistinctCircumradii Q)).card ∧
    ∃ M : Finset (Finset ℝ²),
      ((∀ e ∈ M, e ⊆ (X.erase a).erase b ∧ e.card = 2 ∧
        HasDistinctCircumradii (insert a (insert b e))) ∧
        (M : Set (Finset ℝ²)).Pairwise Disjoint) ∧ M.card = 9

def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
    ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
    222 + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) →
  (∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card) →
  (∀ (c : ℝ²) (α β γ : ℝ), α ^ 2 + β ^ 2 ≠ 0 →
    (X.filter (fun x =>
      α * ((x 0 - c 0) ^ 2 - (x 1 - c 1) ^ 2) +
        2 * β * (x 0 - c 0) * (x 1 - c 1) = γ)).card ≤ 24) →
  (∀ a ∈ X, ∀ b ∈ X, a ≠ b →
    199 ≤ ((X.powersetCard 4).filter (fun Q =>
      a ∈ Q ∧ b ∈ Q ∧ HasDistinctCircumradii Q)).card ∧
    ∃ M : Finset (Finset ℝ²),
      ((∀ e ∈ M, e ⊆ (X.erase a).erase b ∧ e.card = 2 ∧
        HasDistinctCircumradii (insert a (insert b e))) ∧
        (M : Set (Finset ℝ²)).Pairwise Disjoint) ∧ M.card = 9) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R3.H2 := by
  intro count extend X size gp excess hull rich cap
  exact extend X size gp excess hull rich cap (count X size gp cap)

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R3_H2_R1
