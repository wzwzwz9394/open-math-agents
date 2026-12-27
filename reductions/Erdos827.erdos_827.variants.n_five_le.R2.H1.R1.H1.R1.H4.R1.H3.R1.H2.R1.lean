import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1_H3_R1
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3.R1.H2.R1 of step Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3.R1.H2
-- Credit: @cubeysoft

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1

open Erdos827 EuclideanGeometry Finset
open scoped Classical

/- Refine @El-Mallakh's saturated quartet case. H1 counts across all four
faces of Q. The local face bound gives 66 clean incidences. On a face with
n clean extensions the repeated-colour pair count and parity force at least
16n - 228 compatible ordered pairs. Without a rainbow five, each has a
collision involving both extensions in one triangle. H2 deletes the whole
block before counting replacement quartets. The cap gives at least 241
ordered edges on the 31 other points, and a matching of size six follows
by ruling out a sparse induced graph on at least 26 vertices. H3 asks for
a rainbow five with both conclusions on the same 144 ordered candidates.
An exterior pair can contribute for more than one face. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  ∀ (r : ℝ), ∀ Q ⊆ X, Q.card = 4 →
    (∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) →
    (¬ ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) →
    144 ≤ ∑ T ∈ Q.powersetCard 3,
      let Z := (X \ Q).filter (fun u => HasDistinctCircumradii (insert u T))
      ∑ u ∈ Z, (Z.filter fun v =>
        (v ≠ u ∧ ∀ B ∈ T.powersetCard 2, ∀ C ∈ T.powersetCard 2, ∀ t : ℝ,
          OnCircleOfRadius (insert u B) t → ¬ OnCircleOfRadius (insert v C) t) ∧
        (∃ A ⊆ insert u (insert v T), ∃ D ⊆ insert u (insert v T),
          A.card = 3 ∧ D.card = 3 ∧ A ≠ D ∧ u ∈ A ∧ v ∈ A ∧
          ∃ t : ℝ, OnCircleOfRadius A t ∧ OnCircleOfRadius D t)).card

def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∀ S ⊆ X, (∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧
        ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C) → S.card ≤ 24) →
  ∀ Q ⊆ X, Q.card = 4 → ∀ u ∈ X \ Q, ∀ v ∈ X \ Q, u ≠ v →
      121 ≤ (((X \ Q).powersetCard 4).filter fun W =>
        u ∈ W ∧ v ∈ W ∧ HasDistinctCircumradii W).card ∧
      ∃ M : Finset (Finset ℝ²),
        ((∀ e ∈ M, e ⊆ ((X \ Q).erase u).erase v ∧ e.card = 2 ∧
          HasDistinctCircumradii (insert u (insert v e))) ∧
          (M : Set (Finset ℝ²)).Pairwise Disjoint) ∧ M.card = 6

def H3 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let EX := ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)
  let Def' := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
  43252 + 19 * Def' ≤ EX →
  (∀ S ⊆ X, (∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧
        ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C) → S.card ≤ 24) →
  23310 + 21 * Def' ≤ EX →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 222 + Def' →
  ∀ (r : ℝ), ∀ Q ⊆ X, Q.card = 4 →
    (∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) →
    (∀ B ∈ Q.powersetCard 2, ∀ z ∈ X \ Q, ¬OnCircleOfRadius (insert z B) r) →
    396 ≤ (((X \ Q).powersetCard 2).filter (fun P => ∀ b ∈ Q, ¬OnCircleOfRadius (insert b P) r)).card →
    (144 ≤ ∑ T ∈ Q.powersetCard 3,
      let Z := (X \ Q).filter (fun u => HasDistinctCircumradii (insert u T))
      ∑ u ∈ Z, (Z.filter fun v =>
        (v ≠ u ∧ ∀ B ∈ T.powersetCard 2, ∀ C ∈ T.powersetCard 2, ∀ t : ℝ,
          OnCircleOfRadius (insert u B) t → ¬ OnCircleOfRadius (insert v C) t) ∧
        (∃ A ⊆ insert u (insert v T), ∃ D ⊆ insert u (insert v T),
          A.card = 3 ∧ D.card = 3 ∧ A ≠ D ∧ u ∈ A ∧ v ∈ A ∧
          ∃ t : ℝ, OnCircleOfRadius A t ∧ OnCircleOfRadius D t) ∧
        (121 ≤ (((X \ Q).powersetCard 4).filter fun W =>
            u ∈ W ∧ v ∈ W ∧ HasDistinctCircumradii W).card ∧
          ∃ M : Finset (Finset ℝ²),
            ((∀ e ∈ M, e ⊆ ((X \ Q).erase u).erase v ∧ e.card = 2 ∧
              HasDistinctCircumradii (insert u (insert v e))) ∧
              (M : Set (Finset ℝ²)).Pairwise Disjoint) ∧ M.card = 6)).card) →
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → H3 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro count replace finish X size gp EX D high cap low hull r Q sub four faces sat free
  by_contra no
  apply no
  apply finish X size gp high cap low hull r Q sub four faces sat free
  refine (count X size gp r Q sub four faces no).trans ?_
  apply sum_le_sum
  intro T _
  apply sum_le_sum
  intro u hu
  apply card_le_card
  intro v hv
  obtain ⟨hv, comp, obs⟩ := mem_filter.mp hv
  have many := replace X size gp cap Q sub four u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 comp.1.symm
  exact mem_filter.mpr ⟨hv,comp,obs,many⟩

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
