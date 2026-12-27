import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H4.R1.H4.R1 of step Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H2.R1.H4.R1.H4
-- Credit: @cubeysoft

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1_H4_R1

open Erdos827 EuclideanGeometry Finset
open scoped Classical

/- Refine @LRC07's fan case. Fix any pair u,v. H1 counts ordered
completions to a quartet with all four radii distinct. The conic cap
bounds direction classes by 14, so their squared sizes sum to at most
441. Removing at most 5 * 35 exceptional pairs leaves 609 completions.
H2 uses the incidence estimate 16n - 228 on the n clean extensions of
each triple {u,v,x}. Summing over x gives 16 * 609 - 35 * 228 = 1764
ordered witnesses. Their seven triangles missing y or z have distinct
radii. In a counterexample a collision must use a triangle containing
both y and z. H3 retains this constraint simultaneously for every pair,
including those marked by the fan hypotheses. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∀ S ⊆ X, (∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧
        ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C) → S.card ≤ 16) →
  ∀ u ∈ X, ∀ v ∈ X, u ≠ v →
    609 ≤ ∑ x ∈ ((X.erase u).erase v),
      ((X \ ({u,v,x} : Finset ℝ²)).filter
        (fun y => HasDistinctCircumradii (insert y ({u,v,x} : Finset ℝ²)))).card

def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  ∀ u ∈ X, ∀ v ∈ X, u ≠ v →
    (609 ≤ ∑ x ∈ ((X.erase u).erase v),
      ((X \ ({u,v,x} : Finset ℝ²)).filter
        (fun y => HasDistinctCircumradii (insert y ({u,v,x} : Finset ℝ²)))).card) →
    (¬ ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) →
    1764 ≤ ∑ x ∈ ((X.erase u).erase v),
      let T : Finset ℝ² := {u,v,x}
      let Z := (X \ T).filter fun y => HasDistinctCircumradii (insert y T)
      ∑ y ∈ Z, (Z.filter fun z =>
        (z ≠ y ∧ ∀ B ∈ T.powersetCard 2, ∀ C ∈ T.powersetCard 2, ∀ t : ℝ,
          OnCircleOfRadius (insert y B) t → ¬ OnCircleOfRadius (insert z C) t) ∧
        (∃ U ⊆ insert y (insert z T), ∃ V ⊆ insert y (insert z T),
          U.card = 3 ∧ V.card = 3 ∧ U ≠ V ∧ y ∈ U ∧ z ∈ U ∧
          ∃ t : ℝ, OnCircleOfRadius U t ∧ OnCircleOfRadius V t)).card

def H3 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let R := OnCircleOfRadius
  let P := X.powersetCard 3
  let e (T U : Finset ℝ²) := ∃ r, R T r ∧ R U r
  let b (S : Finset (Finset ℝ²)) := ((S ×ˢ S).filter fun x => x.2 ≠ x.1 ∧ e x.1 x.2).card
  let d := ∑ B ∈ X.powersetCard 2, (34 - b (P.filter (B ⊆ ·)))
  let m (a : ℝ²) (T : Finset ℝ²) := (P.filter fun U => a ∈ U ∧ e T U).card
  let k := 19*d + 2*((X.powersetCard 4).filter fun Q => 4 ≤ b (Q.powersetCard 3)).card
  301698+k ≤ ∑ a ∈ X, ∑ T ∈ P.filter (a ∈ ·), (m a T-1) →
  (∃ a ∈ X, ∃ T ∈ P.filter (a ∈ ·), 14 ≤ m a T ∧ 325008+k ≤ 23310*m a T) →
  (∀ S ⊆ X, (∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧
    ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C) → S.card ≤ 16) →
  38*(X.filter fun x => x ∉ convexHull ℝ (↑(X.erase x) : Set ℝ²)).card ≤ 222+d →
  ∀ a ∈ X, let L := (X.erase a).powersetCard 2
  let F (r : ℝ) := L.filter fun B => R (insert a B) r
  ∀ s, 13 ≤ (F s).card → ∀ D ∈ L, ∀ C : Finset ℝ, C.card = 3 →
  (∀ r ∈ C, 9 ≤ (F r).card ∧ D ⊆ (F r).biUnion id) →
  ∀ t ∈ C, R (insert a D) t →
  (∀ r ∈ insert s C, ¬ ∃ Q ⊆ X, Q.card = 4 ∧ a ∈ Q ∧ ∀ T ∈ Q.powersetCard 3, R T r) →
  (∃ M ⊆ F s, (M : Set (Finset ℝ²)).PairwiseDisjoint id ∧ 6 ≤ M.card ∧ 4 ≤ (M.filter (Disjoint D)).card) →
  (∃ r ∈ C, r ≠ t ∧ r ≠ s ∧ ∃ M ⊆ F r, (M : Set (Finset ℝ²)).PairwiseDisjoint id ∧ 4 ≤ M.card) →
  (∀ u ∈ X, ∀ v ∈ X, u ≠ v →
    1764 ≤ ∑ x ∈ (X.erase u).erase v,
    let T : Finset ℝ² := {u,v,x}
    let Z := (X \ T).filter fun y => HasDistinctCircumradii (insert y T)
    ∑ y ∈ Z, (Z.filter fun z =>
      (z ≠ y ∧ ∀ B ∈ T.powersetCard 2, ∀ C ∈ T.powersetCard 2, ∀ r, R (insert y B) r → ¬ R (insert z C) r) ∧
      (∃ U ⊆ insert y (insert z T), ∃ V ⊆ insert y (insert z T),
        U.card = 3 ∧ V.card = 3 ∧ U ≠ V ∧ y ∈ U ∧ z ∈ U ∧ e U V)).card) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → H3 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1.H4 := by
  intro rows count finish X size gp Def' mult N M high heavy cap hull a ha F s hs D hd C hc cover
    r₀ hr₀ base free matching other
  by_contra no
  apply no
  rw [Nat.add_assoc 301698] at high
  simp only [Nat.add_assoc 325008] at heavy
  apply finish X size gp high heavy cap hull a ha s hs D hd C hc cover r₀ hr₀ base free matching other
  intro u hu v hv uv
  exact count X size gp u hu v hv uv (rows X size gp cap u hu v hv uv) no

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1_H4_R1
