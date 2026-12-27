import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of Birkhoff's 5-ring theorem (`arxiv-1809.05975.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`).

* `H1` (structure): in a 5-connected edge-maximal graph with no `K_5` and no `K_(3,3)` minor, a
  5-vertex separator carries a 5-cycle. In planar words: a minimal separator of a triangulation
  is a cycle.
* `H2` (coloring): a smallest graph that is not 4-colorable has no separating 5-cycle with at
  least two vertices on each side. This is the contraction and Kempe chain part of
  Birkhoff's proof.
-/

namespace OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph

/-- A 5-vertex separator of a 5-connected edge-maximal graph carries a 5-cycle. -/
def H1 : Prop :=
  let admissible : {V : Type} → SimpleGraph V → Prop := fun {V} G =>
    (¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5) ∧
    ¬ (∃ (A B : Fin 3 → Set V),
      (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
      (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, Disjoint (A i) (B j)) ∧
      (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v))
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Maximal admissible G →
    (∀ S : Finset V, S.card ≤ 4 → (G.induce (S : Set V)ᶜ).Preconnected) →
    ∀ (S : Finset V) (A B : Set V), S.card = 5 → A.Nonempty → B.Nonempty → Disjoint A B →
      (∀ v, v ∉ S ↔ v ∈ A ∨ v ∈ B) → (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
      ∃ v : Fin 5 → V, Function.Injective v ∧ (∀ u, u ∈ S ↔ ∃ i, v i = u) ∧
        ∀ i, G.Adj (v i) (v (i + 1))

/-- A smallest graph that is not 4-colorable has no nontrivial separating 5-cycle. -/
def H2 : Prop :=
  let admissible : {V : Type} → SimpleGraph V → Prop := fun {V} G =>
    (¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5) ∧
    ¬ (∃ (A B : Fin 3 → Set V),
      (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
      (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, Disjoint (A i) (B j)) ∧
      (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v))
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    admissible G →
    (∀ (W : Type) [Fintype W] (F : SimpleGraph W),
      Fintype.card W < Fintype.card V → admissible F → F.Colorable 4) →
    ¬ G.Colorable 4 →
    (∀ S : Finset V, S.card ≤ 4 → (G.induce (S : Set V)ᶜ).Preconnected) →
    ∀ (v : Fin 5 → V) (A B : Set V), Function.Injective v → (∀ i, G.Adj (v i) (v (i + 1))) →
      A.Nontrivial → B.Nontrivial → Disjoint A B →
      (∀ u, u ∉ Set.range v ↔ u ∈ A ∨ u ∈ B) → ¬ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

theorem main : H1 → H2 → OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro ring col
  dsimp only [OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1]
  rintro V _ G _ hmax hsmall hnc h5 _ ⟨S, A, B, hS, hA, hB, hd, hcov, hno⟩
  obtain ⟨v, inj, hv, hr⟩ := ring V G hmax h5 S A B hS hA.nonempty hB.nonempty hd hcov hno
  exact col V G hmax.prop hsmall hnc h5 v A B inj hr hA hB hd
    (fun u => (not_congr (hv u)).symm.trans (hcov u)) hno

end OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
