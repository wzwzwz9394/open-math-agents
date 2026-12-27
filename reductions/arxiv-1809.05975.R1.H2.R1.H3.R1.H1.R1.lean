import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1

open SimpleGraph OMA.S_arxiv_1809_05975

/-- The apex conclusion for a counterexample with the degree
and separator constraints of a minor-minimal counterexample. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ HasCompleteMinor G 6 → ¬ G.Colorable 5 →
    (∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → (∃ B : W → Set V,
        (∀ w, (B w).Nonempty ∧ (G.induce (B w)).Connected) ∧
        (∀ u v, u ≠ v → Disjoint (B u) (B v)) ∧
        (∀ u v, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y)) → H.Colorable 5) →
    (∀ v, 6 ≤ G.degree v) →
    (∀ (v : V) (A : Finset (G.neighborSet v)), A.Nonempty →
      (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x.val y.val) → A.card + 4 ≤ G.degree v) →
    (∀ (A B : Set V), A ∪ B = Set.univ → (A \ B).Nonempty → (B \ A).Nonempty →
      G.IsClique (A ∩ B) → (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b) → False) →
    (∀ (A B : Set V), A ∪ B = Set.univ → (A \ B).Nonempty → (B \ A).Nonempty →
      (A ∩ B).ncard ≤ 3 → (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b) → False) →
    ∃ v : V, let D := G.induce {u | u ≠ v}
      ¬ HasCompleteMinor D 5 ∧
      ¬ (∃ B : Fin 3 ⊕ Fin 3 → Set ↥{u : V | u ≠ v},
        (∀ w, (B w).Nonempty ∧ (D.induce (B w)).Connected) ∧
        (∀ u w, u ≠ w → Disjoint (B u) (B w)) ∧
        (∀ i j : Fin 3, ∃ x ∈ B (Sum.inl i), ∃ y ∈ B (Sum.inr j), D.Adj x y))

/-- Minimum degree and the size bound on stable sets in each neighborhood. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ HasCompleteMinor G 6 → ¬ G.Colorable 5 →
    (∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → (∃ B : W → Set V,
        (∀ w, (B w).Nonempty ∧ (G.induce (B w)).Connected) ∧
        (∀ u v, u ≠ v → Disjoint (B u) (B v)) ∧
        (∀ u v, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y)) → H.Colorable 5) →
    (∀ v, 6 ≤ G.degree v) ∧
    (∀ (v : V) (A : Finset (G.neighborSet v)), A.Nonempty →
      (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x.val y.val) → A.card + 4 ≤ G.degree v)

/-- A counterexample has no clique separator and no separator of at most three vertices. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ G.Colorable 5 →
    (∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → (∃ B : W → Set V,
        (∀ w, (B w).Nonempty ∧ (G.induce (B w)).Connected) ∧
        (∀ u v, u ≠ v → Disjoint (B u) (B v)) ∧
        (∀ u v, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y)) → H.Colorable 5) →
    (∀ (A B : Set V), A ∪ B = Set.univ → (A \ B).Nonempty → (B \ A).Nonempty →
      G.IsClique (A ∩ B) → (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b) → False) ∧
    (∀ (A B : Set V), A ∪ B = Set.univ → (A \ B).Nonempty → (B \ A).Nonempty →
      (A ∩ B).ncard ≤ 3 → (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b) → False)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1809_05975_R1_H2_R1_H3_R1.H1 := by
  intro apex degree cut V _ G hfree hbad small
  classical
  obtain ⟨hc, hs⟩ := cut V G hbad small
  obtain ⟨hdeg, hstable⟩ := degree V G hfree hbad small
  exact apex V G hfree hbad small hdeg hstable hc hs

end OMA.R_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1
