import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1_H1_R1

/-!
Split H2 on adjacency of vertices 0 and 1 in G.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1_H1_R1_H2_R1

open Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → G.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v) →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    597 ≤ (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) →
    150 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) →
    (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 199 →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 25), ¬ G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → G.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v) →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    597 ≤ (∑ x, ∑ u, ∑ v, ∑ w, ∑ z, if G.Adj x w ∧ G.Adj w u ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj z x then 1 else 0 : ℕ) →
    150 ≤ (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) →
    (∑ u, ∑ v, if G.Adj u v then 1 else 0 : ℕ) ≤ 199 →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 G
  by_cases h : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩
  · exact h1 G h
  · exact h2 G h

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R1_H1_R1_H2_R1
