import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R3_H2_R1

/-!
Split H1 on adjacency of vertices 0 and 1 in G.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R3_H2_R1_H1_R1

open Finset
open scoped BigOperators
open SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → G.CliqueFree 3 →
    ∀ S : Finset (Fin 25), S.card=23 →
      (¬ ∃ g : (Fin 25) → Fin 5,
        ∀ u v, u∈S → v∈S → G.Adj u v →
          g u+1=g v ∨ g v+1=g u) →
      ∃ b : (Fin 25) → Bool, (fun (S : Finset (Fin 25)) (f : Fin 25 → Bool) => ∑ i ∈ S, ∑ j ∈ S, if f i=f j then (if G.Adj i j then (1:ℕ) else 0) else 0) S b≤38

def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 25), ¬ G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → G.CliqueFree 3 →
    ∀ S : Finset (Fin 25), S.card=23 →
      (¬ ∃ g : (Fin 25) → Fin 5,
        ∀ u v, u∈S → v∈S → G.Adj u v →
          g u+1=g v ∨ g v+1=g u) →
      ∃ b : (Fin 25) → Bool, (fun (S : Finset (Fin 25)) (f : Fin 25 → Bool) => ∑ i ∈ S, ∑ j ∈ S, if f i=f j then (if G.Adj i j then (1:ℕ) else 0) else 0) S b≤38

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R3_H2_R1.H1 := by
  intro h1 h2 G
  by_cases h : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩
  · exact h1 G h
  · exact h2 G h

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R3_H2_R1_H1_R1
