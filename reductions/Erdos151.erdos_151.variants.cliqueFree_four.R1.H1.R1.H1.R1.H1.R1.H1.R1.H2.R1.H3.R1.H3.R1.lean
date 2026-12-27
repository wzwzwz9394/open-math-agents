import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-!
Split H3 on adjacency of vertices 0 and 1 in G.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 28), G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → G.CliqueFree 3 →
    (∀ v : Fin 28, 6 ≤ (univ.filter (G.Adj v)).card ∧ (univ.filter (G.Adj v)).card ≤ 7) →
    12 ≤ (univ.filter (fun v : Fin 28 => (univ.filter (G.Adj v)).card = 7)).card →
    Even (univ.filter (fun v : Fin 28 => (univ.filter (G.Adj v)).card = 7)).card →
    ∃ s, G.IsNIndepSet 8 s

def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 28), ¬ G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → G.CliqueFree 3 →
    (∀ v : Fin 28, 6 ≤ (univ.filter (G.Adj v)).card ∧ (univ.filter (G.Adj v)).card ≤ 7) →
    12 ≤ (univ.filter (fun v : Fin 28 => (univ.filter (G.Adj v)).card = 7)).card →
    Even (univ.filter (fun v : Fin 28 => (univ.filter (G.Adj v)).card = 7)).card →
    ∃ s, G.IsNIndepSet 8 s

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 G
  by_cases h : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩
  · exact h1 G h
  · exact h2 G h

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
