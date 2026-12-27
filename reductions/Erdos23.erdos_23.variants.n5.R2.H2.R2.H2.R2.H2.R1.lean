import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R2

/-!
Split H2 on adjacency of vertices 0 and 1 in K.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R2_H2_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ K : SimpleGraph (Fin 23), K.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → K.CliqueFree 3 →
    (∃ v : Fin 23, (Finset.univ.filter fun u => K.Adj v u).card ≤ 7) →
    ∃ c : Fin 23 → Bool,
      (∑ i : Fin 23, ∑ j : Fin 23,
        if i < j ∧ K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 19

def H2 : Prop :=
  ∀ K : SimpleGraph (Fin 23), ¬ K.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → K.CliqueFree 3 →
    (∃ v : Fin 23, (Finset.univ.filter fun u => K.Adj v u).card ≤ 7) →
    ∃ c : Fin 23 → Bool,
      (∑ i : Fin 23, ∑ j : Fin 23,
        if i < j ∧ K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 19

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R2.H2 := by
  intro h1 h2 K
  by_cases h : K.Adj ⟨0, by omega⟩ ⟨1, by omega⟩
  · exact h1 K h
  · exact h2 K h

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R2_H2_R1
