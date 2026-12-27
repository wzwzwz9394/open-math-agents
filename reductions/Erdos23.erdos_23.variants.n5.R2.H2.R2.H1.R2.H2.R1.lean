import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H1_R2

/-!
Split H2 on adjacency of vertices 0 and 1 in H.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H1_R2_H2_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ H : SimpleGraph (Fin 22), H.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → H.CliqueFree 3 →
    ∃ c : Fin 22 → Bool,
      (∑ i : Fin 22, ∑ j : Fin 22,
        if i < j ∧ H.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 17

def H2 : Prop :=
  ∀ H : SimpleGraph (Fin 22), ¬ H.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → H.CliqueFree 3 →
    ∃ c : Fin 22 → Bool,
      (∑ i : Fin 22, ∑ j : Fin 22,
        if i < j ∧ H.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 17

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H1_R2.H2 := by
  intro h1 h2 H
  by_cases h : H.Adj ⟨0, by omega⟩ ⟨1, by omega⟩
  · exact h1 H h
  · exact h2 H h

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H1_R2_H2_R1
