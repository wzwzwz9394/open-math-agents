import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R1_H1_R1

/-!
Split H3 on adjacency of vertices 0 and 1 in T.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R1_H1_R1_H3_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ T : SimpleGraph (Fin 23), T.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → Maximal (fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) T →
  (∀ u, 3 ≤ T.degree u ∧ T.degree u ≤ 12) →
  (∃ v, T.degree v ≤ 7) →
  (∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) → I.card ≤ 13) →
  89 ≤ (∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) →
  (∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) ≤ 106 →
  (¬ ∃ φ : Fin 23 → Fin 5, ∀ i j : Fin 23, T.Adj i j → φ i + 1 = φ j ∨ φ j + 1 = φ i) →
  ∃ c : Fin 23 → Bool, (∑ i, ∑ j, if i < j ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 19

def H2 : Prop :=
  ∀ T : SimpleGraph (Fin 23), ¬ T.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → Maximal (fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) T →
  (∀ u, 3 ≤ T.degree u ∧ T.degree u ≤ 12) →
  (∃ v, T.degree v ≤ 7) →
  (∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) → I.card ≤ 13) →
  89 ≤ (∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) →
  (∑ i : Fin 23, ∑ j : Fin 23, if i < j ∧ T.Adj i j then (1 : ℕ) else 0) ≤ 106 →
  (¬ ∃ φ : Fin 23 → Fin 5, ∀ i j : Fin 23, T.Adj i j → φ i + 1 = φ j ∨ φ j + 1 = φ i) →
  ∃ c : Fin 23 → Bool, (∑ i, ∑ j, if i < j ∧ T.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 19

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R1_H1_R1.H3 := by
  intro h1 h2 T
  by_cases h : T.Adj ⟨0, by omega⟩ ⟨1, by omega⟩
  · exact h1 T h
  · exact h2 T h

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R1_H1_R1_H3_R1
