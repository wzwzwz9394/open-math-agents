import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-!
Split H3 on adjacency of vertices 0 and 1 in C.
-/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 7) →
    (∀ I : Finset (Fin 21), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 21))) →
    (∀ i j : Fin 21, i.val < 6 → j.val < 6 → ¬ C.Adj i j) →
    (∀ i j : Fin 21, 6 ≤ i.val → i.val < 11 → 6 ≤ j.val → j.val < 11 → ¬ C.Adj i j) →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j →
      (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false → ¬ C.Adj (f i) (f j)

def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), ¬ C.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 7) →
    (∀ I : Finset (Fin 21), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 21))) →
    (∀ i j : Fin 21, i.val < 6 → j.val < 6 → ¬ C.Adj i j) →
    (∀ i j : Fin 21, 6 ≤ i.val → i.val < 11 → 6 ≤ j.val → j.val < 11 → ¬ C.Adj i j) →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j →
      (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 C
  by_cases h : C.Adj ⟨0, by omega⟩ ⟨1, by omega⟩
  · exact h1 C h
  · exact h2 C h

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
