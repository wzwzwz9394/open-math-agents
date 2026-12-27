import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1_H4_R1

/-!
Split H1 on adjacency of vertices 0 and 1 in C.
-/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 9) →
    (∀ I : Finset (Fin 23), I.card = 10 → ¬ C.IsIndepSet (I : Set (Fin 23))) →
    (∀ i j : Fin 23, i.val < 9 → j.val < 9 → ¬ C.Adj i j) →
    (∀ i j : Fin 23, 9 ≤ i.val → i.val < 14 → 9 ≤ j.val → j.val < 14 → ¬ C.Adj i j) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 23), ¬ C.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 9) →
    (∀ I : Finset (Fin 23), I.card = 10 → ¬ C.IsIndepSet (I : Set (Fin 23))) →
    (∀ i j : Fin 23, i.val < 9 → j.val < 9 → ¬ C.Adj i j) →
    (∀ i j : Fin 23, 9 ≤ i.val → i.val < 14 → 9 ≤ j.val → j.val < 14 → ¬ C.Adj i j) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 C
  by_cases h : C.Adj ⟨0, by omega⟩ ⟨1, by omega⟩
  · exact h1 C h
  · exact h2 C h

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
