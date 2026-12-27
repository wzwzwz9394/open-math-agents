import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R2

/-!
Split H2 on adjacency of vertices 0 and 1 in C.
-/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R2_H2_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 7) →
    (∀ I : Finset (Fin 19), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 7 → j.val < 7 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 7 ≤ i.val → i.val < 11 → 7 ≤ j.val → j.val < 11 → ¬ C.Adj i j) →
    (∀ x ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, 1 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (C.Adj x)).card) →
    (∃ x ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∃ y ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∃ z ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, y ≠ z ∧ C.Adj x y ∧ C.Adj x z) →
    (∀ x ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∀ y ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∀ z ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, y ≠ z → C.Adj x y → C.Adj x z → (2 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (C.Adj x)).card ∨ 4 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (fun a => C.Adj y a ∨ C.Adj z a)).card) ∧ (3 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (C.Adj x)).card ∨ 3 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (fun a => C.Adj y a ∨ C.Adj z a)).card)) →
    (∃ v, C.degree v = 7) →
    (¬ ∃ B : Finset (Fin 19), B.card = 5 ∧ (∀ b ∈ B, 7 ≤ b.val) ∧ C.IsIndepSet (B : Set (Fin 19))) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j → (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 19), ¬ C.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 7) →
    (∀ I : Finset (Fin 19), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 7 → j.val < 7 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 7 ≤ i.val → i.val < 11 → 7 ≤ j.val → j.val < 11 → ¬ C.Adj i j) →
    (∀ x ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, 1 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (C.Adj x)).card) →
    (∃ x ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∃ y ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∃ z ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, y ≠ z ∧ C.Adj x y ∧ C.Adj x z) →
    (∀ x ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∀ y ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, ∀ z ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 7))ᶜ, y ≠ z → C.Adj x y → C.Adj x z → (2 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (C.Adj x)).card ∨ 4 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (fun a => C.Adj y a ∨ C.Adj z a)).card) ∧ (3 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (C.Adj x)).card ∨ 3 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 7)).filter (fun a => C.Adj y a ∨ C.Adj z a)).card)) →
    (∃ v, C.degree v = 7) →
    (¬ ∃ B : Finset (Fin 19), B.card = 5 ∧ (∀ b ∈ B, 7 ≤ b.val) ∧ C.IsIndepSet (B : Set (Fin 19))) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j → (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R2.H2 := by
  intro h1 h2 C
  by_cases h : C.Adj ⟨0, by omega⟩ ⟨1, by omega⟩
  · exact h1 C h
  · exact h2 C h

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R2_H2_R1
