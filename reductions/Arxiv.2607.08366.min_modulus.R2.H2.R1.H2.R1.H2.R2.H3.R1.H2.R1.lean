import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1

/-!
Split H2 at g = 300.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (g : ℕ), g ≤ 300 → ∀ (b : (ZMod 420)), ((g = 5 ∧ b ∈ ({12,26,54,68,82,124} : Finset (ZMod 420))) ∨
  (g = 15 ∧ b ∈ ({8,22,36,78} : Finset (ZMod 420)))) →
    ∀ A : Finset (ZMod 420), A.card = 9 → ({0,(g : (ZMod 420)),b} : Finset (ZMod 420)) ⊆ A →
    (∀ x ∈ A, ∀ y ∈ A, (y-x).val.gcd 140 ≠ 1) →
    ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a, S ≠ T ∧
      (∑ x ∈ S, (x-a)) = ∑ x ∈ T, (x-a)

def H2 : Prop :=
  ∀ (g : ℕ), 300 < g → ∀ (b : (ZMod 420)), ((g = 5 ∧ b ∈ ({12,26,54,68,82,124} : Finset (ZMod 420))) ∨
  (g = 15 ∧ b ∈ ({8,22,36,78} : Finset (ZMod 420)))) →
    ∀ A : Finset (ZMod 420), A.card = 9 → ({0,(g : (ZMod 420)),b} : Finset (ZMod 420)) ⊆ A →
    (∀ x ∈ A, ∀ y ∈ A, (y-x).val.gcd 140 ≠ 1) →
    ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a, S ≠ T ∧
      (∑ x ∈ S, (x-a)) = ∑ x ∈ T, (x-a)

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 g
  by_cases h : g ≤ 300
  · exact h1 g h
  · exact h2 g (Nat.lt_of_not_ge h)

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1
