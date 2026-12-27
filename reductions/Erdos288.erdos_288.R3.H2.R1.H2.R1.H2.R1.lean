import OMAReductions.R_Erdos288_erdos_288_R3_H2_R1_H2_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1_H2_R1

open OMA.E288R3H2D

def H1 : Prop :=
  ∀ a b c d : ℕ, a ≤ 300 → 1 ≤ a → 50 ≤ b → b < c → 2*b ≤ d →
    2*b < 3*(d-c) → d-c < b-a →
    (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹).den = (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹).den →
    ∃ z ∈ Finset.Icc c d, ∃ p : ℕ, p.Prime ∧ b < p ^ padicValNat p z

def H2 : Prop :=
  ∀ a b c d : ℕ, 300 < a → 1 ≤ a → 50 ≤ b → b < c → 2*b ≤ d →
    2*b < 3*(d-c) → d-c < b-a →
    (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹).den = (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹).den →
    ∃ z ∈ Finset.Icc c d, ∃ p : ℕ, p.Prime ∧ b < p ^ padicValNat p z

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 a b c d
  by_cases h : a ≤ 300
  · exact h1 a b c d h
  · exact h2 a b c d (Nat.lt_of_not_ge h)

end OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1_H2_R1
