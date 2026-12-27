import OMAReductions.R_Erdos288_erdos_288_R3_H2_R1_H2_R1

/-!
Split H3 at a = 300.
-/

namespace OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1_H3_R1

open OMA.E288R3H2D

def H1 : Prop :=
  ∀ a b c d : ℕ, a ≤ 300 → 1 ≤ a → 50 ≤ b → 3*a ≤ 2*b+1 → b < c → c ≤ d →
    2*b ≤ d → 3*(d-c) ≤ 2*b → d-c < b-a →
    c ≤ (d-c+1) * (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹).den →
    (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹).den = (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹).den →
    (∃ p : ℕ, p.Prime ∧ 2*b < 3*p ∧ p ≤ b ∧ p*(p-1) ≤ d) →
    (∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) →
    ∃ p : ℕ, p.Prime ∧ a ≤ p ∧ p ≤ b ∧ b < 2*p ∧ d-c < p ∧
      ∀ y ∈ Finset.Icc c d, ¬ p^2 ∣ p+y

def H2 : Prop :=
  ∀ a b c d : ℕ, 300 < a → 1 ≤ a → 50 ≤ b → 3*a ≤ 2*b+1 → b < c → c ≤ d →
    2*b ≤ d → 3*(d-c) ≤ 2*b → d-c < b-a →
    c ≤ (d-c+1) * (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹).den →
    (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹).den = (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹).den →
    (∃ p : ℕ, p.Prime ∧ 2*b < 3*p ∧ p ≤ b ∧ p*(p-1) ≤ d) →
    (∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) →
    ∃ p : ℕ, p.Prime ∧ a ≤ p ∧ p ≤ b ∧ b < 2*p ∧ d-c < p ∧
      ∀ y ∈ Finset.Icc c d, ¬ p^2 ∣ p+y

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H3 := by
  intro h1 h2 a b c d
  by_cases h : a ≤ 300
  · exact h1 a b c d h
  · exact h2 a b c d (Nat.lt_of_not_ge h)

end OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1_H3_R1
