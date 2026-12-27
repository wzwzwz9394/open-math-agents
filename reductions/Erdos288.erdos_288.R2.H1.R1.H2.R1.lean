import OMAReductions.R_Erdos288_erdos_288_R2_H1_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_Erdos288_erdos_288_R2_H1_R1_H2_R1

open OMA.R_Erdos288_erdos_288_R2.Bridge.Erdos288NL2

def H1 : Prop :=
  ∀ a b c d n : ℕ, a ≤ 300 → 1 ≤ a → a ≤ b → b < c → c ≤ d → b - a ≤ d - c →
    3 * (d - c + 1) ≤ d →
    (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹) +
      (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹) = (n : ℚ) → False

def H2 : Prop :=
  ∀ a b c d n : ℕ, 300 < a → 1 ≤ a → a ≤ b → b < c → c ≤ d → b - a ≤ d - c →
    3 * (d - c + 1) ≤ d →
    (∑ x ∈ Finset.Icc a b, (x : ℚ)⁻¹) +
      (∑ x ∈ Finset.Icc c d, (x : ℚ)⁻¹) = (n : ℚ) → False

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R2_H1_R1.H2 := by
  intro h1 h2 a b c d n
  by_cases h : a ≤ 300
  · exact h1 a b c d n h
  · exact h2 a b c d n (Nat.lt_of_not_ge h)

end OMA.R_Erdos288_erdos_288_R2_H1_R1_H2_R1
