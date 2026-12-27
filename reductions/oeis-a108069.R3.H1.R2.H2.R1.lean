import OMAReductions.R_oeis_a108069_R3_H1_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a108069_R3_H1_R2_H2_R1

def H1 : Prop :=
  ∀ n i₁ j₁ i₂ j₂ i₃ j₃ : ℕ, n ≤ 300 → Nat.factorial 21 ≤ n →
    1 ≤ i₁ → i₁ < i₂ → i₂ < i₃ → i₃ ≤ j₃ → j₃ < j₂ → j₂ < j₁ →
    Nat.factorial i₁ * Nat.factorial j₁ = n →
    Nat.factorial i₂ * Nat.factorial j₂ = n →
    Nat.factorial i₃ * Nat.factorial j₃ = n →
    False

def H2 : Prop :=
  ∀ n i₁ j₁ i₂ j₂ i₃ j₃ : ℕ, 300 < n → Nat.factorial 21 ≤ n →
    1 ≤ i₁ → i₁ < i₂ → i₂ < i₃ → i₃ ≤ j₃ → j₃ < j₂ → j₂ < j₁ →
    Nat.factorial i₁ * Nat.factorial j₁ = n →
    Nat.factorial i₂ * Nat.factorial j₂ = n →
    Nat.factorial i₃ * Nat.factorial j₃ = n →
    False

theorem main : H1 → H2 → OMA.R_oeis_a108069_R3_H1_R2.H2 := by
  intro h1 h2 n i₁ j₁ i₂ j₂ i₃ j₃
  by_cases h : n ≤ 300
  · exact h1 n i₁ j₁ i₂ j₂ i₃ j₃ h
  · exact h2 n i₁ j₁ i₂ j₂ i₃ j₃ (Nat.lt_of_not_ge h)

end OMA.R_oeis_a108069_R3_H1_R2_H2_R1
