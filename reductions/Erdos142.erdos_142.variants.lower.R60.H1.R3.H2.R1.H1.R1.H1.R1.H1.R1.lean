import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1_H1_R1_H1_R1

/-!
Split H1 at m = 302.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1_H1_R1_H1_R1_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 302 → ∀ K : ℕ, 0 < K →
    ∀ᶠ N : ℕ in atTop, ∀ B : Finset (Fin m → ℕ),
      (∀ b ∈ B, ∀ j, b j < N) →
      (N : ℝ) ^ m < K * B.card * log (N : ℝ) ^ 8 →
      ∃ a ∈ B, ∃ z : ℤ, z ≠ 0 ∧ ∀ j : Fin m, ∃ b ∈ B,
        ∀ i, (b i : ℤ) = a i + (if i = j then z else 0)

def H2 : Prop :=
  ∀ m : ℕ, 302 < m → ∀ K : ℕ, 0 < K →
    ∀ᶠ N : ℕ in atTop, ∀ B : Finset (Fin m → ℕ),
      (∀ b ∈ B, ∀ j, b j < N) →
      (N : ℝ) ^ m < K * B.card * log (N : ℝ) ^ 8 →
      ∃ a ∈ B, ∃ z : ℤ, z ≠ 0 ∧ ∀ j : Fin m, ∃ b ∈ B,
        ∀ i, (b i : ℤ) = a i + (if i = j then z else 0)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 302
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1_H1_R1_H1_R1_H1_R1
