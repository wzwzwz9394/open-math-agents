import OMAReductions.R_Erdos626_erdos_626_variants_h_even_conjecture_R1_H2_R1_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R1_H2_R1_H2_R1_H2_R1

open Filter
open SimpleGraph Erdos626

def H1 : Prop :=
  ∀ m : ℕ, Even m → m ≤ 300 → 8 ≤ m → ∀ d > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∃ v ≤ 2 ^ k, ∃ G : SimpleGraph (Fin v), ∃ c : ℕ,
      (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c ∧
      ((2 : ℝ) ^ k) ^ (2 / ((m : ℝ) + 2) - d) ≤ (c : ℝ)

def H2 : Prop :=
  ∀ m : ℕ, Even m → 300 < m → 8 ≤ m → ∀ d > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∃ v ≤ 2 ^ k, ∃ G : SimpleGraph (Fin v), ∃ c : ℕ,
      (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c ∧
      ((2 : ℝ) ^ k) ^ (2 / ((m : ℝ) + 2) - d) ≤ (c : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hg
  by_cases h : m ≤ 300
  · exact h1 m hg h
  · exact h2 m hg (Nat.lt_of_not_ge h)

end OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R1_H2_R1_H2_R1_H2_R1
