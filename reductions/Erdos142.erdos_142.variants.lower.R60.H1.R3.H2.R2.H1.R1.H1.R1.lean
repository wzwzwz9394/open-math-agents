import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R2_H1_R1

/-!
Split H1 at m = 302.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R2_H1_R1_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 302 → ∀ C : ℕ, 0 < C →
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset (Fin m → ℕ),
      (∀ a ∈ A, ∀ j, a j < N) →
      (N : ℝ) ^ m < C * A.card * log (N : ℝ) ^ 4 →
      ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧
        ∀ j : Fin m, Function.update a j (a j + d) ∈ A

def H2 : Prop :=
  ∀ m : ℕ, 302 < m → ∀ C : ℕ, 0 < C →
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset (Fin m → ℕ),
      (∀ a ∈ A, ∀ j, a j < N) →
      (N : ℝ) ^ m < C * A.card * log (N : ℝ) ^ 4 →
      ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧
        ∀ j : Fin m, Function.update a j (a j + d) ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R2_H1_R1.H1 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 302
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R2_H1_R1_H1_R1
