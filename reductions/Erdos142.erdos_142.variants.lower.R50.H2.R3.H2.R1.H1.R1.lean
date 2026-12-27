import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R1

/-!
Split H1 at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R1_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ C : ℕ, 1 ≤ C ∧ ∀ q : ℕ,
    ∃ M : ℕ, (M : ℝ) ≤ exp (C * (2 + log (q + 1 : ℝ)) ^ C) ∧
      ∀ f : ℕ → Fin q, ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + (k - 1) * d ≤ M ∧
        ∀ i < k, f (a + i * d) = f a

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ C : ℕ, 1 ≤ C ∧ ∀ q : ℕ,
    ∃ M : ℕ, (M : ℝ) ≤ exp (C * (2 + log (q + 1 : ℝ)) ^ C) ∧
      ∀ f : ℕ → Fin q, ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + (k - 1) * d ≤ M ∧
        ∀ i < k, f (a + i * d) = f a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R1.H1 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 303
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R1_H1_R1
