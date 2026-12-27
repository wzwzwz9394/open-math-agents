import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R2

/-!
Split H1 at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R2_H1_R1

open Real Finset

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ B : ℕ, ∀ (M q : ℕ) (S : Finset ℕ),
    S ⊆ Icc 1 M → M ≤ q * S.card →
    B * (2 + log (q + 1 : ℝ)) ^ B < log (M : ℝ) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ B : ℕ, ∀ (M q : ℕ) (S : Finset ℕ),
    S ⊆ Icc 1 M → M ≤ q * S.card →
    B * (2 + log (q + 1 : ℝ)) ^ B < log (M : ℝ) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R2.H1 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 303
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R2_H1_R1
