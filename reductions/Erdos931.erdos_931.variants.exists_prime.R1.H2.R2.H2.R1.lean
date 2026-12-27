import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R2
import Mathlib

open Finset

-- Reduction Erdos931.erdos_931.variants.exists_prime.R1.H2.R2.H2.R1
-- Split the block-mismatch contradiction at block length k2 = 3 versus k2 >= 4.

namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R2_H2_R1

private def Base (k₁ k₂ n₁ n₂ : ℕ) : Prop :=
  k₂ ≤ k₁ ∧ 3 ≤ k₂ ∧ n₁ + k₁ ≤ n₂ ∧ n₂ + k₂ ≤ 10000000000 ∧
  (∀ q : ℕ, n₁ ≤ q → q ≤ n₂ + k₂ → ¬ q.Prime) ∧
  (∀ q ∈ (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors,
    q ≤ n₂ + k₂ - n₁ - 1)

def H1 : Prop := ∀ k₁ k₂ n₁ n₂ : ℕ, Base k₁ k₂ n₁ n₂ → k₂ = 3 →
  (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors ≠
    (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors

def H2 : Prop := ∀ k₁ k₂ n₁ n₂ : ℕ, Base k₁ k₂ n₁ n₂ → 4 ≤ k₂ →
  (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors ≠
    (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors

theorem main : H1 → H2 →
    OMA.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R2.H2 := by
  intro h1 h2 k₁ k₂ n₁ n₂ hk hk3 hsep hbound hnp hsmall
  have hbase : Base k₁ k₂ n₁ n₂ :=
    ⟨hk, hk3, hsep, hbound, hnp, hsmall⟩
  by_cases h3 : k₂ = 3
  · exact h1 k₁ k₂ n₁ n₂ hbase h3
  · have h4 : 4 ≤ k₂ := by omega
    exact h2 k₁ k₂ n₁ n₂ hbase h4

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R2_H2_R1
