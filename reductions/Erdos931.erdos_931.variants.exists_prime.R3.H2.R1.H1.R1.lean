import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R3_H2_R1
import Mathlib

open Finset

-- Reduction Erdos931.erdos_931.variants.exists_prime.R3.H2.R1.H1.R1
-- Split the near large-n window step at k₂ = 3 versus k₂ ≥ 4.

namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R3_H2_R1_H1_R1

private def Base (k₁ k₂ n₁ n₂ : ℕ) : Prop :=
  3 ≤ k₂ ∧ k₂ ≤ k₁ ∧ k₁ < n₁ ∧ 100000 ≤ n₁ ∧
  n₁ + k₁ ≤ n₂ ∧ n₂ < 2 * n₁ ∧
  (∀ i ∈ Icc 1 k₁, ∀ p : ℕ, p.Prime → p ∣ n₁ + i → p < n₁) ∧
  (∀ j ∈ Icc 1 k₂, ∀ p : ℕ, p.Prime → p ∣ n₂ + j → p < n₁) ∧
  n₂ + k₂ ≤ 2 * n₁ ∧
  (∀ i ∈ Icc 1 k₁, ∀ p : ℕ, p.Prime → p ∣ n₁ + i →
    ∃ j ∈ Icc 1 k₂, p ∣ (n₂ + j) - (n₁ + i) ∧ p + i ≤ n₂ - n₁ + k₂)

def H1 : Prop := ∀ k₁ k₂ n₁ n₂ : ℕ, Base k₁ k₂ n₁ n₂ → k₂ = 3 →
  (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors ≠
    (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors

def H2 : Prop := ∀ k₁ k₂ n₁ n₂ : ℕ, Base k₁ k₂ n₁ n₂ → 4 ≤ k₂ →
  (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors ≠
    (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_variants_exists_prime_R3_H2_R1.H1 := by
  intro h1 h2 k₁ k₂ n₁ n₂ hk₂ hk21 hk1n hn100 hsep hlt hb1 hb2 hcut hhits
  have hbase : Base k₁ k₂ n₁ n₂ :=
    ⟨hk₂, hk21, hk1n, hn100, hsep, hlt, hb1, hb2, hcut, hhits⟩
  by_cases h3 : k₂ = 3
  · exact h1 k₁ k₂ n₁ n₂ hbase h3
  · have h4 : 4 ≤ k₂ := by omega
    exact h2 k₁ k₂ n₁ n₂ hbase h4

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R3_H2_R1_H1_R1
