import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R2_H2_R1
import Mathlib

open Finset

-- Reduction Erdos931.erdos_931.variants.exists_prime.R2.H2.R1.H1.R1
-- Split the Pell block step at k₂ = 3 versus k₂ >= 4.

namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ d : ℕ, 38 < d → ∀ k₂ ∈ Icc 3 d, k₂ = 3 →
    let S := insert 2 (∏ j ∈ Icc 0 k₂, (d - 1 + j)).primeFactors
    let M := ∏ p ∈ S, p
    ∀ D : ℕ, D ∈ M.divisors → ¬IsSquare (D : ℤ) →
      ∀ u v : ℕ, 2 ≤ u → 1 ≤ v → (u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2 = 1 →
        (2 * v).primeFactors ⊆ S →
        let n := (u - 3) / 2
        d < n →
        ∀ k₁ ∈ Icc k₂ d,
          (∏ i ∈ Icc 1 k₁, (n + i)).primeFactors =
            (∏ j ∈ Icc 1 k₂, (n + d + j)).primeFactors →
          ∃ p ∈ Icc n (n + d), p.Prime


def H2 : Prop :=
  ∀ d : ℕ, 38 < d → ∀ k₂ ∈ Icc 3 d, 4 ≤ k₂ →
    let S := insert 2 (∏ j ∈ Icc 0 k₂, (d - 1 + j)).primeFactors
    let M := ∏ p ∈ S, p
    ∀ D : ℕ, D ∈ M.divisors → ¬IsSquare (D : ℤ) →
      ∀ u v : ℕ, 2 ≤ u → 1 ≤ v → (u : ℤ) ^ 2 - (D : ℤ) * (v : ℤ) ^ 2 = 1 →
        (2 * v).primeFactors ⊆ S →
        let n := (u - 3) / 2
        d < n →
        ∀ k₁ ∈ Icc k₂ d,
          (∏ i ∈ Icc 1 k₁, (n + i)).primeFactors =
            (∏ j ∈ Icc 1 k₂, (n + d + j)).primeFactors →
          ∃ p ∈ Icc n (n + d), p.Prime


theorem main : H1 → H2 →
    OMA.R_Erdos931_erdos_931_variants_exists_prime_R2_H2_R1.H1 := by
  intro h1 h2 d hd k₂ hk₂
  by_cases h3 : k₂ = 3
  · exact h1 d hd k₂ hk₂ h3
  · have h4 : 4 ≤ k₂ := by
      have := (Finset.mem_Icc.mp hk₂).1
      omega
    exact h2 d hd k₂ hk₂ h4

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R2_H2_R1_H1_R1
