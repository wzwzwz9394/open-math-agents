import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R4_H1_R1
import Mathlib

open Finset

-- Reduction Erdos931.erdos_931.variants.exists_prime.R4.H1.R1.H1.R1
-- Split the short-window step at block length k = 3 versus k >= 4.

namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R4_H1_R1_H1_R1

private def Base (k n m : ℕ) : Prop :=
  3 ≤ k ∧ n + k ≤ m ∧ m + k ≤ 2 * n ∧
  (∀ p : ℕ, p.Prime → k < p →
    ((p ∣ ∏ i ∈ Icc 1 k, (n + i)) ↔ (p ∣ ∏ j ∈ Icc 1 k, (m + j))))

def H1 : Prop := ∀ k n m : ℕ, Base k n m → k = 3 →
  ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p ≤ m

def H2 : Prop := ∀ k n m : ℕ, Base k n m → 4 ≤ k →
  ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p ≤ m

theorem main : H1 → H2 →
    OMA.R_Erdos931_erdos_931_variants_exists_prime_R4_H1_R1.H1 := by
  intro h1 h2 k n m hk hle hwin hsupp
  have hbase : Base k n m := ⟨hk, hle, hwin, hsupp⟩
  by_cases h3 : k = 3
  · exact h1 k n m hbase h3
  · have h4 : 4 ≤ k := by omega
    exact h2 k n m hbase h4

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R4_H1_R1_H1_R1
