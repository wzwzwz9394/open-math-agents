import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R1
import Mathlib

open Finset

-- Reduction Erdos931.erdos_931.variants.exists_prime.R1.H2.R1.H3.R1
-- Split the block step at b = 3 versus b >= 4.

namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R1_H3_R1

def H1 : Prop :=
  let S := (fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 100)
  ∀ n d a b : ℕ, 3 ≤ b → b = 3 → b ≤ a → a ≤ d →
    (∏ i ∈ Icc 1 a, (n+i)).primeFactors = (∏ j ∈ Icc 1 b, (n+d+j)).primeFactors →
    100 < d → 198 < d+b → (∃ q : ℕ, n ≤ q ∧ q ≤ n+d+b ∧ q.Prime) ∨ (∃ x y : ℕ, n ≤ x ∧ x < y ∧ y ≤ x+2 ∧ y ≤ n+d+b ∧ S x ∧ S y)


def H2 : Prop :=
  let S := (fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 100)
  ∀ n d a b : ℕ, 3 ≤ b → 4 ≤ b → b ≤ a → a ≤ d →
    (∏ i ∈ Icc 1 a, (n+i)).primeFactors = (∏ j ∈ Icc 1 b, (n+d+j)).primeFactors →
    100 < d → 198 < d+b → (∃ q : ℕ, n ≤ q ∧ q ≤ n+d+b ∧ q.Prime) ∨ (∃ x y : ℕ, n ≤ x ∧ x < y ∧ y ≤ x+2 ∧ y ≤ n+d+b ∧ S x ∧ S y)


theorem main : H1 → H2 →
    OMA.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R1.H3 := by
  intro h1 h2 n d a b hb hba had heq hd hdb
  by_cases hb3 : b = 3
  · exact h1 n d a b hb hb3 hba had heq hd hdb
  · have hb4 : 4 ≤ b := by omega
    exact h2 n d a b hb hb4 hba had heq hd hdb

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R1_H3_R1
