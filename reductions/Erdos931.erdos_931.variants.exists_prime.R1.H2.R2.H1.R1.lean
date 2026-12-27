import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R2
import Mathlib

open Finset

-- Reduction Erdos931.erdos_931.variants.exists_prime.R1.H2.R2.H1.R1
-- Split the prime-gap smooth-triple exclusion at p = 2 versus p >= 3.

namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R2_H1_R1

private def Bad (p q x : ℕ) : Prop :=
  p + 2 ≤ x ∧ x + 2 < q ∧
    ∀ i < 3, ∀ r ∈ (x + i).primeFactors, r ≤ q - p - 3

def H1 : Prop := ∀ p q x : ℕ, p.Prime → q.Prime →
  (∀ r, p < r → r < q → ¬ r.Prime) → p = 2 → ¬ Bad p q x

def H2 : Prop := ∀ p q x : ℕ, p.Prime → q.Prime →
  (∀ r, p < r → r < q → ¬ r.Prime) → 3 ≤ p → ¬ Bad p q x

theorem main : H1 → H2 →
    OMA.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R2.H1 := by
  intro h1 h2 p q x hp hq hgap
  by_cases hp2 : p = 2
  · exact h1 p q x hp hq hgap hp2
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    exact h2 p q x hp hq hgap hp3

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R2_H1_R1
