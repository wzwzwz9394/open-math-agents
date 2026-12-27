import OMAReductions.R_Erdos931_erdos_931_R1_H2_R2
import Mathlib

open Finset

-- Reduction Erdos931.erdos_931.R1.H2.R2.H2.R1
-- Split the polynomial bound lemma into the base case k = 3 and k >= 4.

namespace OMA.R_Erdos931_erdos_931_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∃ (P : MvPolynomial (Fin 2) ℤ) (C : ℕ), P ≠ 0 ∧
    ∀ x y : ℕ, MvPolynomial.eval ![(x : ℤ), (y : ℤ)] P ≠ 0 →
      (x + 3) ^ (4 * 3 - 5) * (y + 1) ^ 7 ≤ C *
        (∏ p ∈ (∏ i ∈ Icc 1 3, (x + i)).primeFactors ∪
          (∏ j ∈ Icc 1 3, (y + j)).primeFactors, p) ^ 4

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ (P : MvPolynomial (Fin 2) ℤ) (C : ℕ), P ≠ 0 ∧
    ∀ x y : ℕ, MvPolynomial.eval ![(x : ℤ), (y : ℤ)] P ≠ 0 →
      (x + k) ^ (4 * k - 5) * (y + 1) ^ 7 ≤ C *
        (∏ p ∈ (∏ i ∈ Icc 1 k, (x + i)).primeFactors ∪
          (∏ j ∈ Icc 1 3, (y + j)).primeFactors, p) ^ 4

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_R1_H2_R2.H2 := by
  intro h1 h2 k hk
  by_cases hk3 : k = 3
  · subst k
    exact h1
  · have hge4 : 4 ≤ k := by omega
    exact h2 k hge4

end OMA.R_Erdos931_erdos_931_R1_H2_R2_H2_R1
