import OMAReductions.R_Erdos931_erdos_931_R1_H2_R2
import Mathlib

open Finset MvPolynomial

-- Reduction Erdos931.erdos_931.R1.H2.R2.H3.R1
-- Split the two-line polynomial-grid step at l = 3 versus l >= 4.

namespace OMA.R_Erdos931_erdos_931_R1_H2_R2_H3_R1

def H1 : Prop :=
  ∀ (k l : ℕ), 3 ≤ l → l = 3 → l ≤ k → ∀ P : MvPolynomial (Fin 2) ℤ,
    Irreducible P → 2 ≤ P.totalDegree →
    (∀ i ∈ Icc 1 k, ∀ i' ∈ Icc 1 k, i ≠ i' →
      ∃ j ∈ Icc 1 l, eval ![-(i : ℤ), -(j : ℤ)] P = 0 ∨
        eval ![-(i' : ℤ), -(j : ℤ)] P = 0) →
    (∀ j ∈ Icc 1 l, ∀ j' ∈ Icc 1 l, j ≠ j' →
      ∃ i ∈ Icc 1 k, eval ![-(i : ℤ), -(j : ℤ)] P = 0 ∨
        eval ![-(i : ℤ), -(j' : ℤ)] P = 0) →
    ∃ B : ℕ, ∀ x y : ℕ, x + k ≤ y →
      (∏ i ∈ Icc 1 k, (x + i)).primeFactors = (∏ j ∈ Icc 1 l, (y + j)).primeFactors →
      4 ≤ (∏ j ∈ Icc 1 l, (y + j)).primeFactors.card →
      eval ![(x : ℤ), (y : ℤ)] P = 0 → y ≤ B

def H2 : Prop :=
  ∀ (k l : ℕ), 3 ≤ l → 4 ≤ l → l ≤ k → ∀ P : MvPolynomial (Fin 2) ℤ,
    Irreducible P → 2 ≤ P.totalDegree →
    (∀ i ∈ Icc 1 k, ∀ i' ∈ Icc 1 k, i ≠ i' →
      ∃ j ∈ Icc 1 l, eval ![-(i : ℤ), -(j : ℤ)] P = 0 ∨
        eval ![-(i' : ℤ), -(j : ℤ)] P = 0) →
    (∀ j ∈ Icc 1 l, ∀ j' ∈ Icc 1 l, j ≠ j' →
      ∃ i ∈ Icc 1 k, eval ![-(i : ℤ), -(j : ℤ)] P = 0 ∨
        eval ![-(i : ℤ), -(j' : ℤ)] P = 0) →
    ∃ B : ℕ, ∀ x y : ℕ, x + k ≤ y →
      (∏ i ∈ Icc 1 k, (x + i)).primeFactors = (∏ j ∈ Icc 1 l, (y + j)).primeFactors →
      4 ≤ (∏ j ∈ Icc 1 l, (y + j)).primeFactors.card →
      eval ![(x : ℤ), (y : ℤ)] P = 0 → y ≤ B

theorem main : H1 → H2 →
    OMA.R_Erdos931_erdos_931_R1_H2_R2.H3 := by
  intro h1 h2 k l hl hlk P hirr hdeg hrow hcol
  by_cases hl3 : l = 3
  · exact h1 k l hl hl3 hlk P hirr hdeg hrow hcol
  · have hl4 : 4 ≤ l := by omega
    exact h2 k l hl hl4 hlk P hirr hdeg hrow hcol

end OMA.R_Erdos931_erdos_931_R1_H2_R2_H3_R1
