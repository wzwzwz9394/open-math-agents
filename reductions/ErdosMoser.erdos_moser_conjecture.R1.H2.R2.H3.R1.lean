import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R2

/-!
Split H3 at k = 300.
-/

namespace OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R2_H3_R1

open Finset

def H1 : Prop :=
  ∀ k m : ℕ, 0 < k → k ≤ 300 → Even k → 10 ^ 1000000 < m →
    k + 2 < m → 2 * m < 3 * (k + 1) →
    m % 3 = 2 → 3 ^ (padicValNat 3 k + 2) ∣ m - 2 →
    padicValNat 2 (m - 3) = padicValNat 2 k + 3 →
    m ∣ (bernoulli k).num.natAbs →
    ErdosMoser.powerSum k m = m ^ k →
    Squarefree (m - 1) ∧ Squarefree ((m + 1) / 2) ∧
      Squarefree (2 * m - 1) ∧ Squarefree (2 * m + 1) ∧
      Squarefree ((m ^ 2 - 1) * (4 * m ^ 2 - 1) / 12) →
    (∀ p : ℕ, p.Prime →
      (p ∣ m - 1 ∨ p ∣ m + 1 ∨ p ∣ 2 * m - 1 ∨ p ∣ 2 * m + 1) → p - 1 ∣ k) →
    (∀ p : ℕ, p.Prime → p - 1 ∣ k →
      ¬ p ∣ m ∧ (p = 2 ∨ p ^ 2 ≤ m ∨ m = p ^ 2 - p + 1) ∧
      (p ≠ 2 → ((p - 1) * m + m % p) ≡ 2 * p [MOD p ^ (padicValNat p k + 2)])) →
    (19 / 6 : ℚ) ≤
      (∑ p ∈ Nat.primeFactors ((m ^ 2 - 1) * (4 * m ^ 2 - 1) / 12), (1 : ℚ) / ((p : ℕ) : ℚ)) +
        1 / (m - 1 : ℚ) + 2 / (m + 1 : ℚ) + 2 / (2 * m - 1 : ℚ) + 4 / (2 * m + 1 : ℚ) →
    0 < Real.log 2 - (2 * k : ℝ) / (2 * m - 3 : ℝ) →
    Real.log 2 - (2 * k : ℝ) / (2 * m - 3 : ℝ) < 1 / (90 * (2 * m - 3 : ℝ) ^ 2) →
    (∃ n : ℕ, ((2 * k : ℚ) / (2 * m - 3 : ℚ)) = (Real.log 2).convergent n) →
    False

open Finset

/- ### Section 1: Basic power sum rewrite and Krzysztofek's algebraic bounds (1966) -/

def H2 : Prop :=
  ∀ k m : ℕ, 300 < k → Even k → 10 ^ 1000000 < m →
    k + 2 < m → 2 * m < 3 * (k + 1) →
    m % 3 = 2 → 3 ^ (padicValNat 3 k + 2) ∣ m - 2 →
    padicValNat 2 (m - 3) = padicValNat 2 k + 3 →
    m ∣ (bernoulli k).num.natAbs →
    ErdosMoser.powerSum k m = m ^ k →
    Squarefree (m - 1) ∧ Squarefree ((m + 1) / 2) ∧
      Squarefree (2 * m - 1) ∧ Squarefree (2 * m + 1) ∧
      Squarefree ((m ^ 2 - 1) * (4 * m ^ 2 - 1) / 12) →
    (∀ p : ℕ, p.Prime →
      (p ∣ m - 1 ∨ p ∣ m + 1 ∨ p ∣ 2 * m - 1 ∨ p ∣ 2 * m + 1) → p - 1 ∣ k) →
    (∀ p : ℕ, p.Prime → p - 1 ∣ k →
      ¬ p ∣ m ∧ (p = 2 ∨ p ^ 2 ≤ m ∨ m = p ^ 2 - p + 1) ∧
      (p ≠ 2 → ((p - 1) * m + m % p) ≡ 2 * p [MOD p ^ (padicValNat p k + 2)])) →
    (19 / 6 : ℚ) ≤
      (∑ p ∈ Nat.primeFactors ((m ^ 2 - 1) * (4 * m ^ 2 - 1) / 12), (1 : ℚ) / ((p : ℕ) : ℚ)) +
        1 / (m - 1 : ℚ) + 2 / (m + 1 : ℚ) + 2 / (2 * m - 1 : ℚ) + 4 / (2 * m + 1 : ℚ) →
    0 < Real.log 2 - (2 * k : ℝ) / (2 * m - 3 : ℝ) →
    Real.log 2 - (2 * k : ℝ) / (2 * m - 3 : ℝ) < 1 / (90 * (2 * m - 3 : ℝ) ^ 2) →
    (∃ n : ℕ, ((2 * k : ℚ) / (2 * m - 3 : ℚ)) = (Real.log 2).convergent n) →
    False

open Finset

/- ### Section 1: Basic power sum rewrite and Krzysztofek's algebraic bounds (1966) -/

theorem main : H1 → H2 → OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R2.H3 := by
  intro h1 h2 k m hn
  by_cases h : k ≤ 300
  · exact h1 k m hn h
  · exact h2 k m (Nat.lt_of_not_ge h)

end OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R2_H3_R1
