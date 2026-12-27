import OMAReductions.R_oeis_a094639_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a094639_R2_H2_R1

open Polynomial Finset OMA.S_oeis_a094639
open Polynomial
open Finset

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 8 ≤ n → (∀ m : ℕ, n + 1 ≠ 2 ^ m) →
    ∀ (f g : ℤ[X]),
      f * g = (∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k) →
      f.coeff 0 = 1 → g.coeff 0 = 1 →
      2 ≤ f.natDegree → f.natDegree ≤ g.natDegree → f.natDegree + g.natDegree = n →
      Even (catalan n) →
      f.leadingCoeff * g.leadingCoeff = (catalan n : ℤ) ^ 2 →
      1 ≤ f.leadingCoeff.natAbs → f.leadingCoeff.natAbs < 16 ^ f.natDegree →
      16 ^ (f.natDegree * n) ≤ f.leadingCoeff.natAbs ^ n * (65536 * (n + 1) ^ 3) ^ f.natDegree →
      2 ^ (n / (16 ^ f.natDegree - 1)) ≤ (65536 * (n + 1) ^ 3) ^ f.natDegree →
      1 ≤ g.leadingCoeff.natAbs → g.leadingCoeff.natAbs < 16 ^ g.natDegree →
      16 ^ (g.natDegree * n) ≤ g.leadingCoeff.natAbs ^ n * (65536 * (n + 1) ^ 3) ^ g.natDegree →
      (∀ p : ℕ, ∀ [Fact p.Prime], 0 < padicValInt p f.leadingCoeff →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * n ∧ padicValInt p f.leadingCoeff ≤ 2 * j ∧
          p ^ j ≤ 2 * (n % p ^ j) ∧ 2 * (n % p ^ j) < p ^ j + 8 * f.natDegree * j) →
      (∀ p : ℕ, ∀ [Fact p.Prime], 0 < padicValInt p g.leadingCoeff →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * n ∧ padicValInt p g.leadingCoeff ≤ 2 * j ∧
          p ^ j ≤ 2 * (n % p ^ j) ∧ 2 * (n % p ^ j) < p ^ j + 8 * g.natDegree * j) →
      (∀ p d_p : ℕ, Nat.Prime p → 1 ≤ d_p → d_p ≤ n →
        (∀ k, n - d_p < k → k ≤ n → p ∣ catalan k) →
        ¬ p ∣ catalan (n - d_p) → ¬ p ^ 2 ∣ catalan n →
        (¬ (p : ℤ) ∣ f.leadingCoeff ∧ ∀ j, g.natDegree - d_p < j → (p : ℤ) ^ 2 ∣ g.coeff j) ∨
        (¬ (p : ℤ) ∣ g.leadingCoeff ∧ ∀ j, f.natDegree - d_p < j → (p : ℤ) ^ 2 ∣ f.coeff j) ∨
        (2 ∣ d_p ∧ (p : ℤ) ∣ f.leadingCoeff ∧ (p : ℤ) ∣ g.leadingCoeff ∧
          ¬ (p : ℤ) ^ 2 ∣ f.leadingCoeff ∧ ¬ (p : ℤ) ^ 2 ∣ g.leadingCoeff ∧
          d_p / 2 ≤ f.natDegree ∧ d_p / 2 ≤ g.natDegree)) →
      False

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 8 ≤ n → (∀ m : ℕ, n + 1 ≠ 2 ^ m) →
    ∀ (f g : ℤ[X]),
      f * g = (∑ k ∈ Finset.range (n + 1), C ((catalan k : ℤ) ^ 2) * X ^ k) →
      f.coeff 0 = 1 → g.coeff 0 = 1 →
      2 ≤ f.natDegree → f.natDegree ≤ g.natDegree → f.natDegree + g.natDegree = n →
      Even (catalan n) →
      f.leadingCoeff * g.leadingCoeff = (catalan n : ℤ) ^ 2 →
      1 ≤ f.leadingCoeff.natAbs → f.leadingCoeff.natAbs < 16 ^ f.natDegree →
      16 ^ (f.natDegree * n) ≤ f.leadingCoeff.natAbs ^ n * (65536 * (n + 1) ^ 3) ^ f.natDegree →
      2 ^ (n / (16 ^ f.natDegree - 1)) ≤ (65536 * (n + 1) ^ 3) ^ f.natDegree →
      1 ≤ g.leadingCoeff.natAbs → g.leadingCoeff.natAbs < 16 ^ g.natDegree →
      16 ^ (g.natDegree * n) ≤ g.leadingCoeff.natAbs ^ n * (65536 * (n + 1) ^ 3) ^ g.natDegree →
      (∀ p : ℕ, ∀ [Fact p.Prime], 0 < padicValInt p f.leadingCoeff →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * n ∧ padicValInt p f.leadingCoeff ≤ 2 * j ∧
          p ^ j ≤ 2 * (n % p ^ j) ∧ 2 * (n % p ^ j) < p ^ j + 8 * f.natDegree * j) →
      (∀ p : ℕ, ∀ [Fact p.Prime], 0 < padicValInt p g.leadingCoeff →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * n ∧ padicValInt p g.leadingCoeff ≤ 2 * j ∧
          p ^ j ≤ 2 * (n % p ^ j) ∧ 2 * (n % p ^ j) < p ^ j + 8 * g.natDegree * j) →
      (∀ p d_p : ℕ, Nat.Prime p → 1 ≤ d_p → d_p ≤ n →
        (∀ k, n - d_p < k → k ≤ n → p ∣ catalan k) →
        ¬ p ∣ catalan (n - d_p) → ¬ p ^ 2 ∣ catalan n →
        (¬ (p : ℤ) ∣ f.leadingCoeff ∧ ∀ j, g.natDegree - d_p < j → (p : ℤ) ^ 2 ∣ g.coeff j) ∨
        (¬ (p : ℤ) ∣ g.leadingCoeff ∧ ∀ j, f.natDegree - d_p < j → (p : ℤ) ^ 2 ∣ f.coeff j) ∨
        (2 ∣ d_p ∧ (p : ℤ) ∣ f.leadingCoeff ∧ (p : ℤ) ∣ g.leadingCoeff ∧
          ¬ (p : ℤ) ^ 2 ∣ f.leadingCoeff ∧ ¬ (p : ℤ) ^ 2 ∣ g.leadingCoeff ∧
          d_p / 2 ≤ f.natDegree ∧ d_p / 2 ≤ g.natDegree)) →
      False

theorem main : H1 → H2 → OMA.R_oeis_a094639_R2.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a094639_R2_H2_R1
