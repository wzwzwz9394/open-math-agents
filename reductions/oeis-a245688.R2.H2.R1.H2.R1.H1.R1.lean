import OMAReductions.R_oeis_a245688_R2_H2_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a245688_R2_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a245688 OMA.R_oeis_a245688_R2_H2_R1

def H1 : Prop :=
  ∀ n j k : ℕ, n ≤ 300 → 1000 < n → 5 < Nat.fib j → Nat.fib j < Nat.fib k →
    n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k → n ≠ 99 → n ≠ 15075 →
    (∀ d ∈ ({4, 6, 10, 18, 22, 42, 46, 58, 78} : Finset ℕ), ¬ d ∣ j ∧ ¬ d ∣ k) →
    (5 ∣ j ∨ 5 ∣ k) → (n % 50 = 7 ∨ n % 50 = 43) →
    (5 ∣ j → 5 ∣ k → n % 125 = 57 ∨ n % 125 = 68) →
    (3 ∣ j ∨ 3 ∣ k) → ¬ (3 ∣ j ∧ 3 ∣ k) →
    j % 12 ≠ 10 → k % 12 ≠ 10 → (j % 2 = 0 ∨ k ≠ j + 2) →
    ∃ m : ℕ, n = lucas (2 * m)

def H2 : Prop :=
  ∀ n j k : ℕ, 300 < n → 1000 < n → 5 < Nat.fib j → Nat.fib j < Nat.fib k →
    n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k → n ≠ 99 → n ≠ 15075 →
    (∀ d ∈ ({4, 6, 10, 18, 22, 42, 46, 58, 78} : Finset ℕ), ¬ d ∣ j ∧ ¬ d ∣ k) →
    (5 ∣ j ∨ 5 ∣ k) → (n % 50 = 7 ∨ n % 50 = 43) →
    (5 ∣ j → 5 ∣ k → n % 125 = 57 ∨ n % 125 = 68) →
    (3 ∣ j ∨ 3 ∣ k) → ¬ (3 ∣ j ∧ 3 ∣ k) →
    j % 12 ≠ 10 → k % 12 ≠ 10 → (j % 2 = 0 ∨ k ≠ j + 2) →
    ∃ m : ℕ, n = lucas (2 * m)

theorem main : H1 → H2 → OMA.R_oeis_a245688_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 n j k
  by_cases h : n ≤ 300
  · exact h1 n j k h
  · exact h2 n j k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a245688_R2_H2_R1_H2_R1_H1_R1
