import OMAReductions.R_oeis_a236539_R1_H2_R2

/-!
Split H2 at i = 300.
-/

namespace OMA.R_oeis_a236539_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ i j A : ℕ, i ≤ 300 → i+6 < j → 0 < Nat.fib i → Nat.fib i < Nat.fib j → 0 < A →
    (∀ s : ℕ, 2^(s+2) ∣ j → 2^(s+2) ∣ i) →
    16*A^2 ≠ (Nat.fib i+Nat.fib j+Nat.fib j) * (Nat.fib i+Nat.fib j-Nat.fib j) *
      (Nat.fib i+Nat.fib j-Nat.fib j) * (Nat.fib j+Nat.fib j-Nat.fib i)

def H2 : Prop :=
  ∀ i j A : ℕ, 300 < i → i+6 < j → 0 < Nat.fib i → Nat.fib i < Nat.fib j → 0 < A →
    (∀ s : ℕ, 2^(s+2) ∣ j → 2^(s+2) ∣ i) →
    16*A^2 ≠ (Nat.fib i+Nat.fib j+Nat.fib j) * (Nat.fib i+Nat.fib j-Nat.fib j) *
      (Nat.fib i+Nat.fib j-Nat.fib j) * (Nat.fib j+Nat.fib j-Nat.fib i)

theorem main : H1 → H2 → OMA.R_oeis_a236539_R1_H2_R2.H2 := by
  intro h1 h2 i j A
  by_cases h : i ≤ 300
  · exact h1 i j A h
  · exact h2 i j A (Nat.lt_of_not_ge h)

end OMA.R_oeis_a236539_R1_H2_R2_H2_R1
