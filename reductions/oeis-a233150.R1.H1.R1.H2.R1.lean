import OMAReductions.R_oeis_a233150_R1_H1_R1

/-!
Split H2 at n = 306.
-/

namespace OMA.R_oeis_a233150_R1_H1_R1_H2_R1

open OMA.S_oeis_a233150 (prime)

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 306 → Even n → ¬ (7 ∣ 2 ^ (n - 3) + 5) →
    ¬ (2 ^ (n - 2) + 3).Prime → ¬ (2 ^ (n - 3) + 5).Prime →
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ Nat.count Nat.Prime p < n - 1 ∧
      (2 ^ (n - 1 - Nat.count Nat.Prime p) + p).Prime

def H2 : Prop :=
  ∀ n : ℕ, 306 < n → Even n → ¬ (7 ∣ 2 ^ (n - 3) + 5) →
    ¬ (2 ^ (n - 2) + 3).Prime → ¬ (2 ^ (n - 3) + 5).Prime →
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ Nat.count Nat.Prime p < n - 1 ∧
      (2 ^ (n - 1 - Nat.count Nat.Prime p) + p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a233150_R1_H1_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 306
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a233150_R1_H1_R1_H2_R1
