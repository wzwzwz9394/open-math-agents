import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2

/-!
Split H2 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2_H2_R1

def H1 : Prop :=
  ∀ a b k : ℕ, a ≤ 300 → 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    4 ≤ k → a % 8 + b % 8 = 8 → (a + b) % 3 = 1 →
    a % 3 = 1 → 3 ∣ b → 243 ∣ b ^ 5 →
    1024 ∣ a ^ 3 + b ^ 5 → 4194304 ∣ a ^ 3 + b ^ 5 →
    ((k % 2 = 0 ∧ (a ^ 3 + b) % 5 = 1) ∨ (k % 2 = 1 ∧ (a ^ 3 + b) % 5 = 4)) →
    a ^ 3 + b ^ 5 ≠ (4 ^ k) ^ 3

def H2 : Prop :=
  ∀ a b k : ℕ, 300 < a → 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    4 ≤ k → a % 8 + b % 8 = 8 → (a + b) % 3 = 1 →
    a % 3 = 1 → 3 ∣ b → 243 ∣ b ^ 5 →
    1024 ∣ a ^ 3 + b ^ 5 → 4194304 ∣ a ^ 3 + b ^ 5 →
    ((k % 2 = 0 ∧ (a ^ 3 + b) % 5 = 1) ∨ (k % 2 = 1 ∧ (a ^ 3 + b) % 5 = 4)) →
    a ^ 3 + b ^ 5 ≠ (4 ^ k) ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2.H2 := by
  intro h1 h2 a b k
  by_cases h : a ≤ 300
  · exact h1 a b k h
  · exact h2 a b k (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2_H2_R1
