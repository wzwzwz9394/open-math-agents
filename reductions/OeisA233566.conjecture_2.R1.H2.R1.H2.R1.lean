import OMAReductions.R_OeisA233566_conjecture_2_R1_H2_R1

/-!
Split H2 at n = 10300.
-/

namespace OMA.R_OeisA233566_conjecture_2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 10300 → Odd n →
    ¬ Nat.Prime (4 * (n - 2).totient - 1) →
    ¬ Nat.Prime (9 * (n - 3).totient - 1) →
    ∃ p k m : ℕ, 3 < p ∧ p.Prime ∧ Odd m ∧ p + 2 ^ (k + 1) * m = n ∧
      ¬ IsSquare (2 ^ k * m.totient) ∧ Nat.Prime (p ^ 2 * (2 ^ k * m.totient) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 10300 < n → Odd n →
    ¬ Nat.Prime (4 * (n - 2).totient - 1) →
    ¬ Nat.Prime (9 * (n - 3).totient - 1) →
    ∃ p k m : ℕ, 3 < p ∧ p.Prime ∧ Odd m ∧ p + 2 ^ (k + 1) * m = n ∧
      ¬ IsSquare (2 ^ k * m.totient) ∧ Nat.Prime (p ^ 2 * (2 ^ k * m.totient) - 1)

theorem main : H1 → H2 → OMA.R_OeisA233566_conjecture_2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10300
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA233566_conjecture_2_R1_H2_R1_H2_R1
