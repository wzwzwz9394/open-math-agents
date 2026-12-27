import OMAReductions.R_OeisA233566_conjecture_1_R1_H2_R1

/-!
Split H2 at n = 10300.
-/

namespace OMA.R_OeisA233566_conjecture_1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 10300 → Odd n →
    ¬ Nat.Prime (2 * (n - 2).totient - 1) →
    ¬ (Nat.Prime (n - 4) ∧ Nat.Prime (2 * (n - 4) - 1)) →
    ∃ p k m : ℕ, p.Prime ∧ Odd m ∧ 4 < 2 ^ (k + 1) * m ∧
      n = p + 2 ^ (k + 1) * m ∧ Nat.Prime (p * (2 ^ k * m.totient) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 10300 < n → Odd n →
    ¬ Nat.Prime (2 * (n - 2).totient - 1) →
    ¬ (Nat.Prime (n - 4) ∧ Nat.Prime (2 * (n - 4) - 1)) →
    ∃ p k m : ℕ, p.Prime ∧ Odd m ∧ 4 < 2 ^ (k + 1) * m ∧
      n = p + 2 ^ (k + 1) * m ∧ Nat.Prime (p * (2 ^ k * m.totient) - 1)

theorem main : H1 → H2 → OMA.R_OeisA233566_conjecture_1_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10300
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA233566_conjecture_1_R1_H2_R1_H2_R1
