import OMAReductions.R_OeisA233549_conjecture_3_R1_H2_R1

/-!
Split H2 at n = 703.
-/

namespace OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 403 < n → n ≤ 703 → Odd n →
    ¬ Nat.Prime ((3 * (n - 2).totient) ^ 2 + 1) →
    ∃ p k m : ℕ, p.Prime ∧ Odd m ∧ p + 2 ^ (k + 1) * m = n ∧
      Nat.Prime (((p + 1) * (2 ^ k * m.totient)) ^ 2 + 1)

def H2 : Prop :=
  ∀ n : ℕ, 703 < n → Odd n →
    ¬ Nat.Prime ((3 * (n - 2).totient) ^ 2 + 1) →
    ∃ p k m : ℕ, p.Prime ∧ Odd m ∧ p + 2 ^ (k + 1) * m = n ∧
      Nat.Prime (((p + 1) * (2 ^ k * m.totient)) ^ 2 + 1)

theorem main : H1 → H2 → OMA.R_OeisA233549_conjecture_3_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 703
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H2_R1
