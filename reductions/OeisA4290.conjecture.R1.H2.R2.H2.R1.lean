import OMAReductions.R_OeisA4290_conjecture_R1_H2_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_OeisA4290_conjecture_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ k core exponent : ℕ, k ≤ 300 → 5 ≤ k → 0 < core → Nat.Coprime core 10 → 10 ^ (k - 1) - 1 ≤ 2 * core →
    10 ^ (k - 1) ≤ core → 1 ≤ exponent → exponent ≤ 3 →
    2 ^ exponent * core < 10 ^ k - 1 → 10 ^ k - 1 ≤ 2 ^ (exponent + 1) * core →
    ∃ word < 10 ^ (9 * k - exponent), 0 < word ∧ core ∣ word ∧ ∀ digit ∈ Nat.digits 10 word, digit = 0 ∨ digit = 1

def H2 : Prop :=
  ∀ k core exponent : ℕ, 300 < k → 5 ≤ k → 0 < core → Nat.Coprime core 10 → 10 ^ (k - 1) - 1 ≤ 2 * core →
    10 ^ (k - 1) ≤ core → 1 ≤ exponent → exponent ≤ 3 →
    2 ^ exponent * core < 10 ^ k - 1 → 10 ^ k - 1 ≤ 2 ^ (exponent + 1) * core →
    ∃ word < 10 ^ (9 * k - exponent), 0 < word ∧ core ∣ word ∧ ∀ digit ∈ Nat.digits 10 word, digit = 0 ∨ digit = 1

theorem main : H1 → H2 → OMA.R_OeisA4290_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 k core exponent
  by_cases h : k ≤ 300
  · exact h1 k core exponent h
  · exact h2 k core exponent (Nat.lt_of_not_ge h)

end OMA.R_OeisA4290_conjecture_R1_H2_R2_H2_R1
