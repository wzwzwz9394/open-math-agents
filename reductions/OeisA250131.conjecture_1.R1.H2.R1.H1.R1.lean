import OMAReductions.R_OeisA250131_conjecture_1_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_OeisA250131_conjecture_1_R1_H2_R1_H1_R1

open OeisA250131

def H1 : Prop :=
  ∀ n p e : ℕ, n ≤ 300 → 2036162 ≤ n → 1009 ≤ p → p.Prime → 2 ≤ e → b n = p^e →
    ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ b j = p

def H2 : Prop :=
  ∀ n p e : ℕ, 300 < n → 2036162 ≤ n → 1009 ≤ p → p.Prime → 2 ≤ e → b n = p^e →
    ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ b j = p

theorem main : H1 → H2 → OMA.R_OeisA250131_conjecture_1_R1_H2_R1.H1 := by
  intro h1 h2 n p e
  by_cases h : n ≤ 300
  · exact h1 n p e h
  · exact h2 n p e (Nat.lt_of_not_ge h)

end OMA.R_OeisA250131_conjecture_1_R1_H2_R1_H1_R1
