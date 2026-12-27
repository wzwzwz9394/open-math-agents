import OMAReductions.R_OeisA261627_conjecture_1_R1_H2_R1

/-!
Split H2 at m = 500000300.
-/

namespace OMA.R_OeisA261627_conjecture_1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 500000000 ≤ m → m ≤ 500000300 → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      q + r = 4 * m + 2 ∧ q + p = 2 * m + 2

def H2 : Prop :=
  ∀ m : ℕ, 500000300 < m → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      q + r = 4 * m + 2 ∧ q + p = 2 * m + 2

theorem main : H1 → H2 → OMA.R_OeisA261627_conjecture_1_R1_H2_R1.H2 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 500000300
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA261627_conjecture_1_R1_H2_R1_H2_R1
