import OMAReductions.R_OeisA219791_conjecture_1_R1_H2_R1

/-!
Split H3 at m = 5000300.
-/

namespace OMA.R_OeisA219791_conjecture_1_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ m : ℕ, 5000000 ≤ m → m ≤ 5000300 → ∃ d : ℕ, d < m ∧ Nat.Prime ((m * (m + 1) - d * (d + 1)) ^ 2 + 1)

def H2 : Prop :=
  ∀ m : ℕ, 5000300 < m → ∃ d : ℕ, d < m ∧ Nat.Prime ((m * (m + 1) - d * (d + 1)) ^ 2 + 1)

theorem main : H1 → H2 → OMA.R_OeisA219791_conjecture_1_R1_H2_R1.H3 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 5000300
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA219791_conjecture_1_R1_H2_R1_H3_R1
