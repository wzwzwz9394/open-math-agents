import OMAReductions.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Credit: @ddanila
Split the finite interval 60001 through 80000 into four ranges by
certificate size. The third includes the long certificate for 74848.
The exceptional index 61943 is excluded in the parent statement.
-/

namespace OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 60000 < n → n ≤ 68500 → n ≠ 61943 → 0 < OeisA231577.a n

def H2 : Prop :=
  ∀ n : ℕ, 68500 < n → n ≤ 74847 → 0 < OeisA231577.a n

def H3 : Prop :=
  ∀ n : ℕ, 74847 < n → n ≤ 75000 → 0 < OeisA231577.a n

def H4 : Prop :=
  ∀ n : ℕ, 75000 < n → n ≤ 80000 → 0 < OeisA231577.a n

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ h₄ n lo hi _ ne
  by_cases a : n ≤ 68500
  · exact h₁ n lo a (by simpa only [List.mem_singleton] using ne)
  by_cases b : n ≤ 74847
  · exact h₂ n (by omega) b
  by_cases c : n ≤ 75000
  · exact h₃ n (by omega) c
  exact h₄ n (by omega) hi

end OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
