import OMAReductions.R_oeis_a240708_R1_H2_R1

namespace OMA.R_oeis_a240708_R1_H2_R1_H2_R1

open OMA.S_oeis_a240708

/-- Certified representations for the next finite interval. -/
def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 6000 →
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2*n

/-- The remaining cases, where the diagonal representation `n + n` is unavailable. -/
def H2 : Prop := ∀ n : ℕ, 6000 < n → ¬ IsA240699 n →
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2*n

theorem main : H1 → H2 → OMA.R_oeis_a240708_R1_H2_R1.H2 := by
  intro finite tail n hn _
  by_cases h : n ≤ 6000
  · exact finite n hn h
  by_cases self : IsA240699 n
  · exact ⟨n, n, self, self, by omega⟩
  · exact tail n (by omega) self

end OMA.R_oeis_a240708_R1_H2_R1_H2_R1
