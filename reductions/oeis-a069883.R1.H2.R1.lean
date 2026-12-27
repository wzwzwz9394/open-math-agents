import OMAReductions.R_oeis_a069883_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a069883_R1_H2_R1

open OMA.S_oeis_a069883

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 300 → ∃ E : ℕ, ∀ j k : ℕ, 1 < k → IsPalindromicPower (p ^ j) k → j ≤ E

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 300 < p → ∃ E : ℕ, ∀ j k : ℕ, 1 < k → IsPalindromicPower (p ^ j) k → j ≤ E

theorem main : H1 → H2 → OMA.R_oeis_a069883_R1.H2 := by
  intro h1 h2 p hg
  by_cases h : p ≤ 300
  · exact h1 p hg h
  · exact h2 p hg (Nat.lt_of_not_ge h)

end OMA.R_oeis_a069883_R1_H2_R1
