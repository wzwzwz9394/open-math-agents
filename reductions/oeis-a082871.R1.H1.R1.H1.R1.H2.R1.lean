import OMAReductions.R_oeis_a082871_R1_H1_R1_H1_R1

/-!
Split H2 at p = 863.
-/

namespace OMA.R_oeis_a082871_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 563 < p → p ≤ 863 → p.Prime → p ^ 2 ∣ 1 + Nat.factorial (p - 1) →
    ¬ IsSquare ((1 + Nat.factorial (p - 1)) / p ^ 2)

def H2 : Prop :=
  ∀ p : ℕ, 863 < p → p.Prime → p ^ 2 ∣ 1 + Nat.factorial (p - 1) →
    ¬ IsSquare ((1 + Nat.factorial (p - 1)) / p ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a082871_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p hn
  by_cases h : p ≤ 863
  · exact h1 p hn h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a082871_R1_H1_R1_H1_R1_H2_R1
