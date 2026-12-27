import OMAReductions.R_oeis_a367750_R1_H2_R2

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a367750_R1_H2_R2_H2_R1

open OMA.S_oeis_a367750

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 300 → (∃ i : ℕ, 1 ≤ i ∧ a i = p) →
    ∀ b : ℕ, ∃ n : ℕ, b ≤ n ∧ next (terms n) = lnm (terms n) p

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 300 < p → (∃ i : ℕ, 1 ≤ i ∧ a i = p) →
    ∀ b : ℕ, ∃ n : ℕ, b ≤ n ∧ next (terms n) = lnm (terms n) p

theorem main : H1 → H2 → OMA.R_oeis_a367750_R1_H2_R2.H2 := by
  intro h1 h2 p hg
  by_cases h : p ≤ 300
  · exact h1 p hg h
  · exact h2 p hg (Nat.lt_of_not_ge h)

end OMA.R_oeis_a367750_R1_H2_R2_H2_R1
