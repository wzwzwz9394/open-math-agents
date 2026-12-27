import OMAReductions.R_oeis_a241504_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a241504_R1_H2_R1

open OMA.S_oeis_a241504

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 300 → 100 < p → p % 4 = 3 →
    (¬ (Nat.Prime ((p - 1) / 2) ∧
      (p % 8 = 3 ∨
       p % 5 = 2 ∨ p % 5 = 3 ∨
       p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 ∨
       p % 11 = 1 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9))) →
    ∃ g : ℕ, 0 < g ∧ g < p ∧ IsPrimitiveRoot (g : ZMod p) (p - 1) ∧ IsPartitionNumber g

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 300 < p → 100 < p → p % 4 = 3 →
    (¬ (Nat.Prime ((p - 1) / 2) ∧
      (p % 8 = 3 ∨
       p % 5 = 2 ∨ p % 5 = 3 ∨
       p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 ∨
       p % 11 = 1 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9))) →
    ∃ g : ℕ, 0 < g ∧ g < p ∧ IsPrimitiveRoot (g : ZMod p) (p - 1) ∧ IsPartitionNumber g

theorem main : H1 → H2 → OMA.R_oeis_a241504_R1.H2 := by
  intro h1 h2 p hg
  by_cases h : p ≤ 300
  · exact h1 p hg h
  · exact h2 p hg (Nat.lt_of_not_ge h)

end OMA.R_oeis_a241504_R1_H2_R1
