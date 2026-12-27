import OMAReductions.R_oeis_a364246_R1_H2_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a364246_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a364246

def H1 : Prop :=
  ∀ p i m : ℕ, p ≤ 300 → p.Prime →
    (∀ j, 0 < j → j ≤ i+2 → ¬(∀ q : ℕ, q.Prime → q < p → q ∣ a j)) →
    a (i+2) = kOf (a (i+1)) * m →
    (∀ r : ℕ, r.Prime → p < r → ¬r ∣ kOf (a (i+1))) → m ≤ p*p

def H2 : Prop :=
  ∀ p i m : ℕ, 300 < p → p.Prime →
    (∀ j, 0 < j → j ≤ i+2 → ¬(∀ q : ℕ, q.Prime → q < p → q ∣ a j)) →
    a (i+2) = kOf (a (i+1)) * m →
    (∀ r : ℕ, r.Prime → p < r → ¬r ∣ kOf (a (i+1))) → m ≤ p*p

theorem main : H1 → H2 → OMA.R_oeis_a364246_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p i m
  by_cases h : p ≤ 300
  · exact h1 p i m h
  · exact h2 p i m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a364246_R1_H2_R1_H2_R1_H1_R1
