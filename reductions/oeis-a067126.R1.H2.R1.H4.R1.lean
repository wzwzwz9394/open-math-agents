import OMAReductions.R_oeis_a067126_R1_H2_R1

/-!
Split H4 at p = 300.
-/

namespace OMA.R_oeis_a067126_R1_H2_R1_H4_R1

open OMA.S_oeis_a067126
open OMA.S_oeis_a067126 A067126Deficit
open OMA.S_oeis_a067126 OMA.R_oeis_a067126_R1
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126 A067126Deficit
open OMA.S_oeis_a067126
open OMA.S_oeis_a067126 A067126Deficit
open OMA.S_oeis_a067126 A067126Gap A067126Deficit

def H1 : Prop :=
  ∀ p q a b : ℕ, p ≤ 300 → p.Prime → q.Prime → p+2 < q → q^9 < p^10 → 32*q < p^2 →
    70500000000000^2 ≤ a → a.Prime → b.Prime → a < p*q → p*q < b →
    (∀ r : ℕ, a < r → r < b → ¬r.Prime) → 4*a < (b-a-1)^2 →
    (b-a)^19 ≤ a^10 → a ≤ (p-1)*(q-1)+1 →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ p < r ∧ r ≤ s ∧ s < q ∧ r*s < p*q ∧
      (p-1)*(q-1) < (r*s).totient

def H2 : Prop :=
  ∀ p q a b : ℕ, 300 < p → p.Prime → q.Prime → p+2 < q → q^9 < p^10 → 32*q < p^2 →
    70500000000000^2 ≤ a → a.Prime → b.Prime → a < p*q → p*q < b →
    (∀ r : ℕ, a < r → r < b → ¬r.Prime) → 4*a < (b-a-1)^2 →
    (b-a)^19 ≤ a^10 → a ≤ (p-1)*(q-1)+1 →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ p < r ∧ r ≤ s ∧ s < q ∧ r*s < p*q ∧
      (p-1)*(q-1) < (r*s).totient

theorem main : H1 → H2 → OMA.R_oeis_a067126_R1_H2_R1.H4 := by
  intro h1 h2 p q a b
  by_cases h : p ≤ 300
  · exact h1 p q a b h
  · exact h2 p q a b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a067126_R1_H2_R1_H4_R1
