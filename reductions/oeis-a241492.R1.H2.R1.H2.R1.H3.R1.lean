import OMAReductions.R_oeis_a241492_R1_H2_R1_H2_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_oeis_a241492_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ p q s : ℕ, p ≤ 300 → 15750 < p → p.Prime → q.Prime → s.Prime →
    2 < q → 2 < s → q ≠ s → q ∣ p-1 → s ∣ p-1 →
    (∀ i : ℕ, 1 ≤ i → i ≤ 5 → ¬ OMA.S_oeis_a241492.IsPrimitiveRootMod (i*(i+1)) p) →
    (∀ r : ℕ, r.Prime → r ∣ p-1 →
      ¬ ((↑(2:ℕ):ZMod p)^((p-1)/r)=1 ∧ (↑(3:ℕ):ZMod p)^((p-1)/r)=1)) →
    (∀ r : ℕ, r.Prime → r ∣ p-1 → r=2 ∨ r=q ∨ r=s) →
    ((q=3 ∧ (s=5 ∨ s=7 ∨ s=13)) ∨ (s=3 ∧ (q=5 ∨ q=7 ∨ q=13))) →
    ∃ k : ℕ, 0 < k ∧ k*(k+1) < p ∧ ∀ r : ℕ, r.Prime → r ∣ p-1 →
      ((k*(k+1):ℕ):ZMod p)^((p-1)/r) ≠ 1

def H2 : Prop :=
  ∀ p q s : ℕ, 300 < p → 15750 < p → p.Prime → q.Prime → s.Prime →
    2 < q → 2 < s → q ≠ s → q ∣ p-1 → s ∣ p-1 →
    (∀ i : ℕ, 1 ≤ i → i ≤ 5 → ¬ OMA.S_oeis_a241492.IsPrimitiveRootMod (i*(i+1)) p) →
    (∀ r : ℕ, r.Prime → r ∣ p-1 →
      ¬ ((↑(2:ℕ):ZMod p)^((p-1)/r)=1 ∧ (↑(3:ℕ):ZMod p)^((p-1)/r)=1)) →
    (∀ r : ℕ, r.Prime → r ∣ p-1 → r=2 ∨ r=q ∨ r=s) →
    ((q=3 ∧ (s=5 ∨ s=7 ∨ s=13)) ∨ (s=3 ∧ (q=5 ∨ q=7 ∨ q=13))) →
    ∃ k : ℕ, 0 < k ∧ k*(k+1) < p ∧ ∀ r : ℕ, r.Prime → r ∣ p-1 →
      ((k*(k+1):ℕ):ZMod p)^((p-1)/r) ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a241492_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 p q s
  by_cases h : p ≤ 300
  · exact h1 p q s h
  · exact h2 p q s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a241492_R1_H2_R1_H2_R1_H3_R1
