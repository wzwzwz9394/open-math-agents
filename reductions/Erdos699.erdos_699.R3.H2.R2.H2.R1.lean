import OMAReductions.R_Erdos699_erdos_699_R3_H2_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Erdos699_erdos_699_R3_H2_R2_H2_R1

open Finset
open Real
open Real

def H1 : Prop :=
  ∀ n i j : ℕ, n ≤ 300 → 4 ≤ i → i ≤ 8 → 4*i < j → j ≤ n / 2 →
    n^(i - Nat.primeCounting' i) ≤ j^i →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

def H2 : Prop :=
  ∀ n i j : ℕ, 300 < n → 4 ≤ i → i ≤ 8 → 4*i < j → j ≤ n / 2 →
    n^(i - Nat.primeCounting' i) ≤ j^i →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R3_H2_R2.H2 := by
  intro h1 h2 n i j
  by_cases h : n ≤ 300
  · exact h1 n i j h
  · exact h2 n i j (Nat.lt_of_not_ge h)

end OMA.R_Erdos699_erdos_699_R3_H2_R2_H2_R1
