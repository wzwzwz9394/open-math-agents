import OMAReductions.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n i j : ℕ, n ≤ 300 → 4 ≤ i → i ≤ 26 → Nat.log 2 n < 15000000 → i < j → j ≤ n/2 →
    j^3 < n^2 → ∃ p d : ℕ, p.Prime ∧ i ≤ p ∧ 0 < d ∧
      n%p^d < i%p^d ∧ n%p^d < j%p^d

def H2 : Prop :=
  ∀ n i j : ℕ, 300 < n → 4 ≤ i → i ≤ 26 → Nat.log 2 n < 15000000 → i < j → j ≤ n/2 →
    j^3 < n^2 → ∃ p d : ℕ, p.Prime ∧ i ≤ p ∧ 0 < d ∧
      n%p^d < i%p^d ∧ n%p^d < j%p^d

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n i j
  by_cases h : n ≤ 300
  · exact h1 n i j h
  · exact h2 n i j (Nat.lt_of_not_ge h)

end OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1_H1_R1
