import OMAReductions.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n p q a b : ℕ, n ≤ 300 → 15000000 ≤ Nat.log 2 n → (p = 2 ∧ q = 3 ∨ p = 3 ∧ q = 2) →
    (∃ r : ℕ, r < 4 ∧ p^a ∣ n-r) → (∃ s : ℕ, s < 4 ∧ q^b ∣ n-s) →
    ((p^a)^5 * (q^b)^4)^100 ≤ n^699

def H2 : Prop :=
  ∀ n p q a b : ℕ, 300 < n → 15000000 ≤ Nat.log 2 n → (p = 2 ∧ q = 3 ∨ p = 3 ∧ q = 2) →
    (∃ r : ℕ, r < 4 ∧ p^a ∣ n-r) → (∃ s : ℕ, s < 4 ∧ q^b ∣ n-s) →
    ((p^a)^5 * (q^b)^4)^100 ≤ n^699

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n p q a b
  by_cases h : n ≤ 300
  · exact h1 n p q a b h
  · exact h2 n p q a b (Nat.lt_of_not_ge h)

end OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1_H2_R1
