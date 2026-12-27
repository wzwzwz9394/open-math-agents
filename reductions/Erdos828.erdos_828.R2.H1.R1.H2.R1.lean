import OMAReductions.R_Erdos828_erdos_828_R2_H1_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_Erdos828_erdos_828_R2_H1_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ a : ℕ, Odd a → a ≤ 300 → 1 < a → ∀ B : ℕ, ∃ m q d : ℕ,
    B < m ∧ Odd m ∧ q * d = m + a ∧ m.totient ∣ m + d ∧
    a < q + 1 ∧ Nat.Prime (q + 1) ∧ (∀ p ∈ m.primeFactors, p < q + 1)

def H2 : Prop :=
  ∀ a : ℕ, Odd a → 300 < a → 1 < a → ∀ B : ℕ, ∃ m q d : ℕ,
    B < m ∧ Odd m ∧ q * d = m + a ∧ m.totient ∣ m + d ∧
    a < q + 1 ∧ Nat.Prime (q + 1) ∧ (∀ p ∈ m.primeFactors, p < q + 1)

theorem main : H1 → H2 → OMA.R_Erdos828_erdos_828_R2_H1_R1.H2 := by
  intro h1 h2 a hg
  by_cases h : a ≤ 300
  · exact h1 a hg h
  · exact h2 a hg (Nat.lt_of_not_ge h)

end OMA.R_Erdos828_erdos_828_R2_H1_R1_H2_R1
