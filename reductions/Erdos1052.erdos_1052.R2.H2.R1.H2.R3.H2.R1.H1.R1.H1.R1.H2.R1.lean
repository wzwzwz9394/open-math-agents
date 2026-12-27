import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R1_H1_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R1_H1_R1_H2_R1

open scoped BigOperators Classical

def H1 : Prop :=
  ∀ q k₀ j : ℕ, q ≤ 300 → q.Prime → 5 ≤ q → q % 4 = 1 → 3 ≤ k₀ → 1 ≤ j →
    2 ^ (k₀ - 1) < q ^ j → 2 * q ^ j < 3 * 2 ^ (k₀ - 1) →
    {a : ℕ | Even a ∧ k₀ ≤ a ∧ 5 ≤ a ∧ ¬ 3 ∣ 2 ^ a + 1 ∧ q ∣ 2 ^ a + 1 ∧
      (2 ^ a + 1).factorization q = j ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        (3 ∈ S' → ∀ p ∈ S', p = 3 ∨ 11 ≤ p) ∧
        (∀ c : ℕ, c.Prime → c ∣ ordCompl[q] (2 ^ a + 1) → c ∈ S' ∧ ∀ p ∈ S', ¬ c ∣ 1 + p) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        2 * ∏ p ∈ S', (1 + p) < 3 * ∏ p ∈ S', p ∧
        ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p}.Finite

def H2 : Prop :=
  ∀ q k₀ j : ℕ, 300 < q → q.Prime → 5 ≤ q → q % 4 = 1 → 3 ≤ k₀ → 1 ≤ j →
    2 ^ (k₀ - 1) < q ^ j → 2 * q ^ j < 3 * 2 ^ (k₀ - 1) →
    {a : ℕ | Even a ∧ k₀ ≤ a ∧ 5 ≤ a ∧ ¬ 3 ∣ 2 ^ a + 1 ∧ q ∣ 2 ^ a + 1 ∧
      (2 ^ a + 1).factorization q = j ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) ∧
        (3 ∈ S' → ∀ p ∈ S', p = 3 ∨ 11 ≤ p) ∧
        (∀ c : ℕ, c.Prime → c ∣ ordCompl[q] (2 ^ a + 1) → c ∈ S' ∧ ∀ p ∈ S', ¬ c ∣ 1 + p) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        2 * ∏ p ∈ S', (1 + p) < 3 * ∏ p ∈ S', p ∧
        ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * ∏ p ∈ S', p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 q k₀ j
  by_cases h : q ≤ 300
  · exact h1 q k₀ j h
  · exact h2 q k₀ j (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H1_R1_H1_R1_H2_R1
