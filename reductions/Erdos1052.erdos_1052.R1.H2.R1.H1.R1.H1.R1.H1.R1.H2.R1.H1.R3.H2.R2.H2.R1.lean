import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R2

/-!
Split H2 at a = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R2_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ (a : ℕ), a ≤ 300 → ∀ (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 5 →
    insert 37 ({5,7,11,13,19,31} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 38 → p ∈ insert 37 ({5,7,11,13,19,31} : Finset ℕ)) → False

def H2 : Prop :=
  ∀ (a : ℕ), 300 < a → ∀ (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 5 →
    insert 37 ({5,7,11,13,19,31} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 38 → p ∈ insert 37 ({5,7,11,13,19,31} : Finset ℕ)) → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R2.H2 := by
  intro h1 h2 a
  by_cases h : a ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R2_H2_R1
