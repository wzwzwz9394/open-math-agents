import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2

/-!
Split the next-eleven residual case of Erdos1052 into three independent cases:
17 in P (seventeen_impossible), 17 not in P and 37 in P (next37), and
neither 17 nor 37 in P (next43).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1

def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 11 ({5,7} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 12 → p ∈ insert 11 ({5,7} : Finset ℕ)) →
    17 ∈ P → False

def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 11 ({5,7} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 12 → p ∈ insert 11 ({5,7} : Finset ℕ)) →
    17 ∉ P → 37 ∈ P → False

def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 →
    insert 11 ({5,7} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 12 → p ∈ insert 11 ({5,7} : Finset ℕ)) →
    17 ∉ P → 37 ∉ P → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2.H2 := by
  intro h1 h2 h3 a P hp large hP eq hq hmod pos neg
  by_cases h17 : 17 ∈ P
  · exact h1 a P hp large hP eq hq hmod pos neg h17
  · by_cases h37 : 37 ∈ P
    · exact h2 a P hp large hP eq hq hmod pos neg h17 h37
    · exact h3 a P hp large hP eq hq hmod pos neg h17 h37

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1
