import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1

/-!
Split H3 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ a b c j u v : ℕ, a ≤ 300 → 0 < a → 0 < b → b < c → a.Coprime b → a.Coprime c → b.Coprime c →
    j.Prime → Odd j → 5 ≤ j →
    0 < u → 0 < v → Odd v → ¬ j ∣ v → u.Coprime v →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = c % 8 ∧ b ^ j % 16 = c ^ j % 16) →
    (Even b → c % 16 = 1) →
    (Even c → b % 16 = 15) →
    ((¬ j ∣ a ∧ u * v = a ∧ c - b = u ^ 4 ∧
        (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = v ^ 4) ∨
      (j ∣ a ∧ j * u * v = a ∧ c - b = j ^ 3 * u ^ 4 ∧
        (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = j * v ^ 4)) →
    a ^ 4 + b ^ j ≠ c ^ j

def H2 : Prop :=
  ∀ a b c j u v : ℕ, 300 < a → 0 < a → 0 < b → b < c → a.Coprime b → a.Coprime c → b.Coprime c →
    j.Prime → Odd j → 5 ≤ j →
    0 < u → 0 < v → Odd v → ¬ j ∣ v → u.Coprime v →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = c % 8 ∧ b ^ j % 16 = c ^ j % 16) →
    (Even b → c % 16 = 1) →
    (Even c → b % 16 = 15) →
    ((¬ j ∣ a ∧ u * v = a ∧ c - b = u ^ 4 ∧
        (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = v ^ 4) ∨
      (j ∣ a ∧ j * u * v = a ∧ c - b = j ^ 3 * u ^ 4 ∧
        (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = j * v ^ 4)) →
    a ^ 4 + b ^ j ≠ c ^ j

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 a b c j u v
  by_cases h : a ≤ 300
  · exact h1 a b c j u v h
  · exact h2 a b c j u v (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H3_R1
