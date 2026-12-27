import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H4_R1

/-!
Split H3 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ a b u t i j : ℕ, a ≤ 300 → 0 < a → 0 < b → 0 < u → 0 < t →
    a.Coprime b → a.Coprime (u * t ^ (i * j)) → b.Coprime (u * t ^ (i * j)) →
    i.Prime → Odd i → 5 ≤ i → j.Prime → Odd j → i < j → 7 ≤ j →
    7 ≤ u * t ^ (i * j) → 2 ≤ max a b → (∀ v : ℕ, 1 < v → ¬ v ^ (i * j) ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (i * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (i * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (i * j)))) →
    (Even a → b % 8 = (u * t ^ (i * j)) % 8 ∧ 32 ∣ (u * t ^ (i * j)) ^ 3 - b ^ j) →
    (Even b → a % 8 = (u * t ^ (i * j)) % 8 ∧ 128 ∣ (u * t ^ (i * j)) ^ 3 - a ^ i) →
    (Even (u * t ^ (i * j)) → 8 ∣ a + b ∧ 8 ∣ a ^ i + b ^ j ∧ 14 ≤ u * t ^ (i * j)) →
    (3 ∣ a → 27 ∣ (u * t ^ (i * j)) ^ 3 - b ^ j ∧ (b ^ j % 9 = 1 ∨ b ^ j % 9 = 8)) →
    (3 ∣ b → 27 ∣ (u * t ^ (i * j)) ^ 3 - a ^ i ∧ (a ^ i % 9 = 1 ∨ a ^ i % 9 = 8)) →
    (3 ∣ u * t ^ (i * j) → 27 ∣ a ^ i + b ^ j) →
    a ^ i + b ^ j ≠ (u * t ^ (i * j)) ^ 3

def H2 : Prop :=
  ∀ a b u t i j : ℕ, 300 < a → 0 < a → 0 < b → 0 < u → 0 < t →
    a.Coprime b → a.Coprime (u * t ^ (i * j)) → b.Coprime (u * t ^ (i * j)) →
    i.Prime → Odd i → 5 ≤ i → j.Prime → Odd j → i < j → 7 ≤ j →
    7 ≤ u * t ^ (i * j) → 2 ≤ max a b → (∀ v : ℕ, 1 < v → ¬ v ^ (i * j) ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (i * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (i * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (i * j)))) →
    (Even a → b % 8 = (u * t ^ (i * j)) % 8 ∧ 32 ∣ (u * t ^ (i * j)) ^ 3 - b ^ j) →
    (Even b → a % 8 = (u * t ^ (i * j)) % 8 ∧ 128 ∣ (u * t ^ (i * j)) ^ 3 - a ^ i) →
    (Even (u * t ^ (i * j)) → 8 ∣ a + b ∧ 8 ∣ a ^ i + b ^ j ∧ 14 ≤ u * t ^ (i * j)) →
    (3 ∣ a → 27 ∣ (u * t ^ (i * j)) ^ 3 - b ^ j ∧ (b ^ j % 9 = 1 ∨ b ^ j % 9 = 8)) →
    (3 ∣ b → 27 ∣ (u * t ^ (i * j)) ^ 3 - a ^ i ∧ (a ^ i % 9 = 1 ∨ a ^ i % 9 = 8)) →
    (3 ∣ u * t ^ (i * j) → 27 ∣ a ^ i + b ^ j) →
    a ^ i + b ^ j ≠ (u * t ^ (i * j)) ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H4_R1.H3 := by
  intro h1 h2 a b u t i j
  by_cases h : a ≤ 300
  · exact h1 a b u t i j h
  · exact h2 a b u t i j (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H4_R1_H3_R1
