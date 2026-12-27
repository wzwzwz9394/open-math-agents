import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ a b c i j u v : ℕ, a ≤ 300 → 0 < a → 0 < b → 0 < c → a < c → a.Coprime b →
    (i.Prime ∧ Odd i ∧ 3 ≤ i) → (j.Prime ∧ Odd j ∧ 5 ≤ j) → i < j →
    (a.Coprime c ∧ b.Coprime c) → (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = c % 8) → (Even b → a % 8 = c % 8 ∧ a ^ i % 32 = c ^ i % 32) →
    (Even c → 8 ∣ a + b) → (a + b) % 3 = c % 3 →
    0 < u → 0 < v → u.Coprime v → ¬ i ∣ v →
    (∀ q : ℕ, q.Prime → q ∣ v → 2 * i ∣ q - 1) → v % (2 * i) = 1 →
    ((¬ i ∣ b ∧ b = u * v ∧ ¬ i ∣ u ∧ c - a = u ^ j ∧
        ∑ k ∈ Finset.range i, c ^ k * a ^ (i - 1 - k) = v ^ j) ∨
     (i ∣ b ∧ b = i * u * v ∧ c - a = i ^ (j - 1) * u ^ j ∧
        ∑ k ∈ Finset.range i, c ^ k * a ^ (i - 1 - k) = i * v ^ j)) →
    a ^ i + b ^ j ≠ c ^ i

def H2 : Prop :=
  ∀ a b c i j u v : ℕ, 300 < a → 0 < a → 0 < b → 0 < c → a < c → a.Coprime b →
    (i.Prime ∧ Odd i ∧ 3 ≤ i) → (j.Prime ∧ Odd j ∧ 5 ≤ j) → i < j →
    (a.Coprime c ∧ b.Coprime c) → (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = c % 8) → (Even b → a % 8 = c % 8 ∧ a ^ i % 32 = c ^ i % 32) →
    (Even c → 8 ∣ a + b) → (a + b) % 3 = c % 3 →
    0 < u → 0 < v → u.Coprime v → ¬ i ∣ v →
    (∀ q : ℕ, q.Prime → q ∣ v → 2 * i ∣ q - 1) → v % (2 * i) = 1 →
    ((¬ i ∣ b ∧ b = u * v ∧ ¬ i ∣ u ∧ c - a = u ^ j ∧
        ∑ k ∈ Finset.range i, c ^ k * a ^ (i - 1 - k) = v ^ j) ∨
     (i ∣ b ∧ b = i * u * v ∧ c - a = i ^ (j - 1) * u ^ j ∧
        ∑ k ∈ Finset.range i, c ^ k * a ^ (i - 1 - k) = i * v ^ j)) →
    a ^ i + b ^ j ≠ c ^ i

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 a b c i j u v
  by_cases h : a ≤ 300
  · exact h1 a b c i j u v h
  · exact h2 a b c i j u v (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R1_H1_R1
