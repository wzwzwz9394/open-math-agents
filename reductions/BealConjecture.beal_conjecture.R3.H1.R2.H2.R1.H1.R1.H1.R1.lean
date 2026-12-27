import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H1_R1

/-!
Split H1 at j = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ j r₀ s v x y : ℕ, j ≤ 300 → j.Prime → Odd j → 5 ≤ j →
    0 < r₀ → 0 < s → 0 < v → 0 < x → 0 < y →
    s ^ 2 < v → 17 ≤ v → 2 * j + 1 ≤ r₀ →
    Odd s → Odd v → v % 8 = 1 → s ^ 2 % 16 = v % 16 →
    (∀ q : ℕ, q.Prime → q ∣ v → q % 4 = 1) →
    2 ^ (2 * j - 6) ∣ v - s ^ 2 → (7 ≤ j → 256 ∣ v - s ^ 2) →
    (2 * r₀).Coprime s → s.Coprime v → r₀.Coprime v →
    x.Coprime y → Odd y → ¬ j ∣ y → 2 * j + 1 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % (2 * j) = 1) → y % (2 * j) = 1 →
    ((¬ j ∣ r₀ ∧ r₀ = x * y ∧ v = s ^ 2 + 2 ^ (2 * j - 6) * x ^ (2 * j) ∧
        (∑ k ∈ Finset.range j, v ^ k * (s ^ 2) ^ (j - 1 - k)) = y ^ (2 * j)) ∨
      (j ∣ r₀ ∧ r₀ = j * x * y ∧
        v = s ^ 2 + 2 ^ (2 * j - 6) * j ^ (2 * j - 1) * x ^ (2 * j) ∧
        (∑ k ∈ Finset.range j, v ^ k * (s ^ 2) ^ (j - 1 - k)) = j * y ^ (2 * j))) →
    (s ^ 2) ^ j + 2 ^ (2 * j - 6) * (r₀ ^ 2) ^ j ≠ v ^ j

def H2 : Prop :=
  ∀ j r₀ s v x y : ℕ, 300 < j → j.Prime → Odd j → 5 ≤ j →
    0 < r₀ → 0 < s → 0 < v → 0 < x → 0 < y →
    s ^ 2 < v → 17 ≤ v → 2 * j + 1 ≤ r₀ →
    Odd s → Odd v → v % 8 = 1 → s ^ 2 % 16 = v % 16 →
    (∀ q : ℕ, q.Prime → q ∣ v → q % 4 = 1) →
    2 ^ (2 * j - 6) ∣ v - s ^ 2 → (7 ≤ j → 256 ∣ v - s ^ 2) →
    (2 * r₀).Coprime s → s.Coprime v → r₀.Coprime v →
    x.Coprime y → Odd y → ¬ j ∣ y → 2 * j + 1 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % (2 * j) = 1) → y % (2 * j) = 1 →
    ((¬ j ∣ r₀ ∧ r₀ = x * y ∧ v = s ^ 2 + 2 ^ (2 * j - 6) * x ^ (2 * j) ∧
        (∑ k ∈ Finset.range j, v ^ k * (s ^ 2) ^ (j - 1 - k)) = y ^ (2 * j)) ∨
      (j ∣ r₀ ∧ r₀ = j * x * y ∧
        v = s ^ 2 + 2 ^ (2 * j - 6) * j ^ (2 * j - 1) * x ^ (2 * j) ∧
        (∑ k ∈ Finset.range j, v ^ k * (s ^ 2) ^ (j - 1 - k)) = j * y ^ (2 * j))) →
    (s ^ 2) ^ j + 2 ^ (2 * j - 6) * (r₀ ^ 2) ^ j ≠ v ^ j

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 j r₀ s v x y
  by_cases h : j ≤ 300
  · exact h1 j r₀ s v x y h
  · exact h2 j r₀ s v x y (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H1_R1_H1_R1
