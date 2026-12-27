import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H1_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p a b c s t u x v y : ℕ, p ≤ 300 → p.Prime → 197 ≤ p →
    ¬ (2 * p + 1).Prime → ¬ (4 * p + 1).Prime → ¬ (8 * p + 1).Prime →
    ¬ (10 * p + 1).Prime → ¬ (14 * p + 1).Prime → ¬ (16 * p + 1).Prime →
    0 < b → b < a → a < c → a.Coprime b → a.Coprime c → b.Coprime c →
    ¬ p ∣ a * b * c → Odd a → Odd b → Even c →
    2 ≤ s → 2 * p + 1 ≤ t → Odd t → t % (2 * p) = 1 → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    0 < u → 2 * p + 1 ≤ x → Odd x → x % (2 * p) = 1 → u.Coprime x →
    (∀ q : ℕ, q.Prime → q ∣ x → 2 * p ∣ q - 1) →
    0 < v → 2 * p + 1 ≤ y → Odd y → y % (2 * p) = 1 → v.Coprime y →
    (∀ q : ℕ, q.Prime → q ∣ y → 2 * p ∣ q - 1) →
    Even s → Odd u → Odd v → 2 ^ p ∣ a + b →
    t < s ^ (p - 1) → (s ^ (p - 1)) ^ p ≤ 2 ^ (p - 1) * t ^ p →
    a + b = s ^ p → c = s * t → c - a = u ^ p → b = u * x → c - b = v ^ p → a = v * y →
    a ^ p + b ^ p ≠ c ^ p

def H2 : Prop :=
  ∀ p a b c s t u x v y : ℕ, 300 < p → p.Prime → 197 ≤ p →
    ¬ (2 * p + 1).Prime → ¬ (4 * p + 1).Prime → ¬ (8 * p + 1).Prime →
    ¬ (10 * p + 1).Prime → ¬ (14 * p + 1).Prime → ¬ (16 * p + 1).Prime →
    0 < b → b < a → a < c → a.Coprime b → a.Coprime c → b.Coprime c →
    ¬ p ∣ a * b * c → Odd a → Odd b → Even c →
    2 ≤ s → 2 * p + 1 ≤ t → Odd t → t % (2 * p) = 1 → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    0 < u → 2 * p + 1 ≤ x → Odd x → x % (2 * p) = 1 → u.Coprime x →
    (∀ q : ℕ, q.Prime → q ∣ x → 2 * p ∣ q - 1) →
    0 < v → 2 * p + 1 ≤ y → Odd y → y % (2 * p) = 1 → v.Coprime y →
    (∀ q : ℕ, q.Prime → q ∣ y → 2 * p ∣ q - 1) →
    Even s → Odd u → Odd v → 2 ^ p ∣ a + b →
    t < s ^ (p - 1) → (s ^ (p - 1)) ^ p ≤ 2 ^ (p - 1) * t ^ p →
    a + b = s ^ p → c = s * t → c - a = u ^ p → b = u * x → c - b = v ^ p → a = v * y →
    a ^ p + b ^ p ≠ c ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 p a b c s t u x v y
  by_cases h : p ≤ 300
  · exact h1 p a b c s t u x v y h
  · exact h2 p a b c s t u x v y (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H1_R1_H1_R1
