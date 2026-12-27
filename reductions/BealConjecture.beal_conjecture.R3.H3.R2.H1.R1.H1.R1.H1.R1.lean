import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H1_R1_H1_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p a b c s t : ℕ, p ≤ 300 → p.Prime → 11 ≤ p → 0 < b → b < a → a.Coprime b →
    p ∣ c → p ∣ a + b → ¬ p ∣ a → ¬ p ∣ b →
    0 < s → 2 * p + 1 ≤ t → Odd t → t % (2 * p) = 1 →
    s.Coprime t → a.Coprime s → b.Coprime s → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    p * t ^ p < (p ^ (p - 1) * s ^ p) ^ (p - 1) →
    (p ^ (p - 1) * s ^ p) ^ (p - 1) ≤ 2 ^ (p - 1) * (p * t ^ p) →
    Odd a → Odd b → Even s → 2 ^ p ∣ a + b → 2048 ∣ a + b →
    a + b = p ^ (p - 1) * s ^ p → c = p * s * t → (a ^ p + b ^ p) / (a + b) ≠ p * t ^ p

def H2 : Prop :=
  ∀ p a b c s t : ℕ, 300 < p → p.Prime → 11 ≤ p → 0 < b → b < a → a.Coprime b →
    p ∣ c → p ∣ a + b → ¬ p ∣ a → ¬ p ∣ b →
    0 < s → 2 * p + 1 ≤ t → Odd t → t % (2 * p) = 1 →
    s.Coprime t → a.Coprime s → b.Coprime s → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    p * t ^ p < (p ^ (p - 1) * s ^ p) ^ (p - 1) →
    (p ^ (p - 1) * s ^ p) ^ (p - 1) ≤ 2 ^ (p - 1) * (p * t ^ p) →
    Odd a → Odd b → Even s → 2 ^ p ∣ a + b → 2048 ∣ a + b →
    a + b = p ^ (p - 1) * s ^ p → c = p * s * t → (a ^ p + b ^ p) / (a + b) ≠ p * t ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 p a b c s t
  by_cases h : p ≤ 300
  · exact h1 p a b c s t h
  · exact h2 p a b c s t (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H1_R1_H1_R1_H1_R1
