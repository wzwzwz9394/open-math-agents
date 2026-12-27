import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H1_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p a b c s t : ℕ, p ≤ 300 → p.Prime → 11 ≤ p → 0 < a → 0 < b → a ≠ b → a < c → a.Coprime b →
    p ∣ b → ¬ p ∣ a → ¬ p ∣ c → ¬ p ∣ a + b → p ^ (p - 1) ∣ c - a →
    2 ≤ s → 2 * p + 1 ≤ t → Odd t → t % (2 * p) = 1 →
    s.Coprime t → a.Coprime s → b.Coprime s → ¬ p ∣ s → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    t < s ^ (p - 1) → (s ^ (p - 1)) ^ p ≤ 2 ^ (p - 1) * t ^ p →
    Odd a → Odd b → Even s → 2 ^ p ∣ a + b → 2048 ∣ a + b →
    a + b = s ^ p → c = s * t → (a ^ p + b ^ p) / (a + b) ≠ t ^ p

def H2 : Prop :=
  ∀ p a b c s t : ℕ, 300 < p → p.Prime → 11 ≤ p → 0 < a → 0 < b → a ≠ b → a < c → a.Coprime b →
    p ∣ b → ¬ p ∣ a → ¬ p ∣ c → ¬ p ∣ a + b → p ^ (p - 1) ∣ c - a →
    2 ≤ s → 2 * p + 1 ≤ t → Odd t → t % (2 * p) = 1 →
    s.Coprime t → a.Coprime s → b.Coprime s → ¬ p ∣ s → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    t < s ^ (p - 1) → (s ^ (p - 1)) ^ p ≤ 2 ^ (p - 1) * t ^ p →
    Odd a → Odd b → Even s → 2 ^ p ∣ a + b → 2048 ∣ a + b →
    a + b = s ^ p → c = s * t → (a ^ p + b ^ p) / (a + b) ≠ t ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 p a b c s t
  by_cases h : p ≤ 300
  · exact h1 p a b c s t h
  · exact h2 p a b c s t (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H1_R1_H2_R1_H1_R1
