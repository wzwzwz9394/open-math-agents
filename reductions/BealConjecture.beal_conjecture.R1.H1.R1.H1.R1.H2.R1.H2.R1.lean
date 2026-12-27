import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p a b c : ℕ, p ≤ 300 → p.Prime → 11 ≤ p → 0 < a → 0 < b → 0 < c →
    a.Coprime b → a.Coprime c → b.Coprime c → 2 ∣ a * b * c →
    p ∣ a → ¬ p ∣ b → ¬ p ∣ c → b < c → p ∣ c - b →
    (∃ s v : ℕ, 0 < s ∧ 0 < v ∧ a + b = s ^ p ∧ c = a + v ^ p ∧ s ∣ c ∧ v ∣ b) →
    a ^ p + b ^ p ≠ c ^ p

def H2 : Prop :=
  ∀ p a b c : ℕ, 300 < p → p.Prime → 11 ≤ p → 0 < a → 0 < b → 0 < c →
    a.Coprime b → a.Coprime c → b.Coprime c → 2 ∣ a * b * c →
    p ∣ a → ¬ p ∣ b → ¬ p ∣ c → b < c → p ∣ c - b →
    (∃ s v : ℕ, 0 < s ∧ 0 < v ∧ a + b = s ^ p ∧ c = a + v ^ p ∧ s ∣ c ∧ v ∣ b) →
    a ^ p + b ^ p ≠ c ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p a b c
  by_cases h : p ≤ 300
  · exact h1 p a b c h
  · exact h2 p a b c (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1
