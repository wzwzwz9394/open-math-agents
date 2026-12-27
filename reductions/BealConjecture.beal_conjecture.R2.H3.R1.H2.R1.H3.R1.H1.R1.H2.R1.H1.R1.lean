import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a t c : ℕ, a ≤ 300 → 0 < t → 0 < c → t ^ 2 < a → 19 ≤ a →
    a.Coprime t → c.Coprime t → a.Coprime c → ¬ 3 ∣ t →
    a % 24 = 19 → t % 2 = 0 → c % 2 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ a → p % 6 = 1) →
    t ^ 10 + 3 * c ^ 2 ≠ a ^ 5

def H2 : Prop :=
  ∀ a t c : ℕ, 300 < a → 0 < t → 0 < c → t ^ 2 < a → 19 ≤ a →
    a.Coprime t → c.Coprime t → a.Coprime c → ¬ 3 ∣ t →
    a % 24 = 19 → t % 2 = 0 → c % 2 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ a → p % 6 = 1) →
    t ^ 10 + 3 * c ^ 2 ≠ a ^ 5

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 a t c
  by_cases h : a ≤ 300
  · exact h1 a t c h
  · exact h2 a t c (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
