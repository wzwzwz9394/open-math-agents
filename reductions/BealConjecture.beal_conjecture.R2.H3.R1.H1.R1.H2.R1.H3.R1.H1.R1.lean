import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1

/-!
Split H1 at u = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ u t c : ℕ, u ≤ 300 → 7 ≤ u → 0 < t → t % 2 = 1 →
    u.Coprime t → c.Coprime u → c.Coprime t →
    u % 8 = 7 → c % 2 = 1 → 512 ∣ c ^ 2 + u ^ 5 →
    c ^ 2 + u ^ 5 ≠ 512 * t ^ 10

def H2 : Prop :=
  ∀ u t c : ℕ, 300 < u → 7 ≤ u → 0 < t → t % 2 = 1 →
    u.Coprime t → c.Coprime u → c.Coprime t →
    u % 8 = 7 → c % 2 = 1 → 512 ∣ c ^ 2 + u ^ 5 →
    c ^ 2 + u ^ 5 ≠ 512 * t ^ 10

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 u t c
  by_cases h : u ≤ 300
  · exact h1 u t c h
  · exact h2 u t c (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
