import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1_H2_R1

/-!
Split H1 at a = 0.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a b c : ℤ, a ≤ 0 → IsCoprime a b → IsCoprime a c → IsCoprime b c → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a ^ 3 + b ^ 4 ≠ c ^ 5

def H2 : Prop :=
  ∀ a b c : ℤ, 0 < a → IsCoprime a b → IsCoprime a c → IsCoprime b c → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a ^ 3 + b ^ 4 ≠ c ^ 5

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 a b c
  rcases le_or_gt a 0 with hle | hgt
  · exact h1 a b c hle
  · exact h2 a b c hgt

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H4_R1_H2_R1_H1_R1
