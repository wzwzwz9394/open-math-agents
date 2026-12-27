import OMAReductions.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R1_H2_R1

open DiophantineTuple

def H1 : Prop :=
  ∀ a b c d e r s t d_minus : ℕ, a ≤ 300 → 0 < a → a < b → 3 ≤ b → 2 ≤ r →
    a * b + 1 = r ^ 2 → a * c + 1 = s ^ 2 → b * c + 1 = t ^ 2 →
    a + b + 2 * r < c →
    d = a + b + c + 2 * a * b * c + 2 * r * s * t →
    120 ≤ d →
    c + d + 2 * (c * r + s * t) ≤ e →
    4 ∣ e →
    0 < d_minus → d_minus < c →
    d_minus * d = (c - a - b - 2 * r) * (c - a - b + 2 * r) →
    IsIntegralDiophantineTuple {d_minus, a, b, c} →
    ¬ IsIntegralDiophantineTuple {a, b, c, d, e}

def H2 : Prop :=
  ∀ a b c d e r s t d_minus : ℕ, 300 < a → 0 < a → a < b → 3 ≤ b → 2 ≤ r →
    a * b + 1 = r ^ 2 → a * c + 1 = s ^ 2 → b * c + 1 = t ^ 2 →
    a + b + 2 * r < c →
    d = a + b + c + 2 * a * b * c + 2 * r * s * t →
    120 ≤ d →
    c + d + 2 * (c * r + s * t) ≤ e →
    4 ∣ e →
    0 < d_minus → d_minus < c →
    d_minus * d = (c - a - b - 2 * r) * (c - a - b + 2 * r) →
    IsIntegralDiophantineTuple {d_minus, a, b, c} →
    ¬ IsIntegralDiophantineTuple {a, b, c, d, e}

theorem main : H1 → H2 → OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R1.H2 := by
  intro h1 h2 a b c d e r s t d_minus
  by_cases h : a ≤ 300
  · exact h1 a b c d e r s t d_minus h
  · exact h2 a b c d e r s t d_minus (Nat.lt_of_not_ge h)

end OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R1_H2_R1
