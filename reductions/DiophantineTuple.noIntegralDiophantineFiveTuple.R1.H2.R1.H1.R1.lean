import OMAReductions.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H2_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H2_R1_H1_R1

open DiophantineTuple

def H1 : Prop :=
  ∀ a b c d e r z : ℕ, a ≤ 300 → 0 < a → a < b → 3 ≤ b → 2 ≤ r → 0 < z →
    a * b + 1 = r ^ 2 → c * d + 1 = z ^ 2 →
    c = a + b + 2 * r →
    b + c + 2 * (b + r) ≤ d →
    d ≠ 4 * r * (a + r) * (b + r) →
    c + d + 2 * z ≤ e →
    3 ≤ (({a, b, c, d, e} : Finset ℕ).filter (fun x => 4 ∣ x)).card →
    3 ≤ (({a, b, c, d, e} : Finset ℕ).filter (fun x => 3 ∣ x)).card →
    ¬ IsIntegralDiophantineTuple {a, b, c, d, e}

def H2 : Prop :=
  ∀ a b c d e r z : ℕ, 300 < a → 0 < a → a < b → 3 ≤ b → 2 ≤ r → 0 < z →
    a * b + 1 = r ^ 2 → c * d + 1 = z ^ 2 →
    c = a + b + 2 * r →
    b + c + 2 * (b + r) ≤ d →
    d ≠ 4 * r * (a + r) * (b + r) →
    c + d + 2 * z ≤ e →
    3 ≤ (({a, b, c, d, e} : Finset ℕ).filter (fun x => 4 ∣ x)).card →
    3 ≤ (({a, b, c, d, e} : Finset ℕ).filter (fun x => 3 ∣ x)).card →
    ¬ IsIntegralDiophantineTuple {a, b, c, d, e}

theorem main : H1 → H2 → OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H2_R1.H1 := by
  intro h1 h2 a b c d e r z
  by_cases h : a ≤ 300
  · exact h1 a b c d e r z h
  · exact h2 a b c d e r z (Nat.lt_of_not_ge h)

end OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H2_R1_H1_R1
