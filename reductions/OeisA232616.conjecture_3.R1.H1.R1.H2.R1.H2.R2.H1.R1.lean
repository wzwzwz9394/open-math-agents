import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R1_H2_R2

/-!
Split H1 at base = 300.
-/

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ base root exponent : ℕ, base ≤ 300 → 1 < base → 1 < root → 1 < exponent → ¬ 2 ∣ exponent →
    Odd base → (base + exponent) % 4 = 0 → ¬ IsSquare base → base % 4 = 3 →
    ((base + exponent) % 3 = 0 ∨ (base + exponent) % 3 = 1) →
    ((base + exponent) % 5 = 0 ∨ (base + exponent) % 5 = 1 ∨ (base + exponent) % 5 = 4) →
    base.Coprime exponent → ¬ IsSquare exponent → IsSquare (base : ZMod exponent) →
    IsSquare (exponent : ZMod base) → base ^ exponent + exponent ≠ root ^ 2

def H2 : Prop :=
  ∀ base root exponent : ℕ, 300 < base → 1 < base → 1 < root → 1 < exponent → ¬ 2 ∣ exponent →
    Odd base → (base + exponent) % 4 = 0 → ¬ IsSquare base → base % 4 = 3 →
    ((base + exponent) % 3 = 0 ∨ (base + exponent) % 3 = 1) →
    ((base + exponent) % 5 = 0 ∨ (base + exponent) % 5 = 1 ∨ (base + exponent) % 5 = 4) →
    base.Coprime exponent → ¬ IsSquare exponent → IsSquare (base : ZMod exponent) →
    IsSquare (exponent : ZMod base) → base ^ exponent + exponent ≠ root ^ 2

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 base root exponent
  by_cases h : base ≤ 300
  · exact h1 base root exponent h
  · exact h2 base root exponent (Nat.lt_of_not_ge h)

end OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H2_R1_H2_R2_H1_R1
