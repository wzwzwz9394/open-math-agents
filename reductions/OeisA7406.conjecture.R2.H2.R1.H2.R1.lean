import OMAReductions.R_OeisA7406_conjecture_R2_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_OeisA7406_conjecture_R2_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (p : ℕ), p ≤ 300 → ∀ [Fact p.Prime] (t r : ℕ), 2047 < p → 12 ≤ t →
    p ^ 2 ∣ OeisA7406.a t → ¬ p ^ 3 ∣ OeisA7406.a t →
    p ^ 2 < 2 * t.factorial ^ 2 →
    1 ≤ r → r < (p - 1) / 2 →
    ¬ p ∣ OeisA7406.a r → ¬ p ∣ OeisA7406.a (p - 1 - r) →
    (((∑ k ∈ Icc 1 t, (1 : ℚ) / (k : ℚ) ^ 2) / (p : ℚ) ^ 2 : ℚ) : ZMod p) +
      (∑ k ∈ Icc 1 r, ((k : ZMod p)⁻¹) ^ 2) = 0 →
    ¬ p ^ 3 ∣ OeisA7406.a (t * p + r)

def H2 : Prop :=
  ∀ (p : ℕ), 300 < p → ∀ [Fact p.Prime] (t r : ℕ), 2047 < p → 12 ≤ t →
    p ^ 2 ∣ OeisA7406.a t → ¬ p ^ 3 ∣ OeisA7406.a t →
    p ^ 2 < 2 * t.factorial ^ 2 →
    1 ≤ r → r < (p - 1) / 2 →
    ¬ p ∣ OeisA7406.a r → ¬ p ∣ OeisA7406.a (p - 1 - r) →
    (((∑ k ∈ Icc 1 t, (1 : ℚ) / (k : ℚ) ^ 2) / (p : ℚ) ^ 2 : ℚ) : ZMod p) +
      (∑ k ∈ Icc 1 r, ((k : ZMod p)⁻¹) ^ 2) = 0 →
    ¬ p ^ 3 ∣ OeisA7406.a (t * p + r)

theorem main : H1 → H2 → OMA.R_OeisA7406_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_OeisA7406_conjecture_R2_H2_R1_H2_R1
