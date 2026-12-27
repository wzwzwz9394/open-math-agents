import OMAReductions.R_OeisA7406_conjecture_R2_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_OeisA7406_conjecture_R2_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ p t r : ℕ, p ≤ 300 → p.Prime → 2047 < p → 13 ≤ t →
    p ^ 3 ∣ OeisA7406.a t →
    p ^ 3 < 2 * t.factorial ^ 2 →
    r < p →
    (r = 0 ∨ p ∣ OeisA7406.a r) →
    ¬ p ^ 3 ∣ OeisA7406.a (t * p + r)

def H2 : Prop :=
  ∀ p t r : ℕ, 300 < p → p.Prime → 2047 < p → 13 ≤ t →
    p ^ 3 ∣ OeisA7406.a t →
    p ^ 3 < 2 * t.factorial ^ 2 →
    r < p →
    (r = 0 ∨ p ∣ OeisA7406.a r) →
    ¬ p ^ 3 ∣ OeisA7406.a (t * p + r)

theorem main : H1 → H2 → OMA.R_OeisA7406_conjecture_R2_H2_R1.H1 := by
  intro h1 h2 p t r
  by_cases h : p ≤ 300
  · exact h1 p t r h
  · exact h2 p t r (Nat.lt_of_not_ge h)

end OMA.R_OeisA7406_conjecture_R2_H2_R1_H1_R1
