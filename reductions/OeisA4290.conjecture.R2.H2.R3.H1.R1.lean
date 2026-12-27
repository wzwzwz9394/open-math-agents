import OMAReductions.R_OeisA4290_conjecture_R2_H2_R3

/-!
Split H1 at t = 300.
-/

namespace OMA.R_OeisA4290_conjecture_R2_H2_R3_H1_R1

open Finset

def H1 : Prop :=
  ∀ t e d : ℕ, t ≤ 300 → e ≤ 3 → 0 < 9*t+e → 2^e*10^t < d → d.Coprime 10 →
    d < 10^(9*t+e) → (9*t+e ≠ 18 ∨ 999 < d) →
    ∃ j : ℕ, 0 < j ∧ j < d ∧
      (∀ i < 9*t+e, 10^(9*t+e)*j / d / 10^i % 10 ≤ 8) ∧
      ∃ i < 9*t+e, 10^(9*t+e)*j / d / 10^i % 10 < 8

def H2 : Prop :=
  ∀ t e d : ℕ, 300 < t → e ≤ 3 → 0 < 9*t+e → 2^e*10^t < d → d.Coprime 10 →
    d < 10^(9*t+e) → (9*t+e ≠ 18 ∨ 999 < d) →
    ∃ j : ℕ, 0 < j ∧ j < d ∧
      (∀ i < 9*t+e, 10^(9*t+e)*j / d / 10^i % 10 ≤ 8) ∧
      ∃ i < 9*t+e, 10^(9*t+e)*j / d / 10^i % 10 < 8

theorem main : H1 → H2 → OMA.R_OeisA4290_conjecture_R2_H2_R3.H1 := by
  intro h1 h2 t e d
  by_cases h : t ≤ 300
  · exact h1 t e d h
  · exact h2 t e d (Nat.lt_of_not_ge h)

end OMA.R_OeisA4290_conjecture_R2_H2_R3_H1_R1
