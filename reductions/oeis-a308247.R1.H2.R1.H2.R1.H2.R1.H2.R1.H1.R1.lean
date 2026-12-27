import OMAReductions.R_oeis_a308247_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- PROVENANCE by Jay Trotter

/-!
Split the `(32, 51292187)` coverage range `0 < d < 51292187` into four disjoint
sub-ranges at multiples of 30 (`12823050`, `25646100`, `38469150`).
Together they cover every `d` in `(0, 51292187)` for the bounded 31-smooth
difference step.
-/

namespace OMA.R_oeis_a308247_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- First quarter: `0 < d < 12823050`. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d < 12823050 →
    (∀ p < 32, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers 32, ∃ y ∈ Nat.smoothNumbers 32, x = y + d ∧ x ≤ 4096 * 51292187

/-- Second quarter: `12823050 ≤ d < 25646100`. -/
def H2 : Prop :=
  ∀ d : ℕ, 12823050 ≤ d → d < 25646100 →
    (∀ p < 32, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers 32, ∃ y ∈ Nat.smoothNumbers 32, x = y + d ∧ x ≤ 4096 * 51292187

/-- Third quarter: `25646100 ≤ d < 38469150`. -/
def H3 : Prop :=
  ∀ d : ℕ, 25646100 ≤ d → d < 38469150 →
    (∀ p < 32, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers 32, ∃ y ∈ Nat.smoothNumbers 32, x = y + d ∧ x ≤ 4096 * 51292187

/-- Fourth quarter: `38469150 ≤ d < 51292187`. -/
def H4 : Prop :=
  ∀ d : ℕ, 38469150 ≤ d → d < 51292187 →
    (∀ p < 32, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers 32, ∃ y ∈ Nat.smoothNumbers 32, x = y + d ∧ x ≤ 4096 * 51292187

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a308247_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 d hd hlt hrough
  by_cases c1 : d < 12823050
  · exact h1 d hd c1 hrough
  · by_cases c2 : d < 25646100
    · exact h2 d (Nat.le_of_not_lt c1) c2 hrough
    · by_cases c3 : d < 38469150
      · exact h3 d (Nat.le_of_not_lt c2) c3 hrough
      · exact h4 d (Nat.le_of_not_lt c3) hlt hrough

end OMA.R_oeis_a308247_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
