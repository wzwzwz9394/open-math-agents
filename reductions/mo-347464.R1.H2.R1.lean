import OMAReductions.R_mo_347464_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_mo_347464_R1_H2_R1

open OMA.S_mo_347464

def H1 : Prop :=
  ∀ a b c d : ℕ, a ≤ 300 → 14 ≤ a → 14 ≤ b → 14 ≤ c → 14 ≤ d → Even a → Even b → Even c → Even d →
    (a ^ 2 + b ^ 2 - 2) * (c ^ 2 - 1) * (d ^ 2 - 1) =
      (c ^ 2 + d ^ 2 - 2) * (a ^ 2 - 1) * (b ^ 2 - 1) →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def H2 : Prop :=
  ∀ a b c d : ℕ, 300 < a → 14 ≤ a → 14 ≤ b → 14 ≤ c → 14 ≤ d → Even a → Even b → Even c → Even d →
    (a ^ 2 + b ^ 2 - 2) * (c ^ 2 - 1) * (d ^ 2 - 1) =
      (c ^ 2 + d ^ 2 - 2) * (a ^ 2 - 1) * (b ^ 2 - 1) →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem main : H1 → H2 → OMA.R_mo_347464_R1.H2 := by
  intro h1 h2 a b c d
  by_cases h : a ≤ 300
  · exact h1 a b c d h
  · exact h2 a b c d (Nat.lt_of_not_ge h)

end OMA.R_mo_347464_R1_H2_R1
