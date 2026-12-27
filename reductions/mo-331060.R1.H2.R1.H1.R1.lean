import OMAReductions.R_mo_331060_R1_H2_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_mo_331060_R1_H2_R1_H1_R1

open OMA.S_mo_331060

def H1 : Prop :=
  ∀ a b c d r : ℕ, a ≤ 300 → 0 < a → a < b → b < c → c < d →
    a*b = r^2+1 → c = a+b+2*r → 4*b*c < d →
    IsSquare (a*c-1) → IsSquare (b*c-1) →
    IsSquare (a*d-1) → IsSquare (b*d-1) → IsSquare (c*d-1) → False

def H2 : Prop :=
  ∀ a b c d r : ℕ, 300 < a → 0 < a → a < b → b < c → c < d →
    a*b = r^2+1 → c = a+b+2*r → 4*b*c < d →
    IsSquare (a*c-1) → IsSquare (b*c-1) →
    IsSquare (a*d-1) → IsSquare (b*d-1) → IsSquare (c*d-1) → False

theorem main : H1 → H2 → OMA.R_mo_331060_R1_H2_R1.H1 := by
  intro h1 h2 a b c d r
  by_cases h : a ≤ 300
  · exact h1 a b c d r h
  · exact h2 a b c d r (Nat.lt_of_not_ge h)

end OMA.R_mo_331060_R1_H2_R1_H1_R1
