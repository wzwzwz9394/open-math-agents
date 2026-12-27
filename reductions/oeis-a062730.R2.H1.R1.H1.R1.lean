import OMAReductions.R_oeis_a062730_R2_H1_R1

/-!
Split H1 at r = 300.
-/

namespace OMA.R_oeis_a062730_R2_H1_R1_H1_R1

open OMA.S_oeis_a062730

def H1 : Prop :=
  ∀ r i d : ℕ, r ≤ 300 → 24 ≤ r → 7 ≤ d → Even d → 2*(i+2*d) ≤ r →
    d*(r-(i+d)-(i+2*d)) < i+2*d →
    2*r.choose (i+d) = r.choose i + r.choose (i+2*d) →
    IsSquare (r+2) ∨ IsSquare (r+4)

def H2 : Prop :=
  ∀ r i d : ℕ, 300 < r → 24 ≤ r → 7 ≤ d → Even d → 2*(i+2*d) ≤ r →
    d*(r-(i+d)-(i+2*d)) < i+2*d →
    2*r.choose (i+d) = r.choose i + r.choose (i+2*d) →
    IsSquare (r+2) ∨ IsSquare (r+4)

theorem main : H1 → H2 → OMA.R_oeis_a062730_R2_H1_R1.H1 := by
  intro h1 h2 r i d
  by_cases h : r ≤ 300
  · exact h1 r i d h
  · exact h2 r i d (Nat.lt_of_not_ge h)

end OMA.R_oeis_a062730_R2_H1_R1_H1_R1
