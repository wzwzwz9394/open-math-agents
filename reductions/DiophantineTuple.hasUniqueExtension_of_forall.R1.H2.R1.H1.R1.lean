import OMAReductions.R_DiophantineTuple_hasUniqueExtension_of_forall_R1_H2_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1_H2_R1_H1_R1

open DiophantineTuple

def H1 : Prop :=
  ∀ a b c n : ℕ, a ≤ 300 → 0 < a → a < b → b < c →
    IsSquare (b*a+1) → IsSquare (c*a+1) → IsSquare (b*c+1) →
    4 ≤ n →
    64*a^2*b^2*c^3 < (b-a)^2 * (regularExtension b c)^[n] a →
    ¬ IsSquare (a * (regularExtension b c)^[n] a + 1)

def H2 : Prop :=
  ∀ a b c n : ℕ, 300 < a → 0 < a → a < b → b < c →
    IsSquare (b*a+1) → IsSquare (c*a+1) → IsSquare (b*c+1) →
    4 ≤ n →
    64*a^2*b^2*c^3 < (b-a)^2 * (regularExtension b c)^[n] a →
    ¬ IsSquare (a * (regularExtension b c)^[n] a + 1)

theorem main : H1 → H2 → OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1_H2_R1.H1 := by
  intro h1 h2 a b c n
  by_cases h : a ≤ 300
  · exact h1 a b c n h
  · exact h2 a b c n (Nat.lt_of_not_ge h)

end OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1_H2_R1_H1_R1
