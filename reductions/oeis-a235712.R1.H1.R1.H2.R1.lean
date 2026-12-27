import OMAReductions.R_oeis_a235712_R1_H1_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_oeis_a235712_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≤ 300 → 7 ≤ q → q % 5 = 1 →
    IsSquare (2 : ZMod q) → IsSquare (33 : ZMod q) →
    IsSquare (129 : ZMod q) →
    ∃ a : ℕ, a < q / 2 ∧ jacobiSym (2 ^ a + 1) q = -1 ∧
      (a.Prime ∨ (a + q / 2).Prime)

def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 300 < q → 7 ≤ q → q % 5 = 1 →
    IsSquare (2 : ZMod q) → IsSquare (33 : ZMod q) →
    IsSquare (129 : ZMod q) →
    ∃ a : ℕ, a < q / 2 ∧ jacobiSym (2 ^ a + 1) q = -1 ∧
      (a.Prime ∨ (a + q / 2).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a235712_R1_H1_R1.H2 := by
  intro h1 h2 q hg
  by_cases h : q ≤ 300
  · exact h1 q hg h
  · exact h2 q hg (Nat.lt_of_not_ge h)

end OMA.R_oeis_a235712_R1_H1_R1_H2_R1
