import OMAReductions.R_OeisA167604_conjecture_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_OeisA167604_conjecture_R1_H2_R1_H2_R1

open OeisA167604

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 300 → (∀ n : ℕ, ¬ p ∣ product n) →
    ∀ i : ℕ, ¬ IsSquare (a (i + 1) : ZMod p) →
      ∃ j > i, ¬ IsSquare (a (j + 1) : ZMod p)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 300 < p → (∀ n : ℕ, ¬ p ∣ product n) →
    ∀ i : ℕ, ¬ IsSquare (a (i + 1) : ZMod p) →
      ∃ j > i, ¬ IsSquare (a (j + 1) : ZMod p)

theorem main : H1 → H2 → OMA.R_OeisA167604_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 p hg
  by_cases h : p ≤ 300
  · exact h1 p hg h
  · exact h2 p hg (Nat.lt_of_not_ge h)

end OMA.R_OeisA167604_conjecture_R1_H2_R1_H2_R1
