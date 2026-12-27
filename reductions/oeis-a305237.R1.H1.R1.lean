import OMAReductions.R_oeis_a305237_R1

/-!
Split H1 at x = 300.
-/

namespace OMA.R_oeis_a305237_R1_H1_R1

open OMA.S_oeis_a305237

def H1 : Prop :=
  ∀ x p e : ℕ, x ≤ 300 → p.Prime → Odd e → 3 ≤ e → 3 ^ x + 2 ≠ p ^ e ∧ 3 ^ x ≠ p ^ e + 2

def H2 : Prop :=
  ∀ x p e : ℕ, 300 < x → p.Prime → Odd e → 3 ≤ e → 3 ^ x + 2 ≠ p ^ e ∧ 3 ^ x ≠ p ^ e + 2

theorem main : H1 → H2 → OMA.R_oeis_a305237_R1.H1 := by
  intro h1 h2 x p e
  by_cases h : x ≤ 300
  · exact h1 x p e h
  · exact h2 x p e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a305237_R1_H1_R1
