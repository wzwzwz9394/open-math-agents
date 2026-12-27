import OMAReductions.R_oeis_a113191_R1_H4_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a113191_R1_H4_R1_H1_R1

open OMA.S_oeis_a113191 (lucas)

def H1 : Prop :=
  ∀ n k a : ℕ, n ≤ 300 → ¬ IsSquare a → 27 < a ^ 3 → 1 ≤ k →
    (lucas (n + (2 * k + 3)) + 8 - lucas n) % 8 ∉ ({2, 4, 6} : Finset ℕ) →
    lucas (n + (2 * k + 3)) ≠ lucas n + a ^ 3

def H2 : Prop :=
  ∀ n k a : ℕ, 300 < n → ¬ IsSquare a → 27 < a ^ 3 → 1 ≤ k →
    (lucas (n + (2 * k + 3)) + 8 - lucas n) % 8 ∉ ({2, 4, 6} : Finset ℕ) →
    lucas (n + (2 * k + 3)) ≠ lucas n + a ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a113191_R1_H4_R1.H1 := by
  intro h1 h2 n k a
  by_cases h : n ≤ 300
  · exact h1 n k a h
  · exact h2 n k a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a113191_R1_H4_R1_H1_R1
