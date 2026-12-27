import OMAReductions.R_oeis_a113191_R1_H4_R3

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a113191_R1_H4_R3_H2_R1

open OMA.S_oeis_a113191 (lucas IsPerfectPower)
open OMA.S_oeis_a113191 (lucas)

def H1 : Prop :=
  ∀ n k a p : ℕ, n ≤ 300 → p.Prime → 3 < p → ¬ IsSquare a → 27 < a ^ p → 0 < k →
    23 < n + (2 * k + 3) →
    (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 2 →
    (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 4 →
    (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 6 →
      lucas (n + (2 * k + 3)) ≠ lucas n + a ^ p

/-! ## The mod-8 obstruction -/

def H2 : Prop :=
  ∀ n k a p : ℕ, 300 < n → p.Prime → 3 < p → ¬ IsSquare a → 27 < a ^ p → 0 < k →
    23 < n + (2 * k + 3) →
    (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 2 →
    (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 4 →
    (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 6 →
      lucas (n + (2 * k + 3)) ≠ lucas n + a ^ p

/-! ## The mod-8 obstruction -/

theorem main : H1 → H2 → OMA.R_oeis_a113191_R1_H4_R3.H2 := by
  intro h1 h2 n k a p
  by_cases h : n ≤ 300
  · exact h1 n k a p h
  · exact h2 n k a p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a113191_R1_H4_R3_H2_R1
