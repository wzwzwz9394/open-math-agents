import OMAReductions.R_oeis_a398403_R1

/-!
Split H2 at bound = 105150.
-/

namespace OMA.R_oeis_a398403_R1_H2_R1

open OMA.S_oeis_a398403

def H1 : Prop :=
  ∀ bound : ℕ, 104850 < bound → bound ≤ 105150 → ∃ r s t u v : ℕ,
    bound < r ∧ r.Prime ∧ s.Prime ∧ t.Prime ∧ u.Prime ∧ v.Prime ∧
    3 * s = r ^ 2 + 2 ∧ 3 * t = s ^ 2 + 2 ∧
    2 * u = r ^ 2 + 1 ∧ 2 * v = s ^ 2 + 1

def H2 : Prop :=
  ∀ bound : ℕ, 105150 < bound → ∃ r s t u v : ℕ,
    bound < r ∧ r.Prime ∧ s.Prime ∧ t.Prime ∧ u.Prime ∧ v.Prime ∧
    3 * s = r ^ 2 + 2 ∧ 3 * t = s ^ 2 + 2 ∧
    2 * u = r ^ 2 + 1 ∧ 2 * v = s ^ 2 + 1

theorem main : H1 → H2 → OMA.R_oeis_a398403_R1.H2 := by
  intro h1 h2 bound hn
  by_cases h : bound ≤ 105150
  · exact h1 bound hn h
  · exact h2 bound (Nat.lt_of_not_ge h)

end OMA.R_oeis_a398403_R1_H2_R1
