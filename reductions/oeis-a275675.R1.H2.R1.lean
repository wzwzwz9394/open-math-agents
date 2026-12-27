import OMAReductions.R_oeis_a275675_R1

namespace OMA.R_oeis_a275675_R1_H2_R1

/-- Odd `3 mod 8` values (`a = 0`) across `249999 < t ≤ 250155`, certified by explicit `(x, y, z)` decompositions. -/
def H1 : Prop :=
  ∀ t : ℕ, 249999 < t → t ≤ 250155 → (∃ b : ℕ, t = 8 * b + 3) →
    ∃ x y z : ℕ, t = 2 + x ^ 2 + y ^ 2 + 5 * z * (z + 1)

/-- Remaining regime (`250155 < t` or `a ≥ 1`). -/
def H2 : Prop :=
  ∀ t : ℕ, 249999 < t → (250155 < t ∨ ¬ ∃ b : ℕ, t = 8 * b + 3) →
    (∃ a b : ℕ, t = 4 ^ a * (8 * b + 3)) →
    ∃ x y z : ℕ, t = 2 + x ^ 2 + y ^ 2 + 5 * z * (z + 1)

theorem main : H1 → H2 → OMA.R_oeis_a275675_R1.H2 := by
  intro h1 h2 t ht hex
  by_cases hle : t ≤ 250155
  · by_cases hb : ∃ b : ℕ, t = 8 * b + 3
    · exact h1 t ht hle hb
    · exact h2 t ht (Or.inr hb) hex
  · exact h2 t ht (Or.inl (by omega)) hex

end OMA.R_oeis_a275675_R1_H2_R1
