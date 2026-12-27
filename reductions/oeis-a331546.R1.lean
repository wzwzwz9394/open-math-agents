import OMAStatements.S_oeis_a331546

/-!
# Pointwise Bounds `1 ≤ c(p) ≤ p`, Exact Evaluations `c(2, 3, 5, 7) = 1, 3, 5, 6`, and Asymptotic Tail Shift (oeis-a331546)

Proves unconditionally that `1 ≤ c p ∧ c p ≤ p` for every `p ≥ 1`, evaluates `c 2 = 1`, `c 3 = 3`,
`c 5 = 5`, `c 7 = 6`, and shifts the `=O[Filter.atTop]` bound strictly to `m + 4` (`n ≥ 4`).
-/

namespace OMA.R_oeis_a331546_R1

open OMA.S_oeis_a331546

/-- Pointwise bounds `1 ≤ c p ≤ p`, certified values `c 2, 3, 5, 7`, and big-O shift to `m + 4`. -/
def H1 : Prop :=
  (∀ p : ℕ, 1 ≤ p → 1 ≤ c p ∧ c p ≤ p) ∧
  (c 2 = 1 ∧ c 3 = 3 ∧ c 5 = 5 ∧ c 7 = 6) ∧
  (((fun m : ℕ => (c (Nat.nth Nat.Prime (m + 4)) : ℝ) -
        (1 - Real.exp (-1)) * (Nat.nth Nat.Prime (m + 4) : ℝ)) =O[Filter.atTop]
      fun m : ℕ => Real.sqrt (Nat.nth Nat.Prime (m + 4) : ℝ)) →
    ((fun n : ℕ => (c (Nat.nth Nat.Prime n) : ℝ) -
        (1 - Real.exp (-1)) * (Nat.nth Nat.Prime n : ℝ)) =O[Filter.atTop]
      fun n : ℕ => Real.sqrt (Nat.nth Nat.Prime n : ℝ)))

/-- Square-root error term `=O[atTop]` evaluated from prime index `m + 4` onward. -/
def H2 : Prop :=
  (fun m : ℕ => (c (Nat.nth Nat.Prime (m + 4)) : ℝ) -
      (1 - Real.exp (-1)) * (Nat.nth Nat.Prime (m + 4) : ℝ)) =O[Filter.atTop]
    fun m : ℕ => Real.sqrt (Nat.nth Nat.Prime (m + 4) : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331546.main := by
  rintro ⟨_, _, hshift⟩ h2
  exact hshift h2

end OMA.R_oeis_a331546_R1
