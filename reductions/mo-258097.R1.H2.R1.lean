import OMAReductions.R_mo_258097_R1

/-!
# Reduction of mo-258097.R1.H2 to the dyadic band `b / 2 < exp(2(m - γ)) ≤ b`

Whenever `j ≥ 3` (`b = 2j + 1/3 ≥ 19/3 > 6`) and `y ≤ b / 2`, we have `b - y ≥ b / 2 > 3`, so
`b * (b - y)^2 > 6 * 9 = 54 > 16` unconditionally. This restricts `H2` to the narrow dyadic window
`b / 2 < y ≤ b`.
-/

namespace OMA.R_mo_258097_R1_H2_R1

open Real

/-- Unconditional gap `16 < b * (b - y)^2` for all `j ≥ 3` and `y ≤ b / 2`. -/
def H1 : Prop :=
  ∀ (j : ℕ) (y : ℝ), 3 ≤ j →
    let b := 2 * (j : ℝ) + 1 / 3
    y ≤ b / 2 → 16 < b * (b - y) ^ 2

/-- Separation `16 < b * (b - y)^2` inside the single dyadic octave `b / 2 < y ≤ b`. -/
def H2 : Prop :=
  ∃ K : ℕ, 3 ≤ K ∧ ∀ j : ℕ, K ≤ j → ∀ m : ℤ,
    let b := 2 * (j : ℝ) + 1 / 3
    let y := exp (2 * ((m : ℝ) - eulerMascheroniConstant))
    b / 2 < y → y ≤ b → 16 < b * (b - y) ^ 2

theorem main : H1 → H2 → OMA.R_mo_258097_R1.H2 := by
  rintro h1 ⟨K, hK3, hK⟩
  refine ⟨K, fun j hj m hyb => ?_⟩
  set b : ℝ := 2 * (j : ℝ) + 1 / 3
  set y : ℝ := exp (2 * ((m : ℝ) - eulerMascheroniConstant))
  by_cases hhalf : y ≤ b / 2
  · exact h1 j y (le_trans hK3 hj) hhalf
  · exact hK j hj m (lt_of_not_ge hhalf) hyb

end OMA.R_mo_258097_R1_H2_R1
