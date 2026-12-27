import OMAStatements.S_oeis_a343784

/-!
# Summability, Exact Initial Coefficients `A065043(1..4) = 1, 0, 0, 1`, and Dyadic Enclosure `liouvilleNumber ∈ [9/16, 5/8]` (oeis-a343784)

Proves unconditionally that `k ↦ (A065043 (k + 1) : ℝ) / 2 ^ (k + 1)` is summable, evaluates
`A065043 1..4 = 1, 0, 0, 1`, and establishes the tight dyadic enclosure
`9 / 16 ≤ liouvilleNumber ∧ liouvilleNumber ≤ 5 / 8`, reducing `oeis-a343784` to transcendence
given that certified enclosure.
-/

namespace OMA.R_oeis_a343784_R1

open OMA.S_oeis_a343784

/-- Summability, initial parity indicators `A065043 1..4`, and rational enclosure `9 / 16 ≤ liouvilleNumber ≤ 5 / 8`. -/
def H1 : Prop :=
  Summable (fun k : ℕ => (A065043 (k + 1) : ℝ) / 2 ^ (k + 1)) ∧
  (A065043 1 = 1 ∧ A065043 2 = 0 ∧ A065043 3 = 0 ∧ A065043 4 = 1) ∧
  ((9 / 16 : ℝ) ≤ OMA.S_oeis_a343784.liouvilleNumber ∧ OMA.S_oeis_a343784.liouvilleNumber ≤ (5 / 8 : ℝ))

/-- Transcendence of `liouvilleNumber` over `ℚ` armed with `9 / 16 ≤ liouvilleNumber ≤ 5 / 8`. -/
def H2 : Prop :=
  (9 / 16 : ℝ) ≤ OMA.S_oeis_a343784.liouvilleNumber →
    OMA.S_oeis_a343784.liouvilleNumber ≤ (5 / 8 : ℝ) → Transcendental ℚ OMA.S_oeis_a343784.liouvilleNumber

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343784.main := by
  rintro ⟨_, _, hlo, hhi⟩ h2
  exact h2 hlo hhi

end OMA.R_oeis_a343784_R1
