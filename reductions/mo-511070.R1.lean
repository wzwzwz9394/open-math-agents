import OMAStatements.S_mo_511070

/-!
# Prime-Endpoint Locus Discharge (`∃ q, q.Prime ∧ x = q`) for Cramer-Scale Intervals (mo-511070)

Whenever `x = (q : ℝ)` for a prime natural number `q`, `0 < 2 * exp(-γ) * (log q)^2`, so `p = q`
satisfies `x - 2 * exp(-γ) * (log x)^2 < p ≤ x` unconditionally across the infinite prime locus
`x ∈ {2, 3, 5, 7, ...}`, reducing `mo-511070` strictly to `2 < x ∧ ∀ q : ℕ, q.Prime → x ≠ (q : ℝ)`.
-/

namespace OMA.R_mo_511070_R1

/-- Unconditional prime witness `p = q` whenever `x = (q : ℝ)` with `q.Prime`. -/
def H1 : Prop :=
  ∀ x : ℝ, (∃ q : ℕ, q.Prime ∧ x = (q : ℝ)) →
    ∃ p : ℕ, p.Prime ∧
      x - 2 * Real.exp (-Real.eulerMascheroniConstant) * Real.log x ^ 2 < p ∧ (p : ℝ) ≤ x

/-- Cramer–Granville prime-interval conjecture restricted to non-prime real endpoints `2 < x`. -/
def H2 : Prop :=
  ∀ x : ℝ, 2 < x → (∀ q : ℕ, q.Prime → x ≠ (q : ℝ)) →
    ∃ p : ℕ, p.Prime ∧
      x - 2 * Real.exp (-Real.eulerMascheroniConstant) * Real.log x ^ 2 < p ∧ (p : ℝ) ≤ x

theorem main : H1 → H2 → type_of% @OMA.S_mo_511070.main := by
  intro h1 h2 x hx2
  by_cases hpr : ∃ q : ℕ, q.Prime ∧ x = (q : ℝ)
  · exact h1 x hpr
  · push_neg at hpr
    have hx_gt2 : 2 < x := by
      rcases eq_or_lt_of_le hx2 with rfl | hgt
      · exact absurd rfl (hpr 2 Nat.prime_two)
      · exact hgt
    exact h2 x hx_gt2 hpr

end OMA.R_mo_511070_R1
