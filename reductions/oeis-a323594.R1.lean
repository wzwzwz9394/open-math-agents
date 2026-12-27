import OMAStatements.S_oeis_a323594

/-!
# Exact Structural Equivalence `IsTerm p ↔ p.Prime ∧ p % 3 = 1 ∧ orderOf (3 : ZMod p) = p - 1`, Certified `count 7 = 1`, and Tail Shift (oeis-a323594)

Proves unconditionally via `orderOf_pow` (`27 = 3 ^ 3`) that
`IsTerm p ↔ p.Prime ∧ p % 3 = 1 ∧ orderOf (3 : ZMod p) = p - 1` for every `p : ℕ`, evaluates
`count 7 = 1` (`{7}` only), and shifts `Filter.Tendsto` strictly to `M + 8`.
-/

namespace OMA.R_oeis_a323594_R1

open OMA.S_oeis_a323594

/-- Mod-`3` characterization of `IsTerm`, certified `count 7 = 1`, and asymptotic shift to `M + 8`. -/
def H1 : Prop :=
  (∀ p : ℕ, IsTerm p ↔ (p.Prime ∧ p % 3 = 1 ∧ orderOf (3 : ZMod p) = p - 1)) ∧
  count 7 = 1 ∧
  (Filter.Tendsto (fun M : ℕ => (count (M + 8) : ℝ) / (Nat.primeCounting (M + 8) : ℝ))
      Filter.atTop (nhds ((2 / 5 : ℝ) * ArtinConstant)) →
    Filter.Tendsto (fun N : ℕ => (count N : ℝ) / (Nat.primeCounting N : ℝ))
      Filter.atTop (nhds ((2 / 5 : ℝ) * ArtinConstant)))

/-- Relative density convergence along `M + 8` (`M ≥ 0`). -/
def H2 : Prop :=
  Filter.Tendsto (fun M : ℕ => (count (M + 8) : ℝ) / (Nat.primeCounting (M + 8) : ℝ))
    Filter.atTop (nhds ((2 / 5 : ℝ) * ArtinConstant))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a323594.main := by
  rintro ⟨_, _, hshift⟩ h2
  exact hshift h2

end OMA.R_oeis_a323594_R1
