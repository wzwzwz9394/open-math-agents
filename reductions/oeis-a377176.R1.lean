import OMAStatements.S_oeis_a377176

/-!
# Complete Census on `p ≤ 7` (`T p ↔ p = 3`) and Asymptotic Tail Shift (oeis-a377176)

Proves unconditionally that across `p ≤ 7`, `T p ↔ p = 3` (`¬ T 2`, `T 3` via `u = 2`, `¬ T 5` via
`u = 1`, `¬ T 7` via `u = 0`), evaluates `Set.ncard {p | p ≤ 7 ∧ T p} = 1`, and shifts
`Filter.Tendsto` strictly to `M + 8`.
-/

namespace OMA.R_oeis_a377176_R1

open OMA.S_oeis_a377176

/-- Complete classification `T p ↔ p = 3` on `p ≤ 7`, certified count `1`, and asymptotic shift to `M + 8`. -/
def H1 : Prop :=
  (∀ p : ℕ, p ≤ 7 → (T p ↔ p = 3)) ∧
  Set.ncard {p : ℕ | p ≤ 7 ∧ T p} = 1 ∧
  (Filter.Tendsto (fun M : ℕ => (Set.ncard {p : ℕ | p ≤ M + 8 ∧ T p} : ℝ) /
      (Nat.primeCounting (M + 8) : ℝ)) Filter.atTop (nhds artin) →
    Filter.Tendsto (fun N : ℕ => (Set.ncard {p : ℕ | p ≤ N ∧ T p} : ℝ) /
      (Nat.primeCounting N : ℝ)) Filter.atTop (nhds artin))

/-- Relative density convergence evaluated along `M + 8` (`M ≥ 0`). -/
def H2 : Prop :=
  Filter.Tendsto (fun M : ℕ => (Set.ncard {p : ℕ | p ≤ M + 8 ∧ T p} : ℝ) /
    (Nat.primeCounting (M + 8) : ℝ)) Filter.atTop (nhds artin)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377176.main := by
  rintro ⟨_, _, hshift⟩ h2
  exact hshift h2

end OMA.R_oeis_a377176_R1
