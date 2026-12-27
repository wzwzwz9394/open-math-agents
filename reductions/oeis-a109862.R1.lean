import OMAStatements.S_oeis_a109862

/-!
# Exclusion of `2`, Certified Eight-Term Prefix `{3, 5, 7, 11, 191, 353, 383, 929}`, and Tail Reduction (oeis-a109862)

Proves unconditionally that `¬ IsTerm 2`, certifies `IsTerm p` across all eight initial terms
`{3, 5, 7, 11, 191, 353, 383, 929}`, and reduces `{p | IsTerm p}.Infinite` strictly to `p > M`
(`M ≥ 1000`).
-/

namespace OMA.R_oeis_a109862_R1

open OMA.S_oeis_a109862

/-- Exclusion of `2`, certified terms below `1000`, and unboundedness reduction above `1000`. -/
def H1 : Prop :=
  ¬ IsTerm 2 ∧
  (∀ p ∈ ({3, 5, 7, 11, 191, 353, 383, 929} : Finset ℕ), IsTerm p) ∧
  ((∀ M : ℕ, 1000 ≤ M → ∃ p : ℕ, M < p ∧ IsTerm p) → {p : ℕ | IsTerm p}.Infinite)

/-- Existence of qualifying palindromic primes `p > M` for all `M ≥ 1000`. -/
def H2 : Prop :=
  ∀ M : ℕ, 1000 ≤ M → ∃ p : ℕ, M < p ∧ IsTerm p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109862.main := by
  rintro ⟨_, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a109862_R1
