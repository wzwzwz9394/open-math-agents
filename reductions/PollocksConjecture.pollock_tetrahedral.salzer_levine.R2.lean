import FormalConjectures.Wikipedia.PollocksConjecture

/-!
# Membership vs. Upper-Bound Split for the Salzer–Levine Tetrahedral Conjecture (`R2`)

Splits `IsGreatest NotSumOfFourTetrahedral 343867` into:
- `H1`: `343867` is not a sum of four tetrahedral numbers,
- `H2`: every integer `N > 343867` is a sum of four tetrahedral numbers.
-/

open PollocksConjecture

namespace OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R2

/-- Membership: `343867` is not a sum of four tetrahedral numbers. -/
def H1 : Prop :=
  343867 ∈ NotSumOfFourTetrahedral

/-- Upper bound: no integer strictly exceeding `343867` lies in `NotSumOfFourTetrahedral`. -/
def H2 : Prop :=
  ∀ N : ℕ, 343867 < N → N ∉ NotSumOfFourTetrahedral

theorem main : H1 → H2 → type_of% @PollocksConjecture.pollock_tetrahedral.salzer_levine := by
  intro h1 h2
  refine ⟨h1, fun N hN => ?_⟩
  by_contra hgt
  exact h2 N (Nat.lt_of_not_ge hgt) hN

end OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R2
