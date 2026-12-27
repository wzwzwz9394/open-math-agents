import FormalConjectures.OpenQuantumProblems.«35»

/-!
# Unnormalized Perfect-Tensor Reduction for `AME(8, 10)` (`R3`)

Reduces `OpenQuantumProblem35.ame_8_10_open` (`ExistsAME 12 10`) to:
- `H1`: general normalization sufficiency (for any `N, D ≥ 1`, any complex tensor
  `T : Config N D → ℂ` whose every `⌊N / 2⌋`-party bipartition unfolding has orthonormal rows
  normalizes to an `AME(N, D)` state),
- `H2`: existence of an unnormalized complex tensor `T : Config 8 10 → ℂ` whose every
  `4`-party bipartition unfolding has orthonormal rows.
-/

namespace OMA.R_OpenQuantumProblem35_ame_8_10_open_R3

open OpenQuantumProblem35

/-- General normalization sufficiency from unnormalized perfect tensors to `ExistsAME N D`. -/
def H1 : Prop :=
  ∀ N D : ℕ, 1 ≤ N → 1 ≤ D →
    (∃ T : Config N D → ℂ,
      ∀ π : Equiv.Perm (Fin N), ∀ x y : Config (N / 2) D,
        (∑ z : Config (N - N / 2) D,
          T (permuteConfig π (combineFirst (N / 2) (Nat.div_le_self N 2) x z)) *
            star (T (permuteConfig π (combineFirst (N / 2) (Nat.div_le_self N 2) y z)))) =
          if x = y then 1 else 0) →
    ExistsAME N D

/-- Existence of an unnormalized perfect tensor for `AME(8, 10)`. -/
def H2 : Prop :=
  ∃ T : Config 8 10 → ℂ,
    ∀ π : Equiv.Perm (Fin 8), ∀ x y : Config (8 / 2) 10,
      (∑ z : Config (8 - 8 / 2) 10,
        T (permuteConfig π (combineFirst (8 / 2) (Nat.div_le_self 8 2) x z)) *
          star (T (permuteConfig π (combineFirst (8 / 2) (Nat.div_le_self 8 2) y z)))) =
        if x = y then 1 else 0

theorem main : H1 → H2 → type_of% @OpenQuantumProblem35.ame_8_10_open := by
  intro h1 h2
  exact h1 8 10 (by omega) (by omega) h2

end OMA.R_OpenQuantumProblem35_ame_8_10_open_R3
