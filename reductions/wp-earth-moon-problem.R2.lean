import OMAStatements.S_wp_earth_moon_problem

/-!
# Lower-Bound Construction vs. 11-Colorability Upper-Bound Split for the Earth–Moon Problem (`R2`)

Splits Gethner's conjecture (`IsGreatest {k | ∃ V G, IsBiplanar G ∧ G.chromaticNumber = k} 11`) into:
- `H1` (lower-bound construction): existence of a finite biplanar graph with chromatic number `11`,
- `H2` (upper bound): every finite biplanar graph has chromatic number at most `11`.
-/

open OMA.S_wp_earth_moon_problem

namespace OMA.R_wp_earth_moon_problem_R2

/-- Lower bound: there exists a finite biplanar graph of chromatic number `11`. -/
def H1 : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    IsBiplanar G ∧ G.chromaticNumber = 11

/-- Upper bound: every finite biplanar graph has chromatic number at most `11`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsBiplanar G → G.chromaticNumber ≤ 11

theorem main : H1 → H2 → type_of% @OMA.S_wp_earth_moon_problem.main := by
  intro h1 h2
  refine ⟨h1, ?_⟩
  rintro k ⟨V, _, G, hbi, rfl⟩
  exact h2 V G hbi

end OMA.R_wp_earth_moon_problem_R2
