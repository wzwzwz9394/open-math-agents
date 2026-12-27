import Mathlib

/-!
# On the complex zeros of the De-Bruijn-Newman function

Source: https://mathoverflow.net/questions/333276 (Nmd, 5 June 2019).

Question: Is there a uniform constant `y₀ : ℝ` such that `H_t(x + iy) ≠ 0` for all `t < 0`,
all real `x`, and all real `y` with `|y| ≥ y₀`?

Definitions (standard Polymath15 convention):
* `Φ(u) = ∑_{n ≥ 1} (2π²n⁴e^{9u} − 3πn²e^{5u}) exp(−πn²e^{4u})`.
* `H_t(z) = ∫₀^∞ e^{tu²} Φ(u) cos(zu) du` for real `t` and complex `z`.
-/

namespace OMA.S_mo_333276

open Complex MeasureTheory

/-- The super-exponentially decaying kernel `Φ` in the integral representation of `H_t`. -/
noncomputable def Φ (u : ℝ) : ℝ :=
  ∑' n : ℕ, ((2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) -
      3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)) *
    Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)))

/-- The de Bruijn–Newman function `H_t(z) = ∫₀^∞ e^{t u²} Φ(u) cos(z u) du`. -/
noncomputable def H (t : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), (Real.exp (t * u ^ 2) * Φ u : ℂ) * Complex.cos (z * u)

/-- Existence of a uniform constant `y₀` such that `H_t(x + iy) ≠ 0` for all `t < 0`,
all real `x`, and all real `y` with `|y| ≥ y₀`. -/
theorem main :
    ∃ y₀ : ℝ, ∀ t : ℝ, t < 0 → ∀ x y : ℝ, y₀ ≤ |y| →
      H t ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
  sorry

end OMA.S_mo_333276
