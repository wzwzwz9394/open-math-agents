import Mathlib

/-!
# MathOverflow 413848: Solution verification of some PDE with an additional condition

Given a smooth probability density `ρ : ℝ₊ → ℝ₊` and the standard normal cumulative
distribution function

  `Φ(z) = ∫_{-∞}^z (1 / √(2π)) exp(-r^2 / 2) dr`,

for a function `m` on `ℝ₊ = [0, ∞)` set, for `0 ≤ t < s` and `x, y ∈ ℝ`,

  `A_{t,s} = ∫_t^s 1 / (1 + m(u))^2 du`,
  `g(t, x, s, y) = (1 / √(2π A_{t,s})) exp(-(y - x - (s - t))^2 / (2 A_{t,s}))`,

and define

  `p(s, y) = ∫_0^∞ ρ(x) g(0, x, s, y) dx + ∫_0^s ṁ(t) g(t, 0, s, y) dt`           (*1)

for `s > 0` (with `p(0, y) = ρ(y)`), where `m` satisfies

  `m(s) = ∫_0^∞ Φ((x + s) / √(A_{0,s})) ρ(x) dx
        + ∫_0^s Φ((s - t) / √(A_{t,s})) ṁ(t) dt`                                   (*2)

on `[0, ∞)` (with the `s → 0⁺` value `m(0) = 1`).

Assuming the existence of `m` satisfying `(*2)`, is `(p, m)` a classical solution to the PDE
system

  `∂_t p = ∂_{xx} p / (2 (1 + m(t))^2) - ∂_x p`   for all `t > 0, x > 0`,
  `m(t) = ∫_0^∞ p(t, x) dx`                        for all `t ≥ 0`,
  `p(0, x) = ρ(x)`                                 for all `x ≥ 0`,
  `p(t, 0) = 0`                                    for all `t > 0`?
-/

namespace OMA.S_mo_413848

open MeasureTheory Set
open scoped ContDiff

/-- Standard normal cumulative distribution function
`Φ(z) = ∫_{-∞}^z (1 / √(2π)) exp(-r^2 / 2) dr`. -/
noncomputable def stdNormalCDF (z : ℝ) : ℝ :=
  ∫ r in Iic z, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(r ^ 2) / 2)

/-- Integrated diffusivity `A_{t,s} = ∫_t^s 1 / (1 + m(u))^2 du`. -/
noncomputable def intDiffusivity (m : ℝ → ℝ) (t s : ℝ) : ℝ :=
  ∫ u in Ioo t s, 1 / (1 + m u) ^ 2

/-- Heat-drift kernel `g(t, x, s, y)` with diffusivity `1 / (2 (1 + m(u))^2)` and unit drift. -/
noncomputable def heatDriftKernel (m : ℝ → ℝ) (t x s y : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * intDiffusivity m t s)) *
    Real.exp (-((y - x - (s - t)) ^ 2) / (2 * intDiffusivity m t s))

/-- Candidate density `p(s, y)` defined by `(*1)` for `s > 0`, with `p(0, y) = ρ(y)` at
`s = 0`. -/
noncomputable def candidateDensity (ρ m : ℝ → ℝ) (s y : ℝ) : ℝ :=
  if s = 0 then ρ y
  else
    (∫ x in Ioi (0 : ℝ), ρ x * heatDriftKernel m 0 x s y) +
      (∫ t in Ioo (0 : ℝ) s, deriv m t * heatDriftKernel m t 0 s y)

/-- A smooth bounded probability density `ρ : ℝ → ℝ` on `ℝ₊ = [0, ∞)`. -/
def IsSmoothProbDensity (ρ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ ρ (Ici (0 : ℝ)) ∧
    (∀ x : ℝ, 0 ≤ x → 0 ≤ ρ x) ∧
    (∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → ρ x ≤ M) ∧
    IntegrableOn ρ (Ioi (0 : ℝ)) ∧
    ∫ x in Ioi (0 : ℝ), ρ x = 1

/-- `m` satisfies the Volterra-type mass identity `(*2)` on `[0, ∞)` (for `s > 0` where
`A_{t,s} > 0`, which by continuity of `m` at `0` also forces `m(0) = 1`). -/
def SatisfiesMassEquation (ρ m : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, 0 < s →
    m s =
      (∫ x in Ioi (0 : ℝ),
        stdNormalCDF ((x + s) / Real.sqrt (intDiffusivity m 0 s)) * ρ x) +
      (∫ t in Ioo (0 : ℝ) s,
        stdNormalCDF ((s - t) / Real.sqrt (intDiffusivity m t s)) * deriv m t)

/-- `(p, m)` is a classical solution to the PDE system on `[0, ∞) × [0, ∞)`: `p` is continuous
on the closed quarter-plane `[0, ∞) × [0, ∞)`, satisfies the parabolic PDE with existing
derivatives `∂_t p, ∂_x p, ∂_{xx} p` for all `t > 0, x > 0`, satisfies the integrable
mass constraint `m(t) = ∫_0^∞ p(t, x) dx` for all `t ≥ 0`, takes the initial values
`p(0, x) = ρ(x)` for all `x ≥ 0`, and satisfies the Dirichlet boundary condition `p(t, 0) = 0`
for all `t > 0`. -/
def SolvesPDESystem (ρ : ℝ → ℝ) (p : ℝ → ℝ → ℝ) (m : ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry p) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∧
    (∀ t : ℝ, 0 < t → ∀ x : ℝ, 0 < x →
      DifferentiableAt ℝ (fun s => p s x) t ∧
      DifferentiableAt ℝ (p t) x ∧
      DifferentiableAt ℝ (deriv (p t)) x ∧
      deriv (fun s => p s x) t =
        deriv (deriv (p t)) x / (2 * (1 + m t) ^ 2) - deriv (p t) x) ∧
    (∀ t : ℝ, 0 ≤ t →
      IntegrableOn (p t) (Ioi (0 : ℝ)) ∧
      m t = ∫ x in Ioi (0 : ℝ), p t x) ∧
    (∀ x : ℝ, 0 ≤ x → p 0 x = ρ x) ∧
    (∀ t : ℝ, 0 < t → p t 0 = 0)

/-- For every smooth bounded probability density `ρ` on `[0, ∞)` and every `C¹` function `m`
on `[0, ∞)` with `m(t) > -1` satisfying `(*2)`, the pair `(p, m)` with `p` given by `(*1)` is
a classical solution to the PDE system. -/
theorem main :
    ∀ ρ m : ℝ → ℝ,
      IsSmoothProbDensity ρ →
      ContDiffOn ℝ 1 m (Ici (0 : ℝ)) →
      (∀ t : ℝ, 0 ≤ t → -1 < m t) →
      SatisfiesMassEquation ρ m →
      SolvesPDESystem ρ (candidateDensity ρ m) m := by
  sorry

end OMA.S_mo_413848
