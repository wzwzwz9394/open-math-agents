import Mathlib

/-!
# The forward equation need not have a density on matrix state space

Source: https://mathoverflow.net/questions/447820
Credit: @treybeathard-jpg

For a real Brownian driver W, the general forward equation is weak:
d⟨μ_t,f⟩/dt = ⟨μ_t, Df[b] + D²f[σ,σ]/2⟩ on smooth ambient tests,
using real coordinates, the stated drift b and diffusion σ. Itô's formula
gives this directly, even for laws singular in the state space.

We verify a full-rank example in dimension three with nonzero noise.
The state ρ(t,W_t) is (Id+vv*)/6 with v = (1, exp(it), exp(iW_t)).
The link to the SDE uses the standard time-dependent Itô formula for
these smooth entries and W_t ~ N(0,t), outside Lean. The source assumes
uniqueness. Lean checks the Itô coefficients, Gaussian pushforward laws,
and the forward equation on every torus character in the two phases
6ρ₁₀, 6ρ₂₀. The subscript convention starts at zero.

Even on 0<t<1 no σ-finite measure dominates these laws. No fixed measure
at all gives densities continuous in time at almost every state. Dropping
both requirements permits a purely measure-theoretic density on this
interval, via an uncountable sum of the individual laws.
-/

namespace OMA.S_mo_447820

open Matrix Complex

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

noncomputable def alpha (i : Fin 3) : ℝ := if i = 1 then 1 else 0
noncomputable def beta (i : Fin 3) : ℝ := if i = 2 then 1 else 0

noncomputable def phase (t w : ℝ) (i : Fin 3) : ℂ :=
  Complex.exp (I * ((alpha i * t + beta i * w : ℝ) : ℂ))

noncomputable def rho (t w : ℝ) : Mat :=
  (6 : ℂ)⁻¹ • (1 + Matrix.vecMulVec (phase t w) (star (phase t w)))

noncomputable def hamiltonian : Mat := Matrix.diagonal (fun i => -(alpha i : ℂ))
noncomputable def noise : Mat := Matrix.diagonal (fun i => I * (beta i : ℂ))

noncomputable def drift (X : Mat) : Mat :=
  (-I) • (hamiltonian * X - X * hamiltonian) + noise * X * noiseᴴ -
    ((2 : ℂ)⁻¹) • (noiseᴴ * noise * X + X * (noiseᴴ * noise))

noncomputable def diffusion (X : Mat) : Mat :=
  noise * X + X * noiseᴴ - Matrix.trace ((noise + noiseᴴ) * X) • X

end OMA.S_mo_447820

namespace OMA.S_mo_447820

open Complex MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexOrder

abbrev State := {X : Fin 3 → Fin 3 → ℂ // (Matrix.of X).PosSemidef ∧ (Matrix.of X).trace = 1}

noncomputable def law (R : ℝ → ℝ → State) (t : ℝ) : Measure State :=
  (gaussianReal 0 t.toNNReal).map (R t)

noncomputable def fourier (R : ℝ → ℝ → State) (k l : ℤ) (t : ℝ) : ℂ :=
  ∫ X : State, (6 * X.val 1 0) ^ k * (6 * X.val 2 0) ^ l ∂law R t

theorem main :
    hamiltonian.IsHermitian ∧
    (∀ i j : Fin 3, ContDiff ℝ 2 (fun p : ℝ × ℝ => rho p.1 p.2 i j)) ∧
    (∀ t w : ℝ, (rho t w).PosDef ∧ (rho t w).trace = 1 ∧ diffusion (rho t w) ≠ 0) ∧
    (∀ (t w : ℝ) (i j : Fin 3),
      HasDerivAt (fun u : ℝ => rho u w i j)
        (I * ((alpha i - alpha j : ℝ) : ℂ) * rho t w i j) t ∧
      HasDerivAt (fun u : ℝ => rho t u i j)
        (I * ((beta i - beta j : ℝ) : ℂ) * rho t w i j) w ∧
      HasDerivAt (deriv (fun u : ℝ => rho t u i j))
        (-((beta i - beta j : ℝ) : ℂ)^2 * rho t w i j) w ∧
      deriv (fun u : ℝ => rho u w i j) t + (2 : ℂ)⁻¹ *
        deriv (deriv (fun u : ℝ => rho t u i j)) w = drift (rho t w) i j ∧
      deriv (fun u : ℝ => rho t u i j) w = diffusion (rho t w) i j) ∧
    ∃ R : ℝ → ℝ → State,
      (∀ t w, Matrix.of (R t w).val = rho t w) ∧
      (∀ t, Continuous (R t)) ∧
      law R 0 = Measure.dirac (R 0 0) ∧
      (∀ t, IsProbabilityMeasure (law R t)) ∧
      (∀ (k l : ℤ) (t : ℝ), 0 ≤ t →
        fourier R k l t = exp (((k:ℂ) * I - (l:ℂ)^2 / 2) * t)) ∧
      (∀ (k l : ℤ) (t : ℝ), 0 < t → HasDerivAt (fourier R k l)
        (((k:ℂ) * I - (l:ℂ)^2 / 2) * fourier R k l t) t) ∧
      (¬ ∃ ν : Measure State, SigmaFinite ν ∧ ∀ t ∈ Ioo (0:ℝ) 1, law R t ≪ ν) ∧
      (¬ ∃ (ν : Measure State) (p : ℝ → State → ℝ≥0∞),
        (∀ t ∈ Ioo (0:ℝ) 1, Measurable (p t) ∧ law R t = ν.withDensity (p t)) ∧
        ∀ᵐ X ∂ν, ContinuousOn (fun t => p t X) (Ioo (0:ℝ) 1)) ∧
      (∃ (ν : Measure State) (p : ℝ → State → ℝ≥0∞),
        ∀ t ∈ Ioo (0:ℝ) 1, Measurable (p t) ∧ law R t = ν.withDensity (p t)) := by
  sorry

end OMA.S_mo_447820
