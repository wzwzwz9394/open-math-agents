import Mathlib

/-!
# Eden's conjecture for nonempty global attractors

Source: https://en.wikipedia.org/wiki/Eden%27s_conjecture (A. Eden, 1987)
Credit: @heitorefernandes

"The supremum of the local Lyapunov dimensions on the global attractor is achieved on a stationary
point or an unstable periodic orbit embedded into the attractor."

The source fixes neither the class of systems nor the local Lyapunov dimension. The setting here is
the standard one of N. Kuznetsov, "The Lyapunov dimension and its estimation via the Leonov method"
(Phys. Lett. A 380, 2016, arXiv:1602.05410):

* Systems: the semiflow `φ t`, `t ≥ 0`, of an autonomous equation `x' = F x` on the whole of `ℝⁿ`, with
  `F` of class `C^∞` and every forward solution global.
* Global attractor: a nonempty compact set `K` with `φ t K = K` for all `t ≥ 0` that attracts every
  bounded set uniformly.
* Singular value function: `ω_d(A) = σ₁ ⋯ σ_⌊d⌋ σ_(⌊d⌋+1)^(d - ⌊d⌋)` for `0 ≤ d ≤ n`, where
  `σ₁ ≥ ⋯ ≥ σ_n` are the singular values of `A` (Mathlib's `LinearMap.singularValues`, indexed from 0).
* Finite-time local dimension at `x`: the infimum of the `d ∈ [0, n]` with `ω_d(D(φ t)(x)) < 1`, and `n`
  if there is no such `d`. The local Lyapunov dimension at `x` is its lower limit as `t → ∞`.
* A periodic orbit is unstable if it is not (orbitally) Lyapunov stable.

Known: M. Colbrook, "Aperiodic maximisers of Lyapunov dimension" (Zenodo, 10.5281/zenodo.22883032,
September 2026), reports a polynomial counterexample on `ℝ⁵`.
-/

open Filter Topology
open scoped ContDiff

namespace OMA.S_wp_eden_s_conjecture_nonempty

/-- `φ t`, `t ≥ 0`, is the semiflow of `x' = F x`, with `F` smooth on the whole space. -/
structure IsSemiflow {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop where
  smooth : ContDiff ℝ ∞ F
  zero : ∀ x, φ 0 x = x
  deriv : ∀ x, ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s => φ s x) (F (φ t x)) (Set.Ici 0) t

/-- `K` is the global attractor: nonempty, compact, invariant, attracting every bounded set. -/
structure IsGlobalAttractor {n : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) : Prop where
  nonempty : K.Nonempty
  compact : IsCompact K
  invariant : ∀ t : ℝ, 0 ≤ t → φ t '' K = K
  attracts : ∀ B, Bornology.IsBounded B → ∀ ε : ℝ, 0 < ε →
    ∃ T : ℝ, ∀ t, T ≤ t → ∀ x ∈ B, Metric.infDist (φ t x) K < ε

/-- The singular value function `ω_d(A)`. -/
noncomputable def omega {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (d : ℝ) : ℝ :=
  (∏ i ∈ Finset.range ⌊d⌋₊, A.singularValues i) * A.singularValues ⌊d⌋₊ ^ (d - ⌊d⌋₊)

/-- The local Lyapunov dimension of a single linear map: `inf {d ∈ [0, n] | ω_d(A) < 1}`, or `n`. -/
noncomputable def mapDim {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ({d : ℝ | 0 ≤ d ∧ d ≤ n ∧ omega A d < 1} ∪ {(n : ℝ)})

/-- The local Lyapunov dimension of the semiflow at `x`. -/
noncomputable def localDim {n : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  liminf (fun t : ℝ => mapDim (fderiv ℝ (φ t) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)) atTop

/-- `p` is a stationary point. -/
def IsStationary {n : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t : ℝ, 0 ≤ t → φ t p = p

/-- The forward orbit of `p`. -/
def orbit {n : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ t : ℝ, 0 ≤ t ∧ φ t p = y}

/-- `p` lies on an unstable periodic orbit. -/
def OnUnstablePeriodicOrbit {n : ℕ}
    (φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∃ T : ℝ, 0 < T ∧ φ T p = p) ∧
    ¬ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, Metric.infDist x (orbit φ p) < δ →
      ∀ t : ℝ, 0 ≤ t → Metric.infDist (φ t x) (orbit φ p) < ε

/-- **Eden's conjecture**: on the global attractor of a smooth semiflow on `ℝⁿ`, the supremum of the
local Lyapunov dimension is attained at a stationary point or on an unstable periodic orbit. -/
theorem main : ∀ (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))),
    IsSemiflow F φ → IsGlobalAttractor φ K →
      ∃ p ∈ K, (IsStationary φ p ∨ OnUnstablePeriodicOrbit φ p) ∧
        ∀ x ∈ K, localDim φ x ≤ localDim φ p := by
  sorry

end OMA.S_wp_eden_s_conjecture_nonempty
