import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Does double stochastic integral have exponential moments?

Source: https://mathoverflow.net/questions/476975
Author: Isao

Let `W` and `W'` be two independent two-dimensional standard Brownian motions on `[0, 1]`, let
`I = int_0^1 int_0^1 log_+(|W_s - W'_t|^{-1}) dW_{1, s} dW'_{1, t}`, and let
`J = int_0^1 int_0^1 delta_0(W_s - W'_t) ds dt` be their planar mutual intersection local time.
Does there exist `lam_0 > 0` such that `E[exp(lam * I)] < infinity` for all `|lam| < lam_0`, does
`E[exp(lam * I)] < infinity` hold for every `lam` in `R`, and if not, does there exist for each
`lam` in `R` a constant `mu >= 0` such that `E[exp(lam * I - mu * J)] < infinity`?
-/

namespace OMA.S_mo_476975

/-- Euclidean distance `sqrt((z.1 - w.1)^2 + (z.2 - w.2)^2)` between two points of `R^2`. -/
noncomputable def euclidDist (z w : ℝ × ℝ) : ℝ :=
  Real.sqrt ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)

/-- Truncated planar logarithmic kernel `log_+(|z - w|^{-1}) = max(0, -log |z - w|)` with respect
to Euclidean distance. -/
noncomputable def logPlusInv (z w : ℝ × ℝ) : ℝ :=
  max 0 (-Real.log (euclidDist z w))

/-- Unit-mass two-dimensional Gaussian heat kernel
`p_eps(z - w) = (2 pi eps)^{-1} exp(-|z - w|^2 / (2 eps))`. -/
noncomputable def planarHeatKernel (ε : ℝ) (z w : ℝ × ℝ) : ℝ :=
  (2 * Real.pi * ε)⁻¹ * Real.exp (-(((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) / (2 * ε)))

/-- Standard one-dimensional Brownian motion on `[0, 1]` under `P`. -/
def IsStdBrownian {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ → Ω → ℝ) (P : MeasureTheory.Measure Ω) : Prop :=
  MeasureTheory.IsProbabilityMeasure P ∧
  (∀ t : ℝ, Measurable (B t)) ∧
  (∀ ω : Ω, ContinuousOn (fun t : ℝ => B t ω) (Set.Icc 0 1)) ∧
  (∀ᵐ ω ∂P, B 0 ω = 0) ∧
  (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
    P.map (fun ω : Ω => B t ω - B s ω) =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (t - s))) ∧
  (∀ (m : ℕ) (t : Fin (m + 1) → ℝ),
    (∀ i : Fin (m + 1), t i ∈ Set.Icc (0 : ℝ) 1) → Monotone t →
    ProbabilityTheory.iIndepFun
      (fun (i : Fin m) (ω : Ω) => B (t i.succ) ω - B (t i.castSucc) ω) P)

/-- Two independent standard planar Brownian motions `W` and `W'` on `[0, 1]` under `P`. -/
def IsIndepPlanarBMs {Ω : Type*} [MeasurableSpace Ω]
    (W W' : ℝ → Ω → ℝ × ℝ) (P : MeasureTheory.Measure Ω) : Prop :=
  IsStdBrownian (fun t ω => (W t ω).1) P ∧
  IsStdBrownian (fun t ω => (W t ω).2) P ∧
  IsStdBrownian (fun t ω => (W' t ω).1) P ∧
  IsStdBrownian (fun t ω => (W' t ω).2) P ∧
  ProbabilityTheory.iIndepFun
    (fun (c : Fin 4) (ω : Ω) (t : ℝ) =>
      match c with
      | ⟨0, _⟩ => (W t ω).1
      | ⟨1, _⟩ => (W t ω).2
      | ⟨2, _⟩ => (W' t ω).1
      | ⟨3, _⟩ => (W' t ω).2) P

/-- Elementary dyadic Riemann-Ito sum of `log_+(|W_s - W'_t|^{-1}) dW_{1, s} dW'_{1, t}` over
`[0, 1]^2` at mesh `2^{-n}`. -/
noncomputable def dyadicDoubleLogSum {Ω : Type*}
    (W W' : ℝ → Ω → ℝ × ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), ∑ k ∈ Finset.range (2 ^ n),
    logPlusInv (W ((j : ℝ) / (2 : ℝ) ^ n) ω) (W' ((k : ℝ) / (2 : ℝ) ^ n) ω) *
      ((W (((j : ℝ) + 1) / (2 : ℝ) ^ n) ω).1 - (W ((j : ℝ) / (2 : ℝ) ^ n) ω).1) *
      ((W' (((k : ℝ) + 1) / (2 : ℝ) ^ n) ω).1 - (W' ((k : ℝ) / (2 : ℝ) ^ n) ω).1)

/-- The `L^2(P)` double stochastic integral
`I = int_0^1 int_0^1 log_+(|W_s - W'_t|^{-1}) dW_{1, s} dW'_{1, t}`. -/
def IsDoubleLogIntegral {Ω : Type*} [MeasurableSpace Ω]
    (W W' : ℝ → Ω → ℝ × ℝ) (P : MeasureTheory.Measure Ω) (I : Ω → ℝ) : Prop :=
  MeasureTheory.MemLp I 2 P ∧
  Filter.Tendsto
    (fun n : ℕ => ∫ ω, (dyadicDoubleLogSum W W' n ω - I ω) ^ 2 ∂P)
    Filter.atTop (nhds 0)

/-- Heat-kernel regularized planar mutual intersection local time
`J_eps = int_0^1 int_0^1 p_eps(W_s - W'_t) ds dt`. -/
noncomputable def approxIntersectionLocalTime {Ω : Type*}
    (W W' : ℝ → Ω → ℝ × ℝ) (ε : ℝ) (ω : Ω) : ℝ :=
  ∫ s in Set.Icc (0 : ℝ) 1, ∫ t in Set.Icc (0 : ℝ) 1,
    planarHeatKernel ε (W s ω) (W' t ω)

/-- Planar mutual intersection local time `J` between `W` and `W'` on `[0, 1]^2`. -/
def IsIntersectionLocalTime {Ω : Type*} [MeasurableSpace Ω]
    (W W' : ℝ → Ω → ℝ × ℝ) (P : MeasureTheory.Measure Ω) (J : Ω → ℝ) : Prop :=
  MeasureTheory.MemLp J 2 P ∧
  (∀ᵐ ω ∂P, 0 ≤ J ω) ∧
  Filter.Tendsto
    (fun ε : ℝ => ∫ ω, (approxIntersectionLocalTime W W' ε ω - J ω) ^ 2 ∂P)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

theorem main :
    (∃ (P : MeasureTheory.Measure (Fin 4 → ℕ → ℝ))
        (W W' : ℝ → (Fin 4 → ℕ → ℝ) → ℝ × ℝ)
        (I J : (Fin 4 → ℕ → ℝ) → ℝ),
      IsIndepPlanarBMs W W' P ∧
      IsDoubleLogIntegral W W' P I ∧
      IsIntersectionLocalTime W W' P J) ∧
    (∃ lam0 lam1 : ℝ, 0 < lam0 ∧ lam0 ≤ lam1 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
        (W W' : ℝ → Ω → ℝ × ℝ) (I J : Ω → ℝ),
        IsIndepPlanarBMs W W' P →
        IsDoubleLogIntegral W W' P I →
        IsIntersectionLocalTime W W' P J →
        (∀ lam mu : ℝ, lam ≠ 0 → |lam| < lam0 → 0 ≤ mu →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * I ω - mu * J ω)) ∂P < ⊤) ∧
        (∀ lam mu : ℝ, |lam| > lam1 → 0 ≤ mu →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * I ω - mu * J ω)) ∂P = ⊤)) := by
  sorry

end OMA.S_mo_476975
