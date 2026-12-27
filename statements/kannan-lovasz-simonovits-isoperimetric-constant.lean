import Mathlib

/-!
# KLS 等周常数的一维均匀分布情形

原题 https://lefttosolve.com/p/kannan-lovasz-simonovits-isoperimetric-constant

给出各向同性均匀分布的完整等周剖面及其 Cheeger 常数。
外 Minkowski 内容取扩展非负实数值，以允许无穷大的边界测度。
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.S_kannan_lovasz_simonovits_isoperimetric_constant

noncomputable def density : ℝ → ℝ :=
  (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator (fun _ => 1 / (2 * Real.sqrt 3))

noncomputable def uniform : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (density x))

noncomputable def outerContent (μ : Measure ℝ) (A : Set ℝ) : ℝ≥0∞ :=
  liminf (fun ε : ℝ =>
    ENNReal.ofReal ((μ.real (Metric.cthickening ε A) - μ.real A) / ε)) (𝓝[>] 0)

noncomputable def cheeger (μ : Measure ℝ) : ℝ≥0∞ :=
  ⨅ A : Set ℝ, ⨅ (_ : MeasurableSet A ∧ 0 < μ.real A ∧ μ.real A < 1),
    outerContent μ A / ENNReal.ofReal (min (μ.real A) (1 - μ.real A))

theorem main :
    IsProbabilityMeasure uniform ∧
    Measurable density ∧ (∀ x : ℝ, 0 ≤ density x) ∧
    (∀ x y t : ℝ, 0 < t → t < 1 →
      density x ^ t * density y ^ (1 - t) ≤ density (t * x + (1 - t) * y)) ∧
    Integrable (fun x : ℝ => x) uniform ∧
    Integrable (fun x : ℝ => x ^ 2) uniform ∧
    (∫ x : ℝ, x ∂uniform) = 0 ∧
    (∫ x : ℝ, x ^ 2 ∂uniform) = 1 ∧
    (∀ p : ℝ, 0 < p → p < 1 →
      IsLeast {b : ℝ≥0∞ | ∃ A : Set ℝ, MeasurableSet A ∧ uniform.real A = p ∧
        outerContent uniform A = b} (ENNReal.ofReal (1 / (2 * Real.sqrt 3)))) ∧
    cheeger uniform = (ENNReal.ofReal (Real.sqrt 3))⁻¹ := by sorry

end OMA.S_kannan_lovasz_simonovits_isoperimetric_constant
