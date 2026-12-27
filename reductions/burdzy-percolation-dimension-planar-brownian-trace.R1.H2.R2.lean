import OMAReductions.R_burdzy_percolation_dimension_planar_brownian_trace_R1

/-!
# Positive mass through compact families of candidate arcs

Source: Krzysztof Burdzy, My favorite open problems, Problem 3.
https://sites.math.washington.edu/~burdzy/open_mathjax.php
Rational observation step: https://github.com/lefttosolve2/open-math-agents/pull/175432

H1 asks for a uniform lower bound on decreasing measurable approximation
events at each fixed dimension threshold. The arc may vary with the scale
and observation. The compact family consists entirely of injective curves
of the prescribed dimension or less. H2 isolates deterministic compactness.
Continuity from above is applied only to measurable approximations.
The uniform probability estimate is open.
-/

namespace OMA.R_burdzy_percolation_dimension_planar_brownian_trace_R1_H2_R2

open OMA.S_burdzy_percolation_dimension_planar_brownian_trace
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

private theorem lower_inter {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {E : ℕ → Set α} {c : ℝ≥0∞}
    (hE : Antitone E) (hmeas : ∀ m, MeasurableSet (E m))
    (hlower : ∀ m, c ≤ μ (E m)) : c ≤ μ (⋂ m, E m) := by
  rw [hE.measure_iInter (μ := μ) (fun m => (hmeas m).nullMeasurableSet)
    ⟨0, (measure_lt_top μ (E 0)).ne⟩]
  exact le_iInf hlower

/-- Uniform positive mass over approximation scales for each fixed n. -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ≥0 → Ω → ℝ), IsBrownianReal X P → IsBrownianReal Y P →
    IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P →
    ∀ n : ℕ, ∃ (K : Set (Icc (0 : ℝ) 1 → Plane)) (c : ℝ≥0∞)
      (E : ℕ → Set (Icc (0 : ℚ≥0) 1 → Plane)),
      IsCompact K ∧
      (∀ γ ∈ K, Continuous γ ∧ Function.Injective γ ∧
        dimH (range γ) ≤ 1 + (1/2 : ℝ≥0∞)^n) ∧
      0 < c ∧ Antitone E ∧ (∀ m, MeasurableSet (E m)) ∧
      (∀ m, c ≤ (P.map (fun ω (t : Icc (0 : ℚ≥0) 1) =>
        (X (t.1 : ℝ≥0) ω, Y (t.1 : ℝ≥0) ω))) (E m)) ∧
      ∀ m, ∀ w ∈ E m, ∃ γ ∈ K, ∀ t, ∃ r, dist (γ t) (w r) ≤ 1 / ((m : ℝ) + 1)

/-- Compactness in the pointwise topology suffices for trace containment. -/
def H2 : Prop :=
  ∀ (K : Set (Icc (0 : ℝ) 1 → Plane)) (w : Icc (0 : ℚ≥0) 1 → Plane),
    IsCompact K →
    (∀ m : ℕ, ∃ γ ∈ K, ∀ t, ∃ r, dist (γ t) (w r) ≤ 1 / ((m : ℝ) + 1)) →
    ∃ γ ∈ K, range γ ⊆ closure (range w)

theorem main : H1 → H2 → OMA.R_burdzy_percolation_dimension_planar_brownian_trace_R1.H2 := by
  intro approx compactArc Ω _ P _ X Y hX hY hXY n
  obtain ⟨K, c, E, hK, good, hc, anti, meas, lower, cover⟩ :=
    approx Ω P X Y hX hY hXY n
  let μ := P.map (fun ω (t : Icc (0 : ℚ≥0) 1) =>
    (X (t.1 : ℝ≥0) ω, Y (t.1 : ℝ≥0) ω))
  let A : Set (Icc (0 : ℚ≥0) 1 → Plane) :=
    {w | ∃ γ : Icc (0 : ℝ) 1 → Plane,
      IsJordanArcIn (closure (range w)) γ ∧ dimH (range γ) ≤ 1 + (1/2 : ℝ≥0∞)^n}
  change μ A ≠ 0
  have sub : (⋂ m, E m) ⊆ A := by
    intro w hw
    obtain ⟨γ, hγ, hin⟩ := compactArc K w hK (fun m => cover m w (mem_iInter.mp hw m))
    obtain ⟨hcont, hinj, hdim⟩ := good γ hγ
    exact ⟨γ, ⟨hcont, hinj, hin⟩, hdim⟩
  have lb : c ≤ μ (⋂ m, E m) := lower_inter μ anti meas lower
  exact ne_of_gt (lt_of_lt_of_le hc (lb.trans (measure_mono sub)))

end OMA.R_burdzy_percolation_dimension_planar_brownian_trace_R1_H2_R2
