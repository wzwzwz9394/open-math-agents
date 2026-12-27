import OMAReductions.R_Erdos1002_erdos_1002_R1

open Filter Finset MeasureTheory Set
open scoped Topology NNReal

namespace OMA.R_Erdos1002_erdos_1002_R1_H1_R1

/-- Exact finite quadrature. Every k ≤ n with k positive divides q, so all jumps
are grid boundaries. In centered cell coordinates the slope before normalization
is -1/n!, independent of the cell. Pair reflected midpoints to cancel sines. -/
def H1 : Prop :=
  let sample : ℕ → ℝ → ℝ := fun n t ↦
    let q := (∑ k ∈ Icc (1 : ℕ) n, k) * n.factorial
    (∑ j ∈ range q, Real.cos (t / Real.log n *
      ∑ k ∈ Icc (1 : ℕ) n,
        ((1 : ℝ) / 2 - ((((2*j+1)*k) % (2*q) : ℕ) : ℝ) / (2*q)))) / q
  let cell : Measure ℝ := volume.restrict (Ioo (-(1/2 : ℝ)) (1/2))
  ∀ (n : ℕ), 2 ≤ n → ∀ (t : ℝ),
    charFun ((volume.restrict (Ioo (0 : ℝ) 1)).map (fun α : ℝ ↦
      (1 / Real.log n) * ∑ k ∈ Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * k)))) t =
    (sample n t : ℂ) * charFun cell ((-t / Real.log n) * (1 / (n.factorial : ℝ)))

/-- Arithmetic cancellation problem involving only finite real cosine averages. -/
def H2 : Prop :=
  let sample : ℕ → ℝ → ℝ := fun n t ↦
    let q := (∑ k ∈ Icc (1 : ℕ) n, k) * n.factorial
    (∑ j ∈ range q, Real.cos (t / Real.log n *
      ∑ k ∈ Icc (1 : ℕ) n,
        ((1 : ℝ) / 2 - ((((2*j+1)*k) % (2*q) : ℕ) : ℝ) / (2*q)))) / q
  ∀ t : ℝ, Tendsto (fun n : ℕ ↦ sample n t) atTop (𝓝 (Real.exp (-|t| / (2 * Real.pi))))

/-- Fourier transform of a single fixed Cauchy density. -/
def H3 : Prop :=
  let γ : ℝ≥0 := ⟨(2 * Real.pi)⁻¹, by positivity⟩
  ∀ t : ℝ, (Real.exp (-|t| / (2 * Real.pi)) : ℂ) =
    charFun (ProbabilityTheory.cauchyMeasure 0 γ) t

theorem main : H1 → H2 → H3 → OMA.R_Erdos1002_erdos_1002_R1.H1 := by
  intro h1 h2 h3 t
  let cell : Measure ℝ := volume.restrict (Ioo (-(1/2 : ℝ)) (1/2))
  have hf : Tendsto (fun n : ℕ ↦ 1 / (n.factorial : ℝ)) atTop (𝓝 0) := by
    simpa using FloorSemiring.tendsto_pow_div_factorial_atTop (1 : ℝ)
  have hl : Tendsto (fun n : ℕ ↦ -t / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hm : cell Set.univ = 1 := by
    norm_num [cell, Real.volume_Ioo]
  letI : IsProbabilityMeasure cell := ⟨hm⟩
  have hc : Tendsto (fun n : ℕ ↦ charFun cell ((-t / Real.log n) *
      (1 / (n.factorial : ℝ)))) atTop (𝓝 1) := by
    have hu : Continuous (charFun cell) := continuous_charFun
    simpa [Function.comp_def, charFun_zero] using (hu.tendsto _).comp (hl.mul hf)
  have hp := (Complex.continuous_ofReal.continuousAt.tendsto.comp (h2 t)).mul hc
  rw [mul_one, h3 t] at hp
  exact hp.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ (h1 n hn t).symm)

end OMA.R_Erdos1002_erdos_1002_R1_H1_R1
