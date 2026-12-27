import OMAReductions.R_arxiv_2411_07234_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step arxiv-2411.07234.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction arxiv-2411.07234.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @remuonageru

open MeasureTheory Filter Finset
open scoped Topology

-- The witnesses for a finite block may depend on the sample, so first
-- interchange the limit and integral on the original probability space.
private lemma mean_obstruction {U : Type} [MeasurableSpace U] {ν : Measure U}
    [IsProbabilityMeasure ν] {s : ℕ → U → ℝ} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hm : ∀ n, AEStronglyMeasurable (s n) ν)
    (hb : ∀ n, ∀ᵐ u ∂ν, 0 ≤ s n u ∧ s n u ≤ C)
    (hi : ∀ n, ∫ u, s n u ∂ν = c) :
    ¬ ∀ᵐ u ∂ν, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, s n u)
      atTop (𝓝 0) := by
  intro h
  let a := fun (N : ℕ) (u : U) => (N : ℝ)⁻¹ * ∑ n ∈ range N, s n u
  have hs (n) : Integrable (s n) ν := by
    apply (integrable_const C).mono' (hm n)
    filter_upwards [hb n] with u hu
    simpa [Real.norm_eq_abs, abs_of_nonneg hu.1] using hu.2
  have ha (N) : Integrable (a N) ν :=
    (integrable_finsetSum (range N) (f := s) fun i _ => hs i).const_mul _
  have hdom (N) : ∀ᵐ u ∂ν, ‖a N u‖ ≤ C := by
    filter_upwards [ae_all_iff.mpr hb] with u hu
    by_cases hN : N = 0
    · simpa [a, hN]
    have hpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hnonneg : 0 ≤ a N u := mul_nonneg (by positivity)
      (sum_nonneg fun i _ => (hu i).1)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    apply (inv_mul_le_iff₀ hpos).mpr
    simpa using (sum_le_sum (s := range N) (f := fun i => s i u)
      (g := fun _ => C) fun i _ => (hu i).2)
  have hl := tendsto_integral_of_dominated_convergence (F := a) (f := fun _ => 0)
    (fun _ => C) (fun N => (ha N).aestronglyMeasurable) (integrable_const C) hdom h
  have hconst : Tendsto (fun N => ∫ u, a N u ∂ν) atTop (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    dsimp only [a]
    rw [integral_const_mul, integral_finsetSum (range N) (f := s) (fun i _ => hs i)]
    simp [hi, inv_mul_cancel_left₀ hne]
  have hzero : c = 0 := by simpa using tendsto_nhds_unique hconst hl
  exact hc.ne' hzero

private lemma finite_mean {L : Type} {b : Finset L} {s : ℕ → ℝ} {a : L → ℕ → ℝ}
    (he : ∀ n, s n = ∑ l ∈ b, a l n)
    (h : ∀ l ∈ b, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, a l n)
        atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, s n) atTop (𝓝 0) := by
  have hs := tendsto_finsetSum (a := fun _ => (0 : ℝ))
    (f := fun l (N : ℕ) => (N : ℝ)⁻¹ * ∑ n ∈ range N, a l n) b h
  rw [sum_const_zero] at hs
  refine hs.congr' (Eventually.of_forall fun N => ?_)
  simp only [he, ← mul_sum]
  rw [sum_comm]

theorem OMA.solution : OMA.R_arxiv_2411_07234_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro X _ μ T g h
  obtain ⟨U, mU, ν, s, C, c, hν, hC, hc, hm, hb, hi, hblock⟩ := h
  letI : MeasurableSpace U := mU
  letI : IsProbabilityMeasure ν := hν
  by_contra hn
  apply mean_obstruction hC hc hm hb hi
  filter_upwards [hblock] with u hu
  obtain ⟨Y, mY, η, x, hp, hx, L, gL, χ, G, b, hχ, he⟩ := hu
  refine finite_mean he ?_
  intro l _
  by_contra hl
  exact hn ⟨Y, mY, η, x, hp, hx, L, gL, χ, G, l, hχ, hl⟩
