import OMAStatements.S_mo_302523

open OMA.S_mo_302523 Filter MeasureTheory Finset

-- With X = number of visits and D = C + n p, a missed box has (X - D)^2 >= D^2. Markov's inequality for (X - D)^2,
-- whose mean is at most C D by the row bound, gives the miss probability C / D. The lower bound is the union bound.
theorem OMA.solution : type_of% @OMA.S_mo_302523.main := by
  refine ⟨fun hit => eventually_all.2 fun b => (em (∃ i, hit b i)).elim (fun ⟨i, h⟩ => (eventually_gt_atTop i).mono (by grind)) fun h => .of_forall (by grind), ?_⟩
  intro B Ω _ _ μ _ A p C n h x y m e r
  have z b : max 0 (1 - n * p b) ≤ μ.real (missed (A b) n) ∧ μ.real (missed (A b) n) ≤ C b / (C b + n * p b) := by
    generalize A b = A, p b = p, C b = C, x b = x, y b = y, m b = m, e b = e, r b = r at *
    let f s := Set.indicator s (1 : Ω → ℝ)
    have I s (h : MeasurableSet s) : Integrable (f s) μ := (integrable_const 1).indicator h
    have E s (h : MeasurableSet s) : ∫ ω, f s ω ∂μ = μ.real s := integral_indicator_one h
    obtain ⟨D, d⟩ : ∃ D, D = C + n * p := ⟨_, rfl⟩
    have v : 0 < D := d ▸ by positivity
    have q ω : (∑ i ∈ range n, f (A i) ω - D) ^ 2 = ∑ i ∈ range n, ∑ j ∈ range n, f (A i ∩ A j) ω - 2 * D * ∑ i ∈ range n, f (A i) ω + D ^ 2 := by
      simp [f, Set.inter_indicator_one, ← mul_sum, ← sum_mul]
      ring
    have t : μ.real (missed A n) ≤ μ.real {x | D ^ 2 ≤ (∑ i ∈ range n, f (A i) x - D) ^ 2} := measureReal_mono fun x h => by
      rw [Set.mem_ofPred, sum_eq_zero fun i j => Set.indicator_of_notMem (by simp_all [missed]) _]
      simp
    have k := (mul_le_mul_of_nonneg_left t (sq_nonneg D)).trans (mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => sq_nonneg _) (by simp_rw [q]; fun_prop (disch := measurability)) _)
    simp only [q] at k
    simp (disch := fun_prop (disch := measurability)) only [integral_add, integral_sub, integral_const_mul, integral_finsetSum] at k
    have u := sum_le_sum r
    simp [E, m, MeasurableSet.inter, e, sum_sub_distrib] at k u
    constructor
    · refine max_le measureReal_nonneg ?_
      rw [missed, probReal_compl_eq_one_sub (by measurability)]
      have := measureReal_biUnion_finset_le (μ := μ) (range n) A
      simp_all
      linarith
    rw [← d, le_div_iff₀ v]
    refine le_of_mul_le_mul_left ?_ v
    subst d
    linarith
  have s := sum_le_sum fun b (_ : b ∈ univ) => (z b).2
  exact ⟨z, s, (measureReal_iUnion_fintype_le _).trans s⟩
