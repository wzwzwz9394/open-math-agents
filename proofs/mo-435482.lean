import OMAStatements.S_mo_435482

open Filter MeasureTheory Topology
open scoped ENNReal

private lemma liminf_add_le' {ι : Type*} {L : Filter ι} (u v : ι → ℝ≥0∞) :
    liminf u L + liminf v L ≤ liminf (fun i => u i + v i) L := by
  simp only [liminf_eq_iSup_iInf]
  exact ENNReal.biSup_add_biSup_le' ⟨Set.univ, univ_mem⟩ ⟨Set.univ, univ_mem⟩ fun s hs t ht =>
    le_iSup₂_of_le (s ∩ t) (inter_mem hs ht) <| le_iInf₂ fun _ ha =>
      add_le_add (biInf_le _ ha.1) (biInf_le _ ha.2)

private lemma lintegral_le_liminf {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] {L : Filter ι} {μ : Measure Ω} {μs : ι → Measure Ω}
    (h : ∀ U, IsOpen U → μ U ≤ liminf (fun i => μs i U) L)
    (g : Ω → ℝ≥0∞) (hg : ∀ t, IsOpen {x | t < g x}) :
    ∫⁻ x, g x ∂μ ≤ liminf (fun i => ∫⁻ x, g x ∂(μs i)) L := by
  rcases L.eq_or_neBot with rfl | _
  · simp
  let t (N k : ℕ) : ℝ≥0∞ := ((k + 1 : ℕ) : ℝ≥0∞) / N
  let I (N k : ℕ) : Set Ω := {y | t N k < g y}
  let s (N : ℕ) (x : Ω) : ℝ≥0∞ := ∑ k ∈ Finset.range (N * N), (I N k).indicator (fun _ => (N : ℝ≥0∞)⁻¹) x
  have hI (N k : ℕ) : MeasurableSet (I N k) := (hg (t N k)).measurableSet
  have hsm (N : ℕ) : Measurable (s N) :=
    Finset.measurable_sum _ fun k _ => measurable_const.indicator (hI N k)
  have hsi (ν : Measure Ω) (N : ℕ) : ∫⁻ x, s N x ∂ν =
      ∑ k ∈ Finset.range (N * N), (N : ℝ≥0∞)⁻¹ * ν (I N k) := by
    rw [lintegral_finsetSum _ fun k _ => measurable_const.indicator (hI N k)]
    exact Finset.sum_congr rfl fun k _ => lintegral_indicator_const (hI N k) _
  have hsum_li (m : ℕ) (u : ℕ → ι → ℝ≥0∞) :
      ∑ k ∈ Finset.range m, liminf (u k) L ≤ liminf (fun i => ∑ k ∈ Finset.range m, u k i) L := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      exact (add_le_add ih le_rfl).trans (liminf_add_le' _ (u m))
  have hle (N : ℕ) (a : ℝ≥0∞) (j : ℕ) :
      ∑ k ∈ Finset.range j, (if t N k < a then (N : ℝ≥0∞)⁻¹ else 0) ≤ a := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      by_cases hj : t N j < a
      · rw [if_pos hj]
        exact (add_le_add (Finset.sum_le_sum fun k _ => by
            split_ifs
            · exact le_rfl
            · exact zero_le) le_rfl).trans <| by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← add_one_mul, ← div_eq_mul_inv]
          dsimp only [t] at hj; push_cast at hj; exact hj.le
      · rw [if_neg hj, add_zero]; exact ih
  have hpt (x : Ω) : g x ≤ liminf (fun N => s N x) atTop :=
    ENNReal.le_of_forall_nnreal_lt fun r hr => by
      obtain ⟨q, hrq, hqa⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
      have hrq' : (r : ℝ) < q := by exact_mod_cast ENNReal.coe_lt_coe.mp hrq
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (q : ℝ) (1 / ((q : ℝ) - r)))
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hNq : (q : ℝ) < N := (le_max_left _ _).trans_lt (hN₀.trans_le (by exact_mod_cast hN))
      have hNr : 1 / ((q : ℝ) - r) < N := (le_max_right _ _).trans_lt (hN₀.trans_le (by exact_mod_cast hN))
      have hNp : (0 : ℝ) < N := q.coe_nonneg.trans_lt hNq
      set m := ⌊(N : ℝ) * q⌋₊
      have hcast (a : ℕ) : (a : ℝ≥0∞) / N = ENNReal.ofReal ((a : ℝ) / N) := by
        rw [ENNReal.ofReal_div_of_pos hNp, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      have h1 : (r : ℝ≥0∞) ≤ (m : ℝ≥0∞) / N := by
        rw [← ENNReal.ofReal_coe_nnreal, hcast]
        refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hNp).2 ?_)
        have hqr : 0 < (q : ℝ) - r := sub_pos.2 hrq'
        have : 1 / ((q : ℝ) - r) * ((q : ℝ) - r) = 1 := by field_simp [hqr.ne']
        nlinarith [Nat.sub_one_lt_floor ((N : ℝ) * q)]
      refine h1.trans <| (show (m : ℝ≥0∞) / N = ∑ _ ∈ Finset.range m, (N : ℝ≥0∞)⁻¹ by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv]).trans_le ?_
      refine (Finset.sum_congr rfl fun k hk => ?_).trans_le
        (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr
          (Nat.floor_le_of_le (by push_cast; nlinarith))))
      rw [Set.indicator_of_mem]
      refine lt_of_le_of_lt ?_ hqa
      rw [← ENNReal.ofReal_coe_nnreal, show t N k = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) / N) from hcast (k + 1)]
      refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hNp).2 ?_)
      have hkm : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Finset.mem_range.mp hk
      linarith [Nat.floor_le (show 0 ≤ (N : ℝ) * q by positivity)]
  refine (lintegral_mono hpt).trans <| (lintegral_liminf_le hsm).trans <|
    liminf_le_of_frequently_le' <| .of_forall fun N => ?_
  rcases Nat.eq_zero_or_pos N with rfl | hNp
  · simp [s]
  rw [hsi]
  refine (Finset.sum_le_sum fun k _ => ?_).trans <|
      (hsum_li (N * N) (fun k i => (N : ℝ≥0∞)⁻¹ * μs i (I N k))).trans ?_
  · rw [ENNReal.liminf_const_mul_of_ne_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hNp.ne'))]
    gcongr; exact h _ (hg (t N k))
  · have hEq : (fun i => ∑ k ∈ Finset.range (N * N), (N : ℝ≥0∞)⁻¹ * μs i (I N k)) =
        fun i => ∫⁻ x, s N x ∂(μs i) := funext fun i => (hsi (μs i) N).symm
    rw [hEq]
    exact liminf_le_liminf <| .of_forall fun i => lintegral_mono fun x => by
      simpa [s, I, Set.indicator_apply] using hle N (g x) (N * N)

theorem OMA.solution : type_of% @OMA.S_mo_435482.main := by
  intro E _ _ _ D _ _ _ μs μ
  have htau : @Tendsto D (ProbabilityMeasure E) μs atTop
      (@nhds (ProbabilityMeasure E) (OMA.S_mo_435482.tau E) μ) ↔
      ∀ f : BoundedContinuousFunction E ℝ, Tendsto (fun i => ∫ x, f x ∂(μs i : Measure E)) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
    simp only [nhds_iInf, tendsto_iInf, nhds_induced, tendsto_comap_iff]; rfl
  tfae_have 1 → 2 := fun hT f ⟨C, hC⟩ hl => htau.1 hT
    ⟨⟨f, hl.choose_spec.continuous⟩, 2 * C, fun x y => by
      rw [Real.dist_eq]; linarith [abs_sub (f x) (f y), hC x, hC y]⟩
  tfae_have 2 → 4 := fun h2 => limsup_measure_closed_le_iff_liminf_measure_open_ge.mp fun F hF =>
    ENNReal.le_of_forall_pos_le_add fun ε hε _ => by
      have hε' : (0 : ℝ) < ε := hε
      let fs (n : ℕ) (x : E) : ℝ := thickenedIndicator (δ := (1 : ℝ) / (n + 1)) (by positivity) F x
      obtain ⟨M, hM⟩ := eventually_atTop.mp <|
        (tendsto_integral_thickenedIndicator_of_isClosed μ hF (δs := fun n => (1 : ℝ) / (n + 1))
          (fun _ => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat).eventually_lt_const
          (show (μ : Measure E).real F < (μ : Measure E).real F + ε / 2 by linarith)
      have hlim := h2 (fs M)
        ⟨1, fun x => abs_le.2 ⟨by linarith [show 0 ≤ fs M x by simp [fs]],
          thickenedIndicator_le_one _ _ _⟩⟩
        ⟨_, lipschitzWith_thickenedIndicator (δ := (1 : ℝ) / (M + 1)) (by positivity) F⟩
      refine limsup_le_of_le (by isBoundedDefault) <|
        (hlim.eventually_le_const (show ∫ x, fs M x ∂(μ : Measure E) <
          ∫ x, fs M x ∂(μ : Measure E) + ε / 2 by linarith)).mono fun i hi => ?_
      rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (measure_ne_top _ F),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add measureReal_nonneg hε'.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle' : ∫ x, F.indicator (1 : E → ℝ) x ∂(μs i : Measure E) ≤
          ∫ x, fs M x ∂(μs i : Measure E) :=
        integral_mono
          ((integrable_indicator_iff hF.measurableSet).mpr (integrable_const _).integrableOn)
          (integrable_thickenedIndicator _ _)
          fun x => by
            have h := indicator_le_thickenedIndicator (δ := (1 : ℝ) / (M + 1)) (by positivity) F x
            by_cases hx : x ∈ F <;> (simp [fs, hx] at h ⊢; try exact h)
      rw [integral_indicator_one hF.measurableSet] at hle'
      linarith [hM M le_rfl]
  tfae_have 4 → 3 := fun h4 f hf c _ => lintegral_le_liminf h4 _ <|
    ((ENNReal.continuous_ofReal.comp (continuous_sub_right c)).comp_lowerSemicontinuous hf
      fun _ _ hab => ENNReal.ofReal_le_ofReal (by simp only; linarith)).isOpen_preimage
  tfae_have 3 → 1 := fun h3 => htau.2 <|
    BoundedContinuousFunction.tendsto_integral_of_forall_integral_le_liminf_integral fun f hf => by
      have same : ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure E) ≤
          liminf (fun i => ∫⁻ x, ENNReal.ofReal (f x) ∂(μs i : Measure E)) atTop := by
        simpa using h3 f f.continuous.lowerSemicontinuous 0 hf
      have bnd (i : D) : ∫⁻ x, ENNReal.ofReal (f x) ∂(μs i : Measure E) ≤ ‖f‖₊ :=
        (lintegral_mono (g := fun _ => (‖f‖₊ : ℝ≥0∞)) fun x => by
          have hx : 0 ≤ f x := hf x
          change ENNReal.ofReal (f x) ≤ ‖f‖₊
          rw [ENNReal.ofReal_eq_coe_nnreal hx]
          exact ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (by
            simpa [Real.norm_of_nonneg hx] using f.norm_coe_le_norm x))).trans_eq
          (by rw [lintegral_const, measure_univ, mul_one])
      have htop : liminf (fun i => ∫⁻ x, ENNReal.ofReal (f x) ∂(μs i : Measure E)) atTop ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top (liminf_le_of_le (by isBoundedDefault)
          fun _ hx => let ⟨i, hi⟩ := hx.exists; hi.trans (bnd i))
      have hint (ν : Measure E) : ∫ x, f x ∂ν = (∫⁻ x, ENNReal.ofReal (f x) ∂ν).toReal :=
        integral_eq_lintegral_of_nonneg_ae (.of_forall hf)
          f.continuous.measurable.aestronglyMeasurable
      rw [hint]; simp_rw [hint]
      rw [ENNReal.liminf_toReal_eq ENNReal.coe_ne_top (.of_forall bnd)]
      exact ENNReal.toReal_mono htop same
  tfae_have 4 → 5 := fun h4 _ _ hA => tendsto_measure_of_null_frontier h4 hA
  tfae_have 5 → 4 := fun h5 U hU =>
    le_liminf_measure_open_of_forall_tendsto_measure (fun hE hfr => h5 _ hE hfr) U hU
  tfae_finish
