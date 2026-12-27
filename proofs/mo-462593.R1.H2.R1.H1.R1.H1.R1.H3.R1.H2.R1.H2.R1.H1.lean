import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology BoundedContinuousFunction

noncomputable section

namespace OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1

private theorem integrableOfBound {C : Type*} [MeasurableSpace C] {η : Measure C}
    [IsFiniteMeasure η] {f : C → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) : Integrable f η :=
  (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ hB)

private theorem measurableIntegralRight {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Y} [SFinite μ] {f : X → Y → ℝ}
    (hf : Measurable (fun p : X × Y => f p.1 p.2)) :
    Measurable (fun x => ∫ y, f x y ∂μ) :=
  (hf.stronglyMeasurable.integral_prod_right (ν := μ)).measurable

-- Moving the starting point translates the first step density in L¹.
private theorem smoothMoments {C : Type*} [Group C] [TopologicalSpace C]
    [IsTopologicalGroup C] [LocallyCompactSpace C] [SecondCountableTopology C] [T2Space C]
    [MeasurableSpace C] [BorelSpace C]
    (κ η : Measure C) [κ.IsHaarMeasure] [IsProbabilityMeasure η] (hη : η ≪ κ)
    (f : C → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B)
    (laws : ℕ → Measure C) [∀ n, IsProbabilityMeasure (laws n)] :
    Equicontinuous (fun n p => ∫ z, f (p * z) ∂(η ∗ₘ laws n)) := by
  let d : C → ℝ := fun x => (η.rnDeriv κ x).toReal
  have hd : Integrable d κ :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top _ _).ne
  let D (p : C) : C →₁[κ] ℝ :=
    Lp.compMeasurePreserving (fun x => p⁻¹ * x) (measurePreserving_mul_left κ p⁻¹) (hd.toL1 d)
  have hD : Continuous D := by
    have hc : Continuous (fun p : C => (⟨fun x => p⁻¹ * x, by fun_prop⟩ : C(C, C))) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun q : C × C => q.1⁻¹ * q.2)
      exact continuous_fst.inv.mul continuous_snd
    exact continuous_const.compMeasurePreservingLp hc
      (fun p => measurePreserving_mul_left κ p⁻¹) ENNReal.one_ne_top
  have hDa (p : C) : (D p : C → ℝ) =ᵐ[κ] fun x => d (p⁻¹ * x) :=
    (Lp.coeFn_compMeasurePreserving _ _).trans
      ((measurePreserving_mul_left κ p⁻¹).quasiMeasurePreserving.ae_eq_comp hd.coeFn_toL1)
  let H (n : ℕ) (x : C) := ∫ y, f (x * y) ∂laws n
  have hHm (n : ℕ) : Measurable (H n) := measurableIntegralRight (by fun_prop)
  have hHb (n : ℕ) (x : C) : ‖H n x‖ ≤ B := by
    simpa using (norm_integral_le_of_norm_le_const (μ := laws n) (ae_of_all _ fun y => hB (x * y)))
  have hrep (n : ℕ) (p : C) :
      (∫ z, f (p * z) ∂(η ∗ₘ laws n)) = ∫ x, D p x * H n x ∂κ := by
    rw [integral_mconv (integrableOfBound (by fun_prop) (fun z => hB (p * z)))]
    simp only [← mul_assoc]
    change (∫ x, H n (p * x) ∂η) = _
    rw [← integral_toReal_rnDeriv_mul hη]
    calc
      _ = ∫ x, d (p⁻¹ * x) * H n x ∂κ := by
        simpa [mul_assoc, d] using
          (measurePreserving_mul_left κ p).integral_comp
            (MeasurableEquiv.mulLeft p).measurableEmbedding
            (fun x => d (p⁻¹ * x) * H n x)
      _ = _ := integral_congr_ae ((hDa p).symm.mul (ae_eq_refl (H n)))
  have hi (p : C) (n : ℕ) : Integrable (fun x => D p x * H n x) κ := by
    refine ((L1.integrable_coeFn (D p)).norm.mul_const B).mono'
      ((Lp.aestronglyMeasurable (D p)).mul (hHm n).aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hHb n x) (norm_nonneg _)
  have hdiff (n : ℕ) (p q : C) :
      dist (∫ z, f (p * z) ∂(η ∗ₘ laws n)) (∫ z, f (q * z) ∂(η ∗ₘ laws n)) ≤
        dist (D p) (D q) * B := by
    rw [hrep, hrep, dist_eq_norm, ← integral_sub (hi p n) (hi q n), L1.dist_eq_integral_dist,
      ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((L1.integrable_coeFn (D p)).sub
      (L1.integrable_coeFn (D q)) |>.norm.mul_const B) (ae_of_all _ fun x => ?_)
    rw [← sub_mul, norm_mul, dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hHb n x) (norm_nonneg _)
  intro p
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have ht : Tendsto (fun q => dist (D p) (D q) * B) (𝓝 p) (𝓝 0) := by
    have hc : Continuous (fun q => dist (D p) (D q) * B) :=
      (continuous_const.dist hD).mul continuous_const
    simpa only [dist_self, zero_mul] using hc.tendsto p
  filter_upwards [ht (gt_mem_nhds hε)] with q hq n
  exact (hdiff n p q).trans_lt hq


variable {C : Type*} [Group C] [MeasurableSpace C] [MeasurableMul₂ C]

private def walk (η : Measure C) : ℕ → Measure C
  | 0 => Measure.dirac 1
  | n + 1 => η ∗ₘ walk η n

private instance walkProbability (η : Measure C) [IsProbabilityMeasure η] (n : ℕ) :
    IsProbabilityMeasure (walk η n) := by
  induction n with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih =>
    change IsProbabilityMeasure (η ∗ₘ walk η n)
    infer_instance

private def average (η : Measure C) (n : ℕ) : Measure C :=
  ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), walk η i

private instance averageProbability (η : Measure C) [IsProbabilityMeasure η] (n : ℕ) :
    IsProbabilityMeasure (average η n) := by
  constructor
  simp [average, Measure.coe_finsetSum, ENNReal.inv_mul_cancel]

private theorem averageIntegral (η : Measure C) [IsProbabilityMeasure η]
    (f : C → ℝ) (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (n : ℕ) :
    (∫ x, f x ∂average η n) =
      ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1), ∫ x, f x ∂walk η i := by
  rw [average, integral_smul_measure,
    integral_finsetSum_measure (fun i _ => integrableOfBound hf hB)]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp [smul_eq_mul]

private theorem momentStep (η : Measure C) [IsProbabilityMeasure η]
    (f : C → ℝ) (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (ξ : Measure C) [IsProbabilityMeasure ξ] (p : C) :
    (∫ x, (∫ y, f ((p * x) * y) ∂ξ) ∂η) = ∫ z, f (p * z) ∂(η ∗ₘ ξ) := by
  rw [integral_mconv (integrableOfBound (by fun_prop) (fun z => hB (p * z)))]
  simp only [mul_assoc]

private theorem averagedMoment (η : Measure C) [IsProbabilityMeasure η]
    (f : C → ℝ) (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (n : ℕ) (p : C) :
    (∫ z, f (p * z) ∂(η ∗ₘ average η n)) =
      ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1), ∫ z, f (p * z) ∂walk η (i + 1) := by
  rw [← momentStep η f hf hB]
  have hAvg (x : C) := averageIntegral η (fun z => f ((p * x) * z))
    (hf.comp (measurable_const.mul measurable_id)) (fun z => hB ((p * x) * z)) n
  simp_rw [hAvg]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact momentStep η f hf hB (walk η i) p
  · intro i _
    apply integrableOfBound (B := B)
    · exact measurableIntegralRight (by fun_prop)
    · intro x
      simpa using (norm_integral_le_of_norm_le_const (μ := walk η i)
        (ae_of_all _ fun y => hB ((p * x) * y)))

-- The difference between consecutive Cesàro averages is a pair of endpoint terms.
private theorem averagedDefect (η : Measure C) [IsProbabilityMeasure η]
    (f : C → ℝ) (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (p : C) :
    Tendsto (fun n => (∫ x, (∫ z, f ((p * x) * z) ∂(η ∗ₘ average η n)) ∂η) -
        (∫ z, f (p * z) ∂(η ∗ₘ average η n))) atTop (𝓝 0) := by
  let I (i : ℕ) := ∫ z, f (p * z) ∂walk η (i + 1)
  have hI (i : ℕ) : ‖I i‖ ≤ B := by
    simpa [I] using (norm_integral_le_of_norm_le_const (μ := walk η (i + 1))
      (ae_of_all _ fun y => hB (p * y)))
  have hEq (n : ℕ) :
      (∫ x, (∫ z, f ((p * x) * z) ∂(η ∗ₘ average η n)) ∂η) -
        (∫ z, f (p * z) ∂(η ∗ₘ average η n)) =
        ((n : ℝ) + 1)⁻¹ * (I (n + 1) - I 0) := by
    simp_rw [averagedMoment η f hf hB]
    rw [integral_const_mul, integral_finsetSum]
    · simp_rw [momentStep η f hf hB]
      change ((n : ℝ) + 1)⁻¹ * (∑ i ∈ Finset.range (n + 1), I (i + 1)) -
        ((n : ℝ) + 1)⁻¹ * (∑ i ∈ Finset.range (n + 1), I i) = _
      rw [← mul_sub]
      congr 1
      have h := Finset.sum_range_succ' I (n + 1)
      rw [Finset.sum_range_succ] at h
      linarith
    · intro i _
      apply integrableOfBound (B := B)
      · exact measurableIntegralRight (by fun_prop)
      · intro x
        simpa using (norm_integral_le_of_norm_le_const (μ := walk η (i + 1))
          (ae_of_all _ fun y => hB ((p * x) * y)))
  simp_rw [hEq]
  have hLimit : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (2 * B)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa using (tendsto_inv_atTop_zero.comp h).mul_const (2 * B)
  refine squeeze_zero_norm ?_ hLimit
  · intro n
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      ‖I (n + 1) - I 0‖ ≤ ‖I (n + 1)‖ + ‖I 0‖ := norm_sub_le _ _
      _ ≤ 2 * B := by linarith [hI (n + 1), hI 0]

private theorem harmonicKernel {G A C K : Type} [Group G] [Group A] [Group C]
    [TopologicalSpace C] [IsTopologicalGroup C] [LocallyCompactSpace C]
    [SecondCountableTopology C] [T2Space C] [MeasurableSpace C] [BorelSpace C]
    [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K] [MeasurableSpace K]
    [BorelSpace K] [MulAction A K] [ContinuousConstSMul A K]
    (ρ : G →* C) (θ : G →* A) (ψ : C → K) (hψ : Measurable ψ)
    (hEquiv : ∀ g p, ψ (ρ g * p) = θ g • ψ p)
    (κ η : Measure C) [κ.IsHaarMeasure] [IsProbabilityMeasure η] (hη : η ≪ κ) :
    ∃ F : C → ProbabilityMeasure K,
      (∀ g p, (F (ρ g * p) : Measure K) = (F p : Measure K).map (θ g • ·)) ∧
      ∀ f : K →ᵇ ℝ, ∃ u : C →ᵇ ℝ,
        (∀ p, u p = ∫ x, f x ∂(F p : Measure K)) ∧
        ∀ p, (∫ z, u (p * z) ∂η) = u p := by
  let F₀ (n : ℕ) (p : C) : ProbabilityMeasure K :=
    ProbabilityMeasure.map (⟨η ∗ₘ average η n, inferInstance⟩ : ProbabilityMeasure C)
      (f := fun z => ψ (p * z)) ((hψ.comp (measurable_const.mul measurable_id)).aemeasurable)
  have hF₀ (n : ℕ) (p : C) (f : K →ᵇ ℝ) :
      (∫ x, f x ∂(F₀ n p : Measure K)) = ∫ z, f (ψ (p * z)) ∂(η ∗ₘ average η n) :=
    integral_map (by fun_prop) (by fun_prop)
  have hF₀eq (n : ℕ) (g : G) (p : C) :
      (F₀ n (ρ g * p) : Measure K) = (F₀ n p : Measure K).map (θ g • ·) := by
    change Measure.map _ _ = Measure.map _ (Measure.map _ _)
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext z
    exact (congrArg ψ (mul_assoc _ _ _)).trans (hEquiv g (p * z))
  -- First take a pointwise cluster point, then extract a subsequence on a countable dense set.
  obtain ⟨F, _, hCluster⟩ := isCompact_univ.exists_mapClusterPt (f := atTop)
    (u := F₀) (by simp)
  let l : Filter ℕ := Filter.comap F₀ (𝓝 F) ⊓ atTop
  have : l.NeBot := by
    simpa [l, MapClusterPt, ClusterPt, ← Filter.push_pull', Filter.map_neBot_iff] using hCluster
  have hWeak : Tendsto F₀ l (𝓝 F) := tendsto_comap.mono_left inf_le_left
  have hMom (f : K →ᵇ ℝ) :
      Equicontinuous (fun n p => ∫ x, f x ∂(F₀ n p : Measure K)) := by
    simp_rw [hF₀]
    exact smoothMoments κ η hη (f ∘ ψ) (f.continuous.measurable.comp hψ) ‖f‖
      (fun x => f.norm_coe_le_norm (ψ x)) (average η)
  let u (f : K →ᵇ ℝ) (p : C) := ∫ x, f x ∂(F p : Measure K)
  have hu (f : K →ᵇ ℝ) : Continuous (u f) := by
    apply Filter.Tendsto.continuous_of_equicontinuous (l := l) _ (hMom f)
    apply tendsto_pi_nhds.mpr
    intro p
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_pi_nhds.mp hWeak p)) f
  obtain ⟨D, hDc, hDense⟩ := exists_countable_dense C
  have : Countable D := hDc.to_subtype
  let restrict (a : C → ProbabilityMeasure K) (x : D) := a x
  have hRestrict : Continuous restrict := continuous_pi fun x => continuous_apply (x : C)
  have hc := hCluster.continuousAt_comp hRestrict.continuousAt
  obtain ⟨s, hs, hSub⟩ := hc.tendsto_subseq
  have hLim (f : K →ᵇ ℝ) (p : C) :
      Tendsto (fun n => ∫ x, f x ∂(F₀ (s n) p : Measure K)) atTop (𝓝 (u f p)) := by
    have heq : Equicontinuous (fun n p => ∫ x, f x ∂(F₀ (s n) p : Measure K)) :=
      (hMom f).comp s
    refine (heq p).tendsto_of_mem_closure ((hu f).continuousAt.mono_left nhdsWithin_le_nhds)
      (fun y hy => ?_) (hDense p)
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_pi_nhds.mp hSub ⟨y, hy⟩)) f
  refine ⟨F, ?_, fun f => ?_⟩
  · intro g p
    have hsmul : Continuous (θ g • · : K → K) := continuous_const_smul _
    have ht := (ProbabilityMeasure.continuous_map hsmul).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp hWeak p)
    have heq : (fun n => F₀ n (ρ g * p)) =
        fun n => (F₀ n p).map hsmul.measurable.aemeasurable := by
      funext n
      exact Subtype.ext (hF₀eq n g p)
    change Tendsto (fun n => (F₀ n p).map hsmul.measurable.aemeasurable) l
      (𝓝 ((F p).map hsmul.measurable.aemeasurable)) at ht
    rw [← heq] at ht
    exact congrArg ProbabilityMeasure.toMeasure
      (tendsto_nhds_unique (tendsto_pi_nhds.mp hWeak (ρ g * p)) ht)
  · have hbound (p : C) : ‖u f p‖ ≤ ‖f‖ := by
      simpa [u] using (norm_integral_le_of_norm_le_const (μ := (F p : Measure K))
        (ae_of_all _ f.norm_coe_le_norm))
    let uf : C →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨u f, hu f⟩ (2 * ‖f‖)
      (fun p q => by
        change dist (u f p) (u f q) ≤ _
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [hbound p, hbound q]))
    refine ⟨uf, fun _ => rfl, fun p => ?_⟩
    let v (n : ℕ) (q : C) := ∫ x, f x ∂(F₀ (s n) q : Measure K)
    have hv (n : ℕ) : Continuous (v n) :=
      (hMom f).continuous (s n)
    have hi : Tendsto (fun n => ∫ z, v n (p * z) ∂η) atTop
        (𝓝 (∫ z, u f (p * z) ∂η)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      · exact fun n => ((hv n).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      · exact integrable_const _
      · intro n
        refine ae_of_all _ fun z => ?_
        simpa [v] using (norm_integral_le_of_norm_le_const
          (μ := (F₀ (s n) (p * z) : Measure K)) (ae_of_all _ f.norm_coe_le_norm))
      · exact ae_of_all _ fun z => hLim f (p * z)
    have hd := (averagedDefect η (f ∘ ψ) (f.continuous.measurable.comp hψ)
      (fun x => f.norm_coe_le_norm (ψ x)) p).comp hs.tendsto_atTop
    have hz : (∫ z, u f (p * z) ∂η) - u f p = 0 := by
      apply tendsto_nhds_unique (hi.sub (hLim f p))
      simpa only [v, hF₀, Function.comp_def] using hd
    exact sub_eq_zero.mp hz

end OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro G L R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ μ ν hμ _ hν _
    N _ K _ _ _ _ _ _ _ _ ψ hψ hEquiv
  exact OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1.harmonicKernel ρ (QuotientGroup.mk' N) ψ hψ hEquiv
    ((Measure.haar : Measure L).prod (Measure.haar : Measure R))
    ((μ : Measure L).prod (ν : Measure R)) (hμ.prod hν)
