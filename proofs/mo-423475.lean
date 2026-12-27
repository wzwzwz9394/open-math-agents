import OMAStatements.S_mo_423475

open scoped Manifold ContDiff
open Set Function Filter Topology

namespace OMA.P423475

abbrev EE (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev VV (n : ℕ) := EE n →L[ℝ] EE 2

theorem smooth_comp_symm {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EE n) M] [IsManifold (𝓡 n) ∞ M]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : M → X}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, X) ∞ g) (c : M) :
    ContDiffOn ℝ ∞ (g ∘ (extChartAt (𝓡 n) c).symm) (extChartAt (𝓡 n) c).target := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)

theorem finrank_V (n : ℕ) : Module.finrank ℝ (VV n) = n * 2 := by
  rw [← (LinearMap.toContinuousLinearMap).finrank_eq, Module.finrank_linearMap]
  simp

theorem interior_image_empty {n : ℕ} (hn : 1 ≤ n) {S U : Set (EE n)} (hU : IsOpen U)
    (hSU : S ⊆ U) {R : EE n → VV n} (hR : ContDiffOn ℝ 1 R U) : interior (R '' S) = ∅ := by
  have hd : dimH (R '' S) < Module.finrank ℝ (VV n) := by
    calc dimH (R '' S) ≤ dimH S := by
          apply dimH_image_le_of_locally_lipschitzOn
          intro x hx
          obtain ⟨C, t, ht, hL⟩ :=
            ((hR x (hSU hx)).contDiffAt (hU.mem_nhds (hSU hx))).exists_lipschitzOnWith
          exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
      _ ≤ dimH (univ : Set (EE n)) := dimH_mono (subset_univ _)
      _ = n := by rw [Real.dimH_univ_eq_finrank]; simp
      _ < _ := by rw [finrank_V]; exact_mod_cast (by omega : n < n * 2)
  exact interior_eq_empty_iff_dense_compl.2 (dense_compl_of_dimH_lt_finrank hd)

theorem ev_pull {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EE n) M] {c x : M} (hx : x ∈ (extChartAt (𝓡 n) c).source)
    {p : M → Prop} (h : ∀ᶠ z in 𝓝 x, p z) :
    ∀ᶠ y in 𝓝 (extChartAt (𝓡 n) c x), p ((extChartAt (𝓡 n) c).symm y) := by
  have hc : ContinuousAt (extChartAt (𝓡 n) c).symm (extChartAt (𝓡 n) c x) :=
    continuousAt_extChartAt_symm'' ((extChartAt (𝓡 n) c).map_source hx)
  have : (extChartAt (𝓡 n) c).symm (extChartAt (𝓡 n) c x) = x :=
    (extChartAt (𝓡 n) c).left_inv hx
  rw [← this] at h
  exact Filter.Tendsto.eventually hc h

section
variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EE n) M] [IsManifold (𝓡 n) ∞ M]
  {ι : Type} (fs : SmoothBumpCovering ι (𝓡 n) M)

noncomputable def hh (j : ι) (x : M) : EE n := fs j x • extChartAt (𝓡 n) (fs.c j) x

noncomputable def FF (t : ι → VV n) (x : M) : EE 2 := ∑ᶠ j, (t j : EE n →L[ℝ] EE 2) (hh (n := n) fs j x)

def KK (i : ι) : Set M := {x | fs i x = 1}

noncomputable def HH (i j : ι) (y : EE n) : EE n →L[ℝ] EE n :=
  fderiv ℝ (hh fs j ∘ (extChartAt (𝓡 n) (fs.c i)).symm) y

theorem hh_smooth (j : ι) : ContMDiff (𝓡 n) 𝓘(ℝ, EE n) ∞ (hh fs j) :=
  (fs j).contMDiff_smul contMDiffOn_extChartAt

theorem support_hh (j : ι) : support (hh fs j) ⊆ support (fs j) :=
  Function.support_smul_subset_left (fun x => (fs j) x) (fun x => extChartAt (𝓡 n) (fs.c j) x)

theorem hh_locFin : LocallyFinite fun j => support (hh fs j) :=
  fs.locallyFinite.subset (fun j => support_hh fs j)

theorem FF_smooth (t : ι → VV n) : ContMDiff (𝓡 n) (𝓡 2) ∞ (FF fs t) := by
  apply contMDiff_finsum (fun j => (t j).contMDiff.comp (hh_smooth fs j))
  exact (hh_locFin fs).subset fun j => support_comp_subset (map_zero (t j)) _

theorem KK_compact (i : ι) : IsCompact (KK fs i) := by
  refine (fs i).hasCompactSupport.of_isClosed_subset
    (isClosed_eq (fs i).continuous continuous_const) ?_
  intro x hx
  apply subset_closure
  simp only [KK, mem_setOf_eq] at hx
  simp [hx]

theorem KK_source (i : ι) : KK fs i ⊆ (extChartAt (𝓡 n) (fs.c i)).source := by
  intro x hx
  rw [extChartAt_source]
  apply (fs i).support_subset_source
  simp only [KK, mem_setOf_eq] at hx
  simp [hx]

noncomputable def TT (i : ι) : Finset ι :=
  ((fs.locallyFinite.closure).finite_nonempty_inter_compact (KK_compact fs i)).toFinset

theorem HH_zero {i j : ι} {x : M} (hx : x ∈ (extChartAt (𝓡 n) (fs.c i)).source)
    (h : ∀ᶠ z in 𝓝 x, hh fs j z = 0) : HH fs i j (extChartAt (𝓡 n) (fs.c i) x) = 0 := by
  have h2 := ev_pull hx h
  have : (hh fs j ∘ (extChartAt (𝓡 n) (fs.c i)).symm) =ᶠ[𝓝 (extChartAt (𝓡 n) (fs.c i) x)]
      fun _ => 0 := h2
  rw [HH, this.fderiv_eq]
  simp

theorem HH_self {i : ι} {x : M} (hx : x ∈ KK fs i) :
    HH fs i i (extChartAt (𝓡 n) (fs.c i) x) = ContinuousLinearMap.id ℝ (EE n) := by
  set e := extChartAt (𝓡 n) (fs.c i) with he
  have hxs : x ∈ e.source := KK_source fs i hx
  have hy : e x ∈ e.target := e.map_source hxs
  set φ : EE n → ℝ := fun z => fs i (e.symm z) with hφ
  have heq : (hh fs i ∘ e.symm) =ᶠ[𝓝 (e x)] fun z => φ z • z := by
    filter_upwards [(isOpen_extChartAt_target (fs.c i)).mem_nhds hy] with z hz
    simp only [comp_apply, hh, φ]
    rw [← he, e.right_inv hz]
  have hφd : DifferentiableAt ℝ φ (e x) :=
    ((smooth_comp_symm (fs i).contMDiff (fs.c i)).contDiffAt
      ((isOpen_extChartAt_target (fs.c i)).mem_nhds hy)).differentiableAt (by simp)
  have hφ1 : φ (e x) = 1 := by
    simp only [φ]
    rw [e.left_inv hxs]
    exact hx
  have hmax : IsLocalMax φ (e x) := by
    refine Filter.Eventually.of_forall fun z => ?_
    rw [hφ1]
    exact (fs i).le_one
  have hd : HasFDerivAt (fun z => φ z • z) _ (e x) :=
    hφd.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (e x))
  rw [HH, ← he, heq.fderiv_eq, hd.fderiv, hmax.fderiv_eq_zero, hφ1]
  ext v
  simp

theorem deriv_formula (t : ι → VV n) {i : ι} {x : M}
    (hx : x ∈ (extChartAt (𝓡 n) (fs.c i)).source) (T : Finset ι)
    (hT : ∀ j, j ∉ T → ∀ᶠ z in 𝓝 x, hh fs j z = 0) :
    fderiv ℝ (FF fs t ∘ (extChartAt (𝓡 n) (fs.c i)).symm) (extChartAt (𝓡 n) (fs.c i) x) =
      ∑ j ∈ T, (t j).comp (HH fs i j (extChartAt (𝓡 n) (fs.c i) x)) := by
  classical
  have hy : extChartAt (𝓡 n) (fs.c i) x ∈ (extChartAt (𝓡 n) (fs.c i)).target :=
    (extChartAt (𝓡 n) (fs.c i)).map_source hx
  obtain ⟨I, hI⟩ := (hh_locFin fs).exists_finset_support x
  have hev : ∀ᶠ z in 𝓝 x, ∀ j ∈ I \ T, hh fs j z = 0 := by
    rw [Filter.eventually_all_finset]
    intro j hj
    exact hT j (Finset.mem_sdiff.1 hj).2
  have hloc : ∀ᶠ z in 𝓝 x, FF fs t z = ∑ j ∈ T, t j (hh fs j z) := by
    filter_upwards [hI, hev] with z hz1 hz2
    rw [FF]
    apply finsum_eq_sum_of_support_subset
    intro j hj
    have hj' : hh fs j z ≠ 0 := by
      intro h0; apply hj; simp [h0]
    have hjI : j ∈ I := hz1 hj'
    by_contra hjT
    exact hj' (hz2 j (Finset.mem_sdiff.2 ⟨hjI, hjT⟩))
  have hloc2 : (FF fs t ∘ (extChartAt (𝓡 n) (fs.c i)).symm) =ᶠ[𝓝 (extChartAt (𝓡 n) (fs.c i) x)]
      fun y => ∑ j ∈ T, t j (hh fs j ((extChartAt (𝓡 n) (fs.c i)).symm y)) :=
    ev_pull hx hloc
  have hD : HasFDerivAt (fun y => ∑ j ∈ T, t j (hh fs j ((extChartAt (𝓡 n) (fs.c i)).symm y)))
      (∑ j ∈ T, (t j).comp (HH fs i j (extChartAt (𝓡 n) (fs.c i) x)))
      (extChartAt (𝓡 n) (fs.c i) x) := by
    apply HasFDerivAt.fun_sum
    intro j _
    have hdj : DifferentiableAt ℝ (hh fs j ∘ (extChartAt (𝓡 n) (fs.c i)).symm)
        (extChartAt (𝓡 n) (fs.c i) x) :=
      ((smooth_comp_symm (hh_smooth fs j) (fs.c i)).contDiffAt
        ((isOpen_extChartAt_target (fs.c i)).mem_nhds hy)).differentiableAt (by simp)
    exact (t j).hasFDerivAt.comp _ hdj.hasFDerivAt
  rw [hloc2.fderiv_eq, hD.fderiv]

theorem mem_TT {i j : ι} : j ∈ TT fs i ↔ (tsupport (fs j) ∩ KK fs i).Nonempty := by
  rw [TT, Set.Finite.mem_toFinset]
  rfl

theorem deriv_KK (t : ι → VV n) {i : ι} {x : M} (hx : x ∈ KK fs i) :
    fderiv ℝ (FF fs t ∘ (extChartAt (𝓡 n) (fs.c i)).symm) (extChartAt (𝓡 n) (fs.c i) x) =
      ∑ j ∈ TT fs i, (t j).comp (HH fs i j (extChartAt (𝓡 n) (fs.c i) x)) := by
  apply deriv_formula fs t (KK_source fs i hx)
  intro j hj
  have hxj : x ∉ tsupport (fs j) := fun h => hj ((mem_TT fs).2 ⟨x, h, hx⟩)
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxj] with z hz
  have hz' : fs j z = 0 := hz
  simp only [hh, hz', zero_smul]

def BB (i : ι) : Set (ι → VV n) :=
  {t | ∃ x ∈ KK fs i, ∑ j ∈ TT fs i, (t j).comp (HH fs i j (extChartAt (𝓡 n) (fs.c i) x)) = 0}

theorem HH_cont (i j : ι) : ContDiffOn ℝ 1 (HH fs i j) (extChartAt (𝓡 n) (fs.c i)).target :=
  (smooth_comp_symm (hh_smooth fs j) (fs.c i)).fderiv_of_isOpen
    (isOpen_extChartAt_target _) (by norm_cast)

theorem BB_closed (i : ι) : IsClosed (BB fs i) := by
  have : CompactSpace (KK fs i) := isCompact_iff_compactSpace.1 (KK_compact fs i)
  let Φ : (ι → VV n) × KK fs i → VV n := fun p =>
    ∑ j ∈ TT fs i, (p.1 j).comp (HH fs i j (extChartAt (𝓡 n) (fs.c i) p.2))
  have he : Continuous fun p : (ι → VV n) × KK fs i => extChartAt (𝓡 n) (fs.c i) p.2 :=
    (continuousOn_extChartAt (fs.c i)).comp_continuous
      (continuous_subtype_val.comp continuous_snd) (fun p => KK_source fs i p.2.2)
  have hΦ : Continuous Φ := by
    apply continuous_finset_sum
    intro j _
    apply Continuous.clm_comp ((continuous_apply j).comp continuous_fst)
    exact ((HH_cont fs i j).continuousOn).comp_continuous he
      (fun p => (extChartAt (𝓡 n) (fs.c i)).map_source (KK_source fs i p.2.2))
  have hB : BB fs i = Prod.fst '' (Φ ⁻¹' {0}) := by
    ext t
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨(t, ⟨x, hx⟩), h, rfl⟩
    · rintro ⟨⟨t', x, hx⟩, h, rfl⟩
      exact ⟨x, hx, h⟩
  rw [hB]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_singleton.preimage hΦ)

theorem BB_interior (hn : 1 ≤ n) (i : ι) : interior (BB fs i) = ∅ := by
  classical
  refine eq_empty_iff_forall_notMem.2 fun t ht => ?_
  let R : EE n → VV n := fun y => -∑ j ∈ (TT fs i).erase i, (t j).comp (HH fs i j y)
  have hR : ContDiffOn ℝ 1 R (extChartAt (𝓡 n) (fs.c i)).target := by
    apply ContDiffOn.neg
    apply ContDiffOn.sum
    intro j _
    exact contDiffOn_const.clm_comp (HH_cont fs i j)
  have hint := interior_image_empty hn (isOpen_extChartAt_target (fs.c i))
    (S := extChartAt (𝓡 n) (fs.c i) '' KK fs i)
    (by rintro _ ⟨x, hx, rfl⟩; exact (extChartAt (𝓡 n) (fs.c i)).map_source (KK_source fs i hx))
    hR
  let U : Set (VV n) := (fun s => update t i s) ⁻¹' interior (BB fs i)
  have hc : Continuous fun s : VV n => update t i s := continuous_const.update i continuous_id
  have hUo : IsOpen U := isOpen_interior.preimage hc
  have hU : t i ∈ U := by simp [U, ht]
  have hsub : U ⊆ R '' (extChartAt (𝓡 n) (fs.c i) '' KK fs i) := by
    intro s hs
    obtain ⟨x, hx, h⟩ := interior_subset hs
    simp only at h
    have hx1 : fs i x = 1 := hx
    have hiT : i ∈ TT fs i := (mem_TT fs).2 ⟨x, subset_closure (by simp [hx1]), hx⟩
    rw [← Finset.add_sum_erase _ _ hiT] at h
    have h2 : ∑ j ∈ (TT fs i).erase i,
          (update t i s j).comp (HH fs i j (extChartAt (𝓡 n) (fs.c i) x)) =
        ∑ j ∈ (TT fs i).erase i, (t j).comp (HH fs i j (extChartAt (𝓡 n) (fs.c i) x)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [h2, update_self, HH_self fs hx, ContinuousLinearMap.comp_id] at h
    exact ⟨_, ⟨x, hx, rfl⟩, neg_eq_of_add_eq_zero_left h⟩
  have := interior_maximal hsub hUo
  rw [hint] at this
  exact this hU

end

theorem solution_aux (n : ℕ) (hn : 1 ≤ n) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EE n) M] [IsManifold (𝓡 n) ∞ M] :
    ∃ f : M → EE 2, ContMDiff (𝓡 n) (𝓡 2) ∞ f ∧ ∀ x : M, mfderiv (𝓡 n) (𝓡 2) f x ≠ 0 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EE n) M
  obtain ⟨ι, fs, -⟩ := SmoothBumpCovering.exists_isSubordinate (I := 𝓡 n) (M := M) (s := univ)
    isClosed_univ (U := fun _ => univ) (fun _ _ => univ_mem)
  have : Countable ι := Set.countable_univ_iff.1
    (fs.locallyFinite.countable_univ fun j => ⟨_, (fs j).c_mem_support⟩)
  have hd : Dense (⋂ i, (BB fs i)ᶜ) := dense_iInter_of_isOpen
    (fun i => (BB_closed fs i).isOpen_compl)
    (fun i => interior_eq_empty_iff_dense_compl.1 (BB_interior fs hn i))
  obtain ⟨t, ht⟩ := hd.nonempty
  refine ⟨FF fs t, FF_smooth fs t, fun x h0 => ?_⟩
  obtain ⟨i, hi⟩ := fs.eventuallyEq_one' x (mem_univ x)
  have hx : x ∈ KK fs i := by
    show fs i x = 1
    simpa using hi.eq_of_nhds
  apply (mem_iInter.1 ht i)
  refine ⟨x, hx, ?_⟩
  rw [← deriv_KK fs t hx]
  have hxs := KK_source fs i hx
  have hy : extChartAt (𝓡 n) (fs.c i) x ∈ (extChartAt (𝓡 n) (fs.c i)).target :=
    (extChartAt (𝓡 n) (fs.c i)).map_source hxs
  have hsymm : MDifferentiableAt (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) (fs.c i)).symm
      (extChartAt (𝓡 n) (fs.c i) x) := by
    have := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 n) hy
    simpa [mdifferentiableWithinAt_univ] using this
  have hF : MDifferentiableAt (𝓡 n) (𝓡 2) (FF fs t) x :=
    (FF_smooth fs t).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv, mfderiv_comp_of_eq hF hsymm ((extChartAt (𝓡 n) (fs.c i)).left_inv hxs),
    (extChartAt (𝓡 n) (fs.c i)).left_inv hxs, h0]
  exact ContinuousLinearMap.zero_comp _

end OMA.P423475

theorem OMA.solution : type_of% @OMA.S_mo_423475.main := by
  intro n hn M _ _ _ _ _
  exact OMA.P423475.solution_aux n hn M
