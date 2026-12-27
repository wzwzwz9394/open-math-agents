import OMAReductions.R_mo_424953_R1_H3_R1_H3_R1_H2_R1_H1_R1

-- Step mo-424953.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction mo-424953.R1.H3.R1.H3.R1.H2.R1.H1.R1
-- Credit: @amp2600
-- H2 := ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]     [ConnectedSpace M] [ChartedSpace (E 2) M] [IsManifold 𝓘(ℝ, E 2) ∞ M]     (f : M → E 5), ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) ∞ f →     (∀ x, Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) f x)) →     ∀ F : ∀ x : M, TangentSpace 𝓘(ℝ, E 2) x →L[ℝ] E 3,       ContMDiff 𝓘(ℝ, E 2).tangent 𝓘(ℝ, E 3) ∞         (fun p : TangentBundle 𝓘(ℝ, E 2) M => F p.1 p.2) →       (∀ x, Injective (F x)) →     ∃ v w : M → E 5, Continuous v ∧ Continuous w ∧       ∀ (x : M) (u : TangentSpace 𝓘(ℝ, E 2) x) (a b : ℝ),         mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) f x u = a • v x + b • w x →         u = 0 ∧ a = 0 ∧ b = 0

open scoped Manifold ContDiff Topology
open Function Set Metric Bundle
namespace NormalFrame
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev T {M : Type} [TopologicalSpace M] [ChartedSpace (E 2) M] (x : M) := TangentSpace 𝓘(ℝ, E 2) x
abbrev B (M : Type) [TopologicalSpace M] [ChartedSpace (E 2) M] := TangentBundle 𝓘(ℝ, E 2) M
variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (E 2) M] [IsManifold 𝓘(ℝ, E 2) ∞ M]
def Full (A : ∀ x : M, T x →L[ℝ] E 5) : Prop :=
  ∃ v w : M → E 5, Continuous v ∧ Continuous w ∧ ∀ x (u : T x) (a b : ℝ),
    A x u = a • v x + b • w x → u = 0 ∧ a = 0 ∧ b = 0
lemma avoid (g : B M → E 5)
    (hg : ContMDiff 𝓘(ℝ, E 2).tangent 𝓘(ℝ, E 5) ∞ g) :
    Dense (range g)ᶜ := by
  have : SecondCountableTopology (B M) := by
    obtain ⟨s, hs, hc⟩ := TopologicalSpace.countable_cover_nhds fun x : M => chart_source_mem_nhds (E 2) x
    let z : M → B M := fun x => ⟨x,0⟩
    have : SecondCountableTopology (ModelProd (E 2) (E 2)) :=
      inferInstanceAs (SecondCountableTopology (E 2 × E 2))
    apply ChartedSpace.secondCountable_of_countable_cover (ModelProd (E 2) (E 2)) _ (hs.image z)
    apply eq_univ_of_forall
    intro p
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.mp (show p.1 ∈ ⋃ x ∈ s, (chartAt (E 2) x).source by rw [hc]; trivial)
    exact mem_iUnion₂.mpr ⟨z x,mem_image_of_mem z hx,(TangentBundle.mem_chart_source_iff p (z x)).mpr hp⟩
  let c := fun x : B M => extChartAt 𝓘(ℝ, E 2).tangent x
  have hrad (x : B M) : ∃ r : ℝ, 0 < r ∧ ball (c x x) r ⊆ (c x).target :=
    Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds x)
  choose r hr hr' using hrad
  let U := fun x : B M => (c x).source ∩ (c x) ⁻¹' ball (c x x) (r x)
  have hu (x : B M) : U x ∈ 𝓝 x :=
    Filter.inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds _ (hr x)))
  obtain ⟨s, hs, hc⟩ := TopologicalSpace.countable_cover_nhds hu
  let Y := fun x => (g ∘ (c x).symm) '' ball (c x x) (r x)
  have hy : range g ⊆ ⋃ x ∈ s, Y x := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨x,hx⟩ := mem_iUnion.mp (show u ∈ ⋃ x ∈ s, U x by rw [hc]; trivial)
    obtain ⟨hxs,hxu⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨x,hxs,c x u,hxu.2,congrArg g ((c x).left_inv hxu.1)⟩
  apply dense_compl_of_dimH_lt_finrank
  refine lt_of_le_of_lt (b := (4 : ENNReal)) (le_trans (dimH_mono hy) ?_) ?_
  · show dimH (⋃ x ∈ s, Y x) ≤ (4 : ENNReal)
    rw [dimH_bUnion hs]
    refine iSup₂_le fun x _ => ?_
    have hchart : ContMDiffOn 𝓘(ℝ, E 2 × E 2) 𝓘(ℝ, E 2).tangent ∞ (c x).symm (c x).target :=
      contMDiffOn_extChartAt_symm x
    have hd : ContDiffOn ℝ 1 (g ∘ (c x).symm) (ball (c x x) (r x)) :=
      (((hg.comp_contMDiffOn hchart).contDiffOn.mono (hr' x))).of_le (by simp)
    refine le_trans (hd.dimH_image_le (convex_ball _ _) (Subset.refl _)) ?_
    refine le_trans (dimH_mono (subset_univ _)) ?_
    rw [Real.dimH_univ_eq_finrank]
    norm_num [E, Module.finrank_prod]
  · norm_num [E]
open Filter FiberBundle
lemma localInverse {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {X : Type} [TopologicalSpace X] {x : X} {s : Set X} (hs : s ∈ 𝓝 x)
    (A : X → P →L[ℝ] V) (h : ContinuousOn A s) (hi : Injective (A x)) :
    ∃ U ∈ 𝓝 x, U ⊆ s ∧ ∃ L : X → V →L[ℝ] P,
      ContinuousOn L U ∧ ∀ y ∈ U, LeftInverse (L y) (A y) := by
  obtain ⟨R, hR⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  let D : X → P →L[ℝ] P := fun y => R.comp (A y)
  have hd : ContinuousOn D s := continuousOn_const.clm_comp h
  have hdx : D x = 1 := ContinuousLinearMap.ext hR
  have hn : {y | IsUnit (D y)} ∈ 𝓝 x :=
    (hd.continuousAt hs).preimage_mem_nhds (Units.isOpen.mem_nhds (by
      show IsUnit (D x)
      rw [hdx]
      exact isUnit_one))
  let U := s ∩ {y | IsUnit (D y)}
  refine ⟨U, inter_mem hs hn, inter_subset_left, fun y => (Ring.inverse (D y)).comp R, ?_, ?_⟩
  · apply ContinuousOn.clm_comp _ continuousOn_const
    intro y hy
    have hi : ContinuousAt Ring.inverse (D y) := by
      obtain ⟨u, hu⟩ := (show IsUnit (D y) from hy.2)
      rw [← hu]
      exact NormedRing.inverse_continuousAt u
    exact hi.comp_continuousWithinAt ((hd y hy.1).mono inter_subset_left)
  · intro y hy u
    change (Ring.inverse (D y) * D y) u = u
    rw [Ring.inverse_mul_cancel _ hy.2]
    rfl

lemma localMap {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : ∀ x : M, T x →L[ℝ] V) (hA : Continuous (fun p : B M => A p.1 p.2))
    (e : Bundle.Trivialization (E 2) (Bundle.TotalSpace.proj (E := fun x : M => T x)))
    [e.IsLinear ℝ] :
    ContinuousOn (fun y => (A y).comp (e.symmL ℝ y)) e.baseSet := by
  apply continuousOn_clm_apply.mpr
  intro u
  have h := e.continuousOn_symm.comp
    (show ContinuousOn (fun y : M => (y,u)) e.baseSet from
      (continuous_id.prodMk continuous_const).continuousOn)
    (fun y hy => ⟨hy, trivial⟩)
  apply (hA.comp_continuousOn h).congr
  intro y hy
  simp only [ContinuousLinearMap.comp_apply, e.symmL_apply hy, Function.comp_apply]
lemma extendLinear {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : ∀ x : M, T x →L[ℝ] V) (hA : Continuous (fun p : B M => A p.1 p.2))
    (β : ∀ x : M, T x →L[ℝ] W) (hβ : Continuous (fun p : B M => β p.1 p.2))
    (v : V) (hv : ∀ x u (a : ℝ), A x u = a • v → u = 0 ∧ a = 0) :
    ∃ L : M → V →L[ℝ] W, Continuous L ∧ ∀ x, L x v = 0 ∧ ∀ u, L x (A x u) = β x u := by
  let t : M → Set (V →L[ℝ] W) := fun x => {L | L v = 0 ∧ ∀ u, L (A x u) = β x u}
  have hc : ∀ x, Convex ℝ (t x) := by
    intro x L hL R hR a b ha hb hab
    constructor
    · simp [hL.1,hR.1]
    · intro u
      simp only [add_apply, smul_apply, hL.2, hR.2, ← add_smul, hab, one_smul]
  suffices ∀ x, ∃ U ∈ 𝓝 x, ∃ g, ContinuousOn g U ∧ ∀ y ∈ U, g y ∈ t y by
    obtain ⟨g,hg⟩ := exists_continuous_forall_mem_convex_of_local hc this
    exact ⟨g,g.continuous,hg⟩
  intro x
  let e := trivializationAt (E 2) (fun y : M => T y) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  let D : M → E 2 × ℝ →L[ℝ] V := fun y =>
    ((A y).comp (e.symmL ℝ y)).coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight v)
  have hD : ContinuousOn D e.baseSet := by
    apply continuousOn_clm_apply.mpr
    intro u
    exact (continuousOn_clm_apply.mp (localMap A hA e) u.1).add continuousOn_const
  have hi : Injective (D x) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,a⟩ h
    change A x (e.symmL ℝ x u) + a • v = 0 at h
    obtain ⟨h1,h2⟩ := hv x _ (-a) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h)
    apply Prod.ext
    · simpa [e.continuousLinearMapAt_symmL hx] using congrArg (e.continuousLinearMapAt ℝ x) h1
    · exact neg_eq_zero.mp h2
  obtain ⟨U,hU,hs,R,hR,hr⟩ := localInverse (e.open_baseSet.mem_nhds hx) D hD hi
  refine ⟨U, hU, fun y => ((β y).comp (e.symmL ℝ y)).comp ((ContinuousLinearMap.fst ℝ _ _).comp (R y)),
    ((localMap β hβ e).mono hs).clm_comp (continuousOn_const.clm_comp hR), ?_⟩
  intro y hy
  constructor
  · have hh := hr y hy (0,1)
    change R y (A y (e.symmL ℝ y 0) + (1:ℝ) • v) = _ at hh
    simp only [map_zero,one_smul,zero_add] at hh
    simp [hh]
  · intro u
    have hh := hr y hy (e.continuousLinearMapAt ℝ y u,0)
    change R y (A y (e.symmL ℝ y (e.continuousLinearMapAt ℝ y u)) + (0:ℝ) • v) = _ at hh
    rw [e.symmL_continuousLinearMapAt (hs hy),zero_smul,add_zero] at hh
    change β y (e.symmL ℝ y (R y (A y u)).1) = _
    rw [hh]
    exact congrArg (β y) (e.symmL_continuousLinearMapAt (hs hy) u)
noncomputable def shift (A : ∀ x : M, T x →L[ℝ] E 5) (φ : ∀ x : M, T x →L[ℝ] ℝ) (v : E 5) :=
  fun x => A x + (φ x).smulRight v
def Good (A : ∀ x : M, T x →L[ℝ] E 5) : Prop :=
  (∀ x, Injective (A x)) ∧ ContMDiff 𝓘(ℝ, E 2).tangent 𝓘(ℝ, E 5) ∞
    (fun p : B M => A p.1 p.2)

lemma step {A : ∀ x : M, T x →L[ℝ] E 5} (hA : Good A)
    (φ : ∀ x : M, T x →L[ℝ] ℝ)
    (hφ : ContMDiff 𝓘(ℝ, E 2).tangent 𝓘(ℝ, ℝ) ∞ (fun p : B M => φ p.1 p.2))
    {v₀ : E 5} {U : Set (E 5)} (hU : U ∈ 𝓝 v₀) :
    ∃ v ∈ U, Good (shift A φ v) ∧ (Full (shift A φ v) → Full A) := by
  obtain ⟨v,hv,hvu⟩ := (avoid _ hA.2).inter_nhds_nonempty hU
  have hi (x : M) (u : T x) (a : ℝ) (h : A x u = a • v) : u = 0 ∧ a = 0 := by
    by_cases ha : a = 0
    · exact ⟨hA.1 x (by rw [h,ha,zero_smul,map_zero]),ha⟩
    exact (hv ⟨⟨x,a⁻¹ • u⟩,by simp only [map_smul,h,inv_smul_smul₀ ha]⟩).elim
  refine ⟨v,hvu,⟨?_,hA.2.add (hφ.smul contMDiff_const)⟩,?_⟩
  · intro x
    apply (injective_iff_map_eq_zero _).mpr
    intro u h
    change A x u + φ x u • v = 0 at h
    exact (hi x u (-(φ x u)) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h)).1
  obtain ⟨L,hL,h⟩ := extendLinear A hA.2.continuous φ hφ.continuous v hi
  rintro ⟨p,q,hp,hq,hfull⟩
  refine ⟨fun x => p x - L x (p x) • v,fun x => q x - L x (q x) • v,
    hp.sub ((hL.clm_apply hp).smul continuous_const),
    hq.sub ((hL.clm_apply hq).smul continuous_const),?_⟩
  intro x u a b he
  have hl := congrArg (L x) he
  simp only [(h x).2,map_add,map_smul,map_sub,(h x).1,smul_zero,sub_zero] at hl
  apply hfull x u a b
  change A x u + φ x u • v = _
  rw [he,hl]
  module
abbrev Iso := (E 3 × ℝ × ℝ) ≃L[ℝ] E 5
abbrev Params := ℝ × E 5 × E 5 × E 5
noncomputable def proj (e : Iso) := (ContinuousLinearMap.fst ℝ (E 3) (ℝ × ℝ)).comp e.symm.toContinuousLinearMap
noncomputable def col (e : Iso) (i : Fin 3) := e (EuclideanSpace.single i 1,0,0)
noncomputable def op (e : Iso) (L : E 3 →L[ℝ] E 5) (t : Params) : E 3 →L[ℝ] E 3 :=
  (proj e).comp (t.1 • L + (EuclideanSpace.proj 0).smulRight t.2.1 +
    (EuclideanSpace.proj 1).smulRight t.2.2.1 + (EuclideanSpace.proj 2).smulRight t.2.2.2)

lemma evalOp (e : Iso) (L : E 3 →L[ℝ] E 5) (d : ℝ) (a b c : E 5) (u : E 3) :
    op e L (d,a,b,c) u = proj e (d • L u + u 0 • a + u 1 • b + u 2 • c) := rfl

lemma opId (e : Iso) (L : E 3 →L[ℝ] E 5) : op e L (0,col e 0,col e 1,col e 2) = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  rw [evalOp]
  simp only [zero_smul,zero_add,map_add,map_smul]
  change _ = u
  have hc (i : Fin 3) : proj e (col e i) = EuclideanSpace.single i 1 := by
    change (e.symm (e _)).1 = _
    rw [e.symm_apply_apply]
  simp only [hc]
  ext i
  fin_cases i <;> simp

set_option maxHeartbeats 1000000 in
lemma cOp (e : Iso) (L : M → E 3 →L[ℝ] E 5) (hL : Continuous L) :
    Continuous (fun p : M × Params => op e (L p.1) p.2) := by
    apply continuous_clm_apply.mpr
    intro u
    change Continuous (fun p : M × Params => proj e (p.2.1 • L p.1 u + u 0 • p.2.2.1 +
      u 1 • p.2.2.2.1 + u 2 • p.2.2.2.2))
    have h₀ : Continuous (fun p : M × Params => L p.1 u) := (hL.comp continuous_fst).clm_apply continuous_const
    have h₁ : Continuous (fun p : M × Params => p.2.1 • L p.1 u) := continuous_snd.fst.smul h₀
    have h₂ : Continuous (fun p : M × Params => u 0 • p.2.2.1) :=
      (show Continuous (fun p : M × Params => p.2.2.1) from continuous_snd.snd.fst).const_smul (u 0)
    have h₃ : Continuous (fun p : M × Params => u 1 • p.2.2.2.1) :=
      (show Continuous (fun p : M × Params => p.2.2.2.1) from continuous_snd.snd.snd.fst).const_smul (u 1)
    have h₄ : Continuous (fun p : M × Params => u 2 • p.2.2.2.2) :=
      (show Continuous (fun p : M × Params => p.2.2.2.2) from continuous_snd.snd.snd.snd).const_smul (u 2)
    exact (proj e).continuous.comp (((h₁.add h₂).add h₃).add h₄)

lemma tube {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : X × Y → Z) (hg : Continuous g) (s : Set Z) (hs : IsOpen s)
    (t : Y) (h : ∀ x, g (x,t) ∈ s) : {y | ∀ x, g (x,y) ∈ s} ∈ 𝓝 t := by
  obtain ⟨u,v,_,hv,hu,ht,H⟩ := generalized_tube_lemma (isCompact_univ (X := X))
    (isCompact_singleton (x := t)) (hs.preimage hg) (by
      rintro ⟨x,y⟩ ⟨_,hy⟩
      change y = t at hy
      subst y
      exact h x)
  exact Filter.mem_of_superset (hv.mem_nhds (ht (mem_singleton t))) fun y hy x =>
    H (show (x,y) ∈ u ×ˢ v from ⟨hu trivial,hy⟩)

set_option maxHeartbeats 800000 in
lemma stable (e : Iso) (L : M → E 3 →L[ℝ] E 5) (hL : Continuous L) :
    ∃ d : ℝ, d ≠ 0 ∧ ∃ U ∈ 𝓝 (col e 0), ∃ V ∈ 𝓝 (col e 1), ∃ W ∈ 𝓝 (col e 2),
      ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ W, ∀ x, IsUnit (op e (L x) (d,a,b,c)) := by
  let t : Params := (0,col e 0,col e 1,col e 2)
  have hh : {y : Params | ∀ x, IsUnit (op e (L x) y)} ∈ 𝓝 t := by
    apply tube (fun p : M × Params => op e (L p.1) p.2) (cOp e L hL) _ Units.isOpen t
    intro x
    change IsUnit (op e (L x) (0,col e 0,col e 1,col e 2))
    rw [opId]
    exact isUnit_one
  unfold t at hh
  obtain ⟨D,hD,S,hS,h1⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨U,hU,R,hR,h2⟩ := mem_nhds_prod_iff.mp hS
  obtain ⟨V,hV,W,hW,h3⟩ := mem_nhds_prod_iff.mp hR
  obtain ⟨d,hd,hd'⟩ := (dense_compl_singleton (0:ℝ)).inter_nhds_nonempty hD
  exact ⟨d,hd,U,hU,V,hV,W,hW,fun a ha b hb c hc x =>
    h1 (show (d,a,b,c) ∈ D ×ˢ S from ⟨hd',h2 ⟨ha,h3 ⟨hb,hc⟩⟩⟩) x⟩
set_option maxHeartbeats 1000000 in
lemma frame (A : ∀ x : M, T x →L[ℝ] E 5) (hA : Good A)
    (F : ∀ x : M, T x →L[ℝ] E 3)
    (hF : ContMDiff 𝓘(ℝ, E 2).tangent 𝓘(ℝ, E 3) ∞ (fun p : B M => F p.1 p.2))
    (hi : ∀ x, Injective (F x)) : Full A := by
  let G := fun x => (F x).prod (0 : T x →L[ℝ] ℝ)
  have hg : Continuous (fun p : B M => G p.1 p.2) := hF.continuous.prodMk continuous_const
  have hj (x : M) (u : T x) (a : ℝ) (h : G x u = a • ((0,1) : E 3 × ℝ)) :
      u = 0 ∧ a = 0 := by
    change (F x u,(0 : ℝ)) = (a • (0 : E 3),a • (1 : ℝ)) at h
    simp only [smul_zero,smul_eq_mul,mul_one,Prod.mk.injEq] at h
    exact ⟨hi x (h.1.trans (map_zero _).symm),h.2.symm⟩
  obtain ⟨K,hK,hk⟩ := extendLinear G hg A hA.2.continuous (0,1) hj
  let L := fun x => (K x).comp (ContinuousLinearMap.inl ℝ (E 3) ℝ)
  have hl (x : M) (u : T x) : L x (F x u) = A x u := (hk x).2 u
  let e : Iso := ContinuousLinearEquiv.ofFinrankEq (by norm_num [E,Module.finrank_prod])
  obtain ⟨d,hd,U,hU,V,hV,W,hW,hs⟩ := stable e L (hK.clm_comp continuous_const)
  let D := fun x => d • A x
  have hD : Good D := by
    have hd' : ContMDiff 𝓘(ℝ, E 2).tangent 𝓘(ℝ, ℝ) ∞ (fun _ : B M => d) := contMDiff_const
    refine ⟨?_,hd'.smul hA.2⟩
    intro x u v huv
    exact hA.1 x (smul_right_injective _ hd huv)
  let φ := fun (i : Fin 3) x => (EuclideanSpace.proj i).comp (F x)
  have hφ (i : Fin 3) : ContMDiff 𝓘(ℝ, E 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun p : B M => φ i p.1 p.2) := (EuclideanSpace.proj i).contMDiff.comp hF
  obtain ⟨a,ha,h1,r1⟩ := step hD _ (hφ 0) hU
  obtain ⟨b,hb,h2,r2⟩ := step h1 _ (hφ 1) hV
  obtain ⟨c,hc,_,r3⟩ := step h2 _ (hφ 2) hW
  suffices Full D by
    obtain ⟨p,q,hp,hq,h⟩ := this
    refine ⟨p,q,hp,hq,?_⟩
    intro x u s t hu
    obtain ⟨hu',hs',ht'⟩ := h x u (d*s) (d*t) (by
      change d • A x u = _
      rw [hu,smul_add,mul_smul,mul_smul])
    exact ⟨hu',(mul_eq_zero.mp hs').resolve_left hd,(mul_eq_zero.mp ht').resolve_left hd⟩
  apply r1
  apply r2
  apply r3
  refine ⟨fun _ => e (0,1,0),fun _ => e (0,0,1),continuous_const,continuous_const,?_⟩
  intro x u s t hu
  let O := op e (L x) (d,a,b,c)
  have hz : O (F x u) = 0 := by
    unfold O
    rw [evalOp,hl]
    change d • A x u + (F x u) 0 • a + (F x u) 1 • b + (F x u) 2 • c = _ at hu
    rw [hu,map_add,map_smul,map_smul]
    change s • (e.symm (e _)).1 + t • (e.symm (e _)).1 = _
    simp
  have hzero : F x u = 0 := by
    have hh : Ring.inverse O * O = 1 := Ring.inverse_mul_cancel _ (hs a ha b hb c hc x)
    have hh' : Ring.inverse O (O (F x u)) = F x u := congrArg (fun Q : E 3 →L[ℝ] E 3 => Q (F x u)) hh
    rw [hz,map_zero] at hh'
    exact hh'.symm
  have hu' := hi x (hzero.trans (map_zero _).symm)
  subst u
  rw [map_zero] at hu
  have hh := congrArg e.symm hu
  simp at hh
  exact ⟨rfl,congrArg (fun z => z.2.1) hh.symm,congrArg (fun z => z.2.2) hh.symm⟩

end NormalFrame

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro M _ _ _ _ _ _ _ f hf hi F hF hj
  apply NormalFrame.frame _ ⟨hi,?_⟩ F hF hj
  exact (contMDiff_snd_tangentBundle_modelSpace (NormalFrame.E 5) 𝓘(ℝ, NormalFrame.E 5)).comp
    (hf.contMDiff_tangentMap (m := ∞) (by simp))

