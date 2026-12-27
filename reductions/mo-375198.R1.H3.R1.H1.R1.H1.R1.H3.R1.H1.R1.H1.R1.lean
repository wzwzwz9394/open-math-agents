import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

open Manifold Set Metric MeasureTheory Topology Filter
open scoped Manifold ContDiff Topology

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 700000 in
theorem euclideanLevelChart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2) {V : Set E} (hV : IsOpen V) {g : E → ℝ}
    (hg : ContDiffOn ℝ ∞ g V) {x : E} (hx : x ∈ V) (hreg : fderiv ℝ g x ≠ 0) :
    ∃ P : OpenPartialHomeomorph E (ℝ × ℝ), x ∈ P.source ∧ P.source ⊆ V ∧
      ContDiffOn ℝ ∞ P P.source ∧ ContDiffOn ℝ ∞ P.symm P.target ∧
      ∀ y ∈ P.source, (P y).1 = g y := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let G := fderiv ℝ g x
  have hG : G.toLinearMap ≠ 0 := by
    intro h
    exact hreg (ContinuousLinearMap.ext fun y => LinearMap.congr_fun h y)
  have hga := (hg x hx).contDiffAt (hV.mem_nhds hx)
  have hgs := hga.hasStrictFDerivAt' (hga.differentiableAt (by simp)).hasFDerivAt (by simp)
  have hK : Module.finrank ℝ G.ker + 1 = 2 :=
    (Module.Dual.finrank_ker_add_one_of_ne_zero hG).trans hE
  let e : G.ker ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_self]
    omega)
  let π := hgs.implicitFunctionDataOfComplemented g G
    (Module.Dual.range_eq_top_of_ne_zero hG) G.ker_closedComplemented_of_finiteDimensional_range
  let P := π.toOpenPartialHomeomorph
  have hxP : x ∈ P.source := π.pt_mem_toOpenPartialHomeomorph_source
  have hP : ContDiffOn ℝ ∞ π.prodFun V := by
    apply hg.prodMk
    exact ((ContinuousLinearMap.contDiff _).comp (contDiff_id.sub contDiff_const)).contDiffOn
  let I : Set (E →L[ℝ] ℝ × G.ker) :=
    range ((↑) : (E ≃L[ℝ] ℝ × G.ker) → E →L[ℝ] ℝ × G.ker)
  let W := V ∩ (fderiv ℝ π.prodFun) ⁻¹' I
  have hI : IsOpen I := ContinuousLinearEquiv.isOpen
  have hW : IsOpen W :=
    (hP.fderiv_of_isOpen hV (m := 0) (by simp)).continuousOn.isOpen_inter_preimage hV hI
  have hWx : x ∈ W := ⟨hx, _, π.hasStrictFDerivAt.hasFDerivAt.fderiv.symm⟩
  let Q := P.restrOpen W hW
  have hqs : Q.source = P.source ∩ W := rfl
  have hqv : Q.source ⊆ V := fun _ hy => hy.2.1
  have hq : ContDiffOn ℝ ∞ Q Q.source := hP.mono hqv
  have hqi : ContDiffOn ℝ ∞ Q.symm Q.target := by
    intro z hz
    have hsrc := Q.map_target hz
    obtain ⟨J, hJ⟩ := hsrc.2.2
    have hpz : ContDiffAt ℝ ∞ Q (Q.symm z) :=
      (hP _ (hqv hsrc)).contDiffAt (hV.mem_nhds (hqv hsrc))
    have hd : HasFDerivAt Q (J : E →L[ℝ] ℝ × G.ker) (Q.symm z) := by
      rw [hJ]
      exact (hpz.differentiableAt (by simp)).hasFDerivAt
    exact (Q.contDiffAt_symm hz hd hpz).contDiffWithinAt
  let realCoords := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e
  let T := realCoords.toHomeomorph.toOpenPartialHomeomorph
  let R := Q.trans T
  have hr : R.source = Q.source := by
    simp [R, T]
  have hR : ContDiffOn ℝ ∞ R R.source :=
    realCoords.contDiff.contDiffOn.comp (hq.mono fun _ hy => hy.1) (fun _ hy => hy.2)
  have hRi : ContDiffOn ℝ ∞ R.symm R.target :=
    hqi.comp (realCoords.symm.contDiff.contDiffOn.mono fun _ hy => hy.1) (fun _ hy => hy.2)
  refine ⟨R, hr.symm ▸ (show x ∈ Q.source from ⟨hxP, hWx⟩), hr.symm ▸ hqv, hR, hRi, ?_⟩
  intro y _
  rfl

theorem manifoldLevelChart
    {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold (𝓡 2) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) {x : M}
    (hx : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ P : OpenPartialHomeomorph M (ℝ × ℝ), x ∈ P.source ∧
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ P P.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ P.symm P.target ∧
      ∀ y ∈ P.source, (P y).1 = f y := by
  let c := chartAt Plane x
  let g := f ∘ c.symm
  have hxc : x ∈ c.source := mem_chart_source _ _
  have hcz : c x ∈ c.target := c.map_source hxc
  have hci : ContMDiffOn (𝓡 2) (𝓡 2) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hc : ContMDiffOn (𝓡 2) (𝓡 2) ∞ c c.source := contMDiffOn_chart
  have hg : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ g c.target := hf.comp_contMDiffOn hci
  have hd : fderiv ℝ g (c x) ≠ 0 := by
    intro h
    have h' : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g (c x) = 0 := by
      rwa [mfderiv_eq_fderiv]
    have hEq : g ∘ c =ᶠ[𝓝 x] f := by
      filter_upwards [c.open_source.mem_nhds hxc] with y hy
      exact congrArg f (c.left_inv hy)
    apply hx
    rw [← hEq.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)),
      mfderiv_comp (I' := 𝓡 2) x
        (((hg _ hcz).contMDiffAt (c.open_target.mem_nhds hcz)).mdifferentiableAt (by simp))
        (((hc _ hxc).contMDiffAt (c.open_source.mem_nhds hxc)).mdifferentiableAt (by simp)),
      h', ContinuousLinearMap.zero_comp]
    rfl
  obtain ⟨q, hq, hqs, hqf, hqi, hcoord⟩ :=
    euclideanLevelChart finrank_euclideanSpace_fin c.open_target hg.contDiffOn hcz hd
  let P := c.trans q
  refine ⟨P, ⟨hxc, hq⟩, ?_, ?_, ?_⟩
  · exact hqf.contMDiffOn.comp (hc.mono fun _ hy => hy.1) (fun _ hy => hy.2)
  · exact hci.comp (hqi.contMDiffOn.mono fun _ hy => hy.1) (fun _ hy => hy.2)
  · intro y hy
    change (q (c y)).1 = f y
    exact (hcoord (c y) (show c y ∈ q.source from hy.2)).trans
      (congrArg f (c.left_inv (show y ∈ c.source from hy.1)))

private theorem levelTopoChart {M : Type} [TopologicalSpace M] {f : M → ℝ} {a : ℝ}
    (P : OpenPartialHomeomorph M (ℝ × ℝ)) (hcoord : ∀ y ∈ P.source, (P y).1 = f y)
    (x : {y | f y = a}) (hx : (x : M) ∈ P.source) :
    ∃ E : OpenPartialHomeomorph {y | f y = a} ℝ, x ∈ E.source := by
  classical
  let A := {y | f y = a}
  let u (y : A) := (P y).2
  let l (t : ℝ) := (a, t)
  let S : Set A := Subtype.val ⁻¹' P.source
  let T : Set ℝ := l ⁻¹' P.target
  have hl : Continuous l := continuous_const.prodMk continuous_id
  have hT : IsOpen T := P.open_target.preimage hl
  have hS : IsOpen S := P.open_source.preimage continuous_subtype_val
  have hlevel {t : ℝ} (ht : t ∈ T) : f (P.symm (l t)) = a := by
    rw [← hcoord _ (P.map_target ht), P.right_inv ht]
  let v (t : ℝ) : A := if ht : t ∈ T then ⟨P.symm (l t), hlevel ht⟩ else x
  have hv {t : ℝ} (ht : t ∈ T) : (v t : M) = P.symm (l t) := by simp [v, ht]
  have hu {y : A} (hy : y ∈ S) : l (u y) = P y := by
    apply Prod.ext
    · exact (y.property.symm.trans (hcoord y hy).symm)
    · rfl
  have hmaps {y : A} (hy : y ∈ S) : u y ∈ T := by
    change l (u y) ∈ P.target
    rw [hu hy]
    exact P.map_source hy
  let E : OpenPartialHomeomorph A ℝ :=
    { toPartialEquiv :=
        { toFun := u
          invFun := v
          source := S
          target := T
          map_source' := fun _ hy => hmaps hy
          map_target' := fun t ht => by
            change (v t : M) ∈ P.source
            rw [hv ht]
            exact P.map_target ht
          left_inv' := fun y hy => by
            apply Subtype.ext
            rw [hv (hmaps hy), hu hy, P.left_inv hy]
          right_inv' := fun t ht => by
            change (P (v t : M)).2 = t
            rw [hv ht, P.right_inv ht] }
      open_source := hS
      open_target := hT
      continuousOn_toFun :=
        continuous_snd.comp_continuousOn
          (P.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hy => hy))
      continuousOn_invFun := by
        apply IsInducing.subtypeVal.continuousOn_iff.mpr
        apply (P.continuousOn_symm.comp hl.continuousOn (fun _ ht => ht)).congr
        exact fun t ht => hv ht }
  exact ⟨E, hx⟩

private theorem finite_level_components {M : Type} [TopologicalSpace M] {f : M → ℝ} {a : ℝ}
    (hK : IsCompact {y | f y = a})
    (hchart : ∀ x, f x = a →
      ∃ P : OpenPartialHomeomorph M (ℝ × ℝ), x ∈ P.source ∧
        ∀ y ∈ P.source, (P y).1 = f y) :
    Finite (ConnectedComponents {y | f y = a}) := by
  let A := {y | f y = a}
  have hN (x : A) : ∃ P : OpenPartialHomeomorph A ℝ, x ∈ P.source := by
    obtain ⟨P, hx, he⟩ := hchart x x.property
    exact levelTopoChart P he x hx
  choose E hE using hN
  let : ChartedSpace ℝ A :=
    { atlas := range E
      chartAt := E
      mem_chart_source := hE
      chart_mem_atlas := fun x => mem_range_self x }
  let : LocallyConnectedSpace A := ChartedSpace.locallyConnectedSpace ℝ A
  let : CompactSpace A := isCompact_iff_compactSpace.mp hK
  infer_instance


private def SmoothCutoff : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [ChartedSpace Plane M] [IsManifold (𝓡 2) ∞ M] (C V : Set M),
    IsClosed C → IsOpen V → C ⊆ V →
    ∃ f : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧
      Function.support f = V ∧ ∀ x ∈ C, f x = 1

private theorem cutoff : SmoothCutoff := by
  intro M _ _ _ _ _ C V hC hV hCV
  obtain ⟨f, hf, _, hs, hone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (𝓡 2) (n := (⊤ : ℕ∞)) hV hC hCV
  exact ⟨f, hf, hs, fun x hx => (hone x).mp hx⟩

private theorem exists_regular_value {M : Type} [TopologicalSpace M]
    [SecondCountableTopology M] [ChartedSpace Plane M] [IsManifold (𝓡 2) ∞ M]
    (h1 : ∀ (V : Set Plane) (f : Plane → ℝ), IsOpen V → ContDiffOn ℝ ∞ f V →
      volume (f '' {x ∈ V | fderiv ℝ f x = 0}) = 0) {f : M → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∀ x, f x = a → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x ≠ 0 := by
  let c (p : M) := chartAt Plane p
  let g (p : M) := f ∘ (c p).symm
  let bad (p : M) := g p '' {z ∈ (c p).target | fderiv ℝ (g p) z = 0}
  obtain ⟨P, hP, hcover⟩ := isLindelof_univ.elim_countable_subcover
    (fun p : M => (c p).source) (fun p => (c p).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source Plane x⟩)
  have smoothInv (p : M) : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (c p).symm (c p).target :=
    contMDiffOn_chart_symm
  have hbad (p : M) : volume (bad p) = 0 :=
    h1 (c p).target (g p) (c p).open_target (hf.comp_contMDiffOn (smoothInv p)).contDiffOn
  have hzero : volume (⋃ p ∈ P, bad p) = 0 :=
    (measure_biUnion_null_iff hP).mpr (fun p _ => hbad p)
  have hnonempty : (Ioo (0 : ℝ) 1 \ ⋃ p ∈ P, bad p).Nonempty := by
    by_contra! h
    have hm := measure_mono (μ := volume) (sdiff_eq_empty.mp h)
    rw [hzero, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at hm
    exact one_ne_zero (le_antisymm hm bot_le)
  obtain ⟨a, ha, ha'⟩ := hnonempty
  refine ⟨a, ha, fun x hx hzero => ha' ?_⟩
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
  let z := c p x
  have hz : z ∈ (c p).target := (c p).map_source hxp
  have hinv : (c p).symm z = x := (c p).left_inv hxp
  have hdz : fderiv ℝ (g p) z = 0 := by
    have hleft := hf.contMDiffAt (x := (c p).symm z)
    have hright := (smoothInv p z hz).contMDiffAt ((c p).open_target.mem_nhds hz)
    rw [← mfderiv_eq_fderiv]
    change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (g p) z = 0
    have hDzero : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f ((c p).symm z) = 0 :=
      hinv.symm ▸ hzero
    rw [mfderiv_comp (I' := 𝓡 2) z (hleft.mdifferentiableAt (by simp))
      (hright.mdifferentiableAt (by simp)), hDzero, ContinuousLinearMap.zero_comp]
  exact mem_iUnion₂.mpr ⟨p, hp, z, ⟨hz, hdz⟩, by simpa [g, hinv] using hx⟩

private theorem extendTarget {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    (e : OpenPartialHomeomorph M Plane) (ht : e.target = ball 0 1)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target) :
    ∃ E : OpenPartialHomeomorph M Plane, E.source = e.source ∧ E.target = univ ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ E E.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ E.symm E.target := by
  let b := OpenPartialHomeomorph.univBall (0 : Plane) 1
  have bs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have bt : b.target = ball 0 1 := OpenPartialHomeomorph.univBall_target _ zero_lt_one
  let E := e.trans b.symm
  have hEs : E.source = e.source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, bt, ← ht]
    exact inter_eq_left.mpr e.mapsTo
  have hEt : E.target = univ := by
    rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.symm_symm, bs, univ_inter, ht, ← bt]
    exact eq_univ_of_forall (fun x => b.map_source (bs ▸ mem_univ x))
  have hb : ContMDiffOn (𝓡 2) (𝓡 2) ∞ b b.source :=
    (OpenPartialHomeomorph.contDiff_univBall (c := (0 : Plane)) (r := 1)).contMDiff.contMDiffOn
  have hbi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ b.symm b.target := by
    rw [bt]
    exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn
  exact ⟨E, hEs, hEt,
    hbi.comp (he.mono fun _ hx => hx.1) (fun _ hx => hx.2),
    hi.comp (hb.mono fun _ hx => hx.1) (fun _ hx => hx.2)⟩

private theorem component_superlevel {M : Type} [TopologicalSpace M]
    {f : M → ℝ} (hf : Continuous f) {a : ℝ} {p : M} (hp : a < f p) :
    connectedComponentIn {x | f x = a}ᶜ p ⊆ {x | a < f x} := by
  let B := connectedComponentIn {x | f x = a}ᶜ p
  have hB : IsPreconnected B := isPreconnected_connectedComponentIn
  have hpB : p ∈ B := mem_connectedComponentIn hp.ne'
  intro y hy
  change a < f y
  by_contra! h
  have hI := (hB.image f hf.continuousOn).Icc_subset
    (mem_image_of_mem f hy) (mem_image_of_mem f hpB)
  obtain ⟨z, hz, hfz⟩ := hI (show a ∈ Icc (f y) (f p) from ⟨h, hp.le⟩)
  exact (connectedComponentIn_subset _ _ hz) hfz

/-- The planar form of Sard's theorem for real-valued smooth functions. -/
def H1 : Prop :=
  ∀ (V : Set Plane) (f : Plane → ℝ), IsOpen V → ContDiffOn ℝ ∞ f V →
    volume (f '' {x ∈ V | fderiv ℝ f x = 0}) = 0

/-- Each connected component of a compact regular level is a smooth circle. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace Plane M] [IsManifold (𝓡 2) ∞ M]
    (f : M → ℝ) (a : ℝ), ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
    IsCompact {x | f x = a} →
    (∀ x, f x = a →
      ∃ P : OpenPartialHomeomorph M (ℝ × ℝ), x ∈ P.source ∧
        ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ P P.source ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ P.symm P.target ∧
        ∀ y ∈ P.source, (P y).1 = f y) →
    ∀ c : ConnectedComponents {x | f x = a},
      ∃ γ : Circle → M, IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ ∧
        range γ = Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})

/-- A relatively compact complementary component of disjoint Jordan curves
lies inside the bounded region of one of the curves. -/
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] (_ : M ≃ₜ Plane)
    (n : ℕ) (γ : Fin n → Circle → M) (p : M),
    (∀ i, IsEmbedding (γ i)) →
    (∀ i j, i ≠ j → Disjoint (range (γ i)) (range (γ j))) →
    p ∉ ⋃ i, range (γ i) →
    IsCompact (closure (connectedComponentIn (⋃ i, range (γ i))ᶜ p)) →
    ∃ (U : Set M) (i : Fin n), IsOpen U ∧ IsConnected U ∧
      IsCompact (closure U) ∧ connectedComponentIn (⋃ i, range (γ i))ᶜ p ⊆ U ∧
      range (γ i) = frontier U

/-- The interior of a relatively compact Jordan domain with smooth boundary
in a smooth topological plane admits a smooth chart onto the unit disk. -/
def H4 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace Plane M] [IsManifold (𝓡 2) ∞ M]
    (_ : M ≃ₜ Plane) (U : Set M) (γ : Circle → M),
    IsOpen U → IsConnected U → IsCompact (closure U) →
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ → range γ = frontier U →
    ∃ e : OpenPartialHomeomorph M Plane, e.source = U ∧ e.target = ball 0 1 ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 M _ _ _ _ F K hK
  let : SecondCountableTopology M := F.secondCountableTopology
  let : LocallyCompactSpace M := F.isOpenEmbedding.locallyCompactSpace
  obtain ⟨r, hr, hsub⟩ :=
    (hK.image F.continuous).isBounded.subset_ball_lt (0 : ℝ) (0 : Plane)
  let C := F.symm '' closedBall 0 r
  let V := F ⁻¹' ball 0 (r + 1)
  let L := F.symm '' closedBall 0 (r + 1)
  have hC : IsCompact C := (isCompact_closedBall _ _).image F.symm.continuous
  have hL : IsCompact L := (isCompact_closedBall _ _).image F.symm.continuous
  have hCV : C ⊆ V := by
    dsimp only [C]
    rw [F.image_symm]
    exact preimage_mono (closedBall_subset_ball (lt_add_one r))
  have hVL : V ⊆ L := by
    dsimp only [L]
    rw [F.image_symm]
    exact preimage_mono ball_subset_closedBall
  have hKC : K ⊆ C := by
    dsimp only [C]
    rw [F.image_symm]
    exact fun x hx => ball_subset_closedBall (hsub ⟨x, hx, rfl⟩)
  have hconn : IsConnected C :=
    IsConnected.image
      ⟨⟨0, mem_closedBall_self hr.le⟩, (convex_closedBall (0 : Plane) r).isPreconnected⟩
      F.symm F.symm.continuous.continuousOn
  obtain ⟨f, hf, hsupport, hconst⟩ :=
    cutoff M C V hC.isClosed (F.continuous.isOpen_preimage _ isOpen_ball) hCV
  obtain ⟨a, ha, hregular⟩ := exists_regular_value h1 hf
  have hlevelV : {x | f x = a} ⊆ V := by
    intro x hx
    rw [← hsupport]
    exact (show f x = a from hx).trans_ne ha.1.ne'
  have hlevelK : IsCompact {x | f x = a} :=
    hL.of_isClosed_subset (isClosed_eq hf.continuous continuous_const) (hlevelV.trans hVL)
  let A := {x | f x = a}
  have hchart (x : M) (hx : f x = a) := manifoldLevelChart hf (hregular x hx)
  let : Finite (ConnectedComponents A) := finite_level_components hlevelK fun x hx => by
    obtain ⟨P, hP, _, _, hPc⟩ := hchart x hx
    exact ⟨P, hP, hPc⟩
  let n := Nat.card (ConnectedComponents A)
  let idx : Fin n ≃ ConnectedComponents A := (Finite.equivFin _).symm
  have hcircles (i : Fin n) := h2 M f a hf hlevelK hchart (idx i)
  choose γ hγ hγrange using hcircles
  have hdisj (i j : Fin n) (hij : i ≠ j) : Disjoint (range (γ i)) (range (γ j)) := by
    rw [hγrange, hγrange]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have he : v = u := Subtype.ext hvu
    have hi : ConnectedComponents.mk u = idx i := hu
    have hj : ConnectedComponents.mk v = idx j := hv
    exact hij (idx.injective (hi.symm.trans (he ▸ hj)))
  have hlevel : (⋃ i, range (γ i)) = A := by
    ext y
    simp only [mem_iUnion, hγrange]
    constructor
    · rintro ⟨i, z, hz, rfl⟩
      exact z.property
    · intro hy
      let z : A := ⟨y, hy⟩
      exact ⟨idx.symm (ConnectedComponents.mk z), z, by
        change ConnectedComponents.mk z = idx (idx.symm (ConnectedComponents.mk z))
        simp, rfl⟩
  obtain ⟨p, hp⟩ := hconn.nonempty
  have hCA : C ⊆ {x | a < f x} := by
    intro x hx
    change a < f x
    rw [hconst x hx]
    exact ha.2
  have hpa : a < f p := hCA hp
  let B := connectedComponentIn (⋃ i, range (γ i))ᶜ p
  have hp' : p ∉ ⋃ i, range (γ i) := by
    rw [hlevel]
    exact hpa.ne'
  have hBV : B ⊆ V := by
    dsimp only [B]
    rw [hlevel]
    intro x hx
    rw [← hsupport]
    exact (ha.1.trans (component_superlevel hf.continuous hpa hx)).ne'
  have hBK : IsCompact (closure B) :=
    hL.of_isClosed_subset isClosed_closure (closure_minimal (hBV.trans hVL) hL.isClosed)
  have hCB : C ⊆ B :=
    hconn.isPreconnected.subset_connectedComponentIn hp (fun x hx => by
      rw [hlevel]
      exact (hCA hx).ne')
  obtain ⟨U, i, ho, hc, hk, hu, hfr⟩ :=
    h3 M F n γ p (fun i => (hγ i).isEmbedding) hdisj hp' hBK
  obtain ⟨e, hes, het, he, hi⟩ := h4 M F U (γ i) ho hc hk (hγ i) hfr
  obtain ⟨E, hs, ht, hE, hEi⟩ := extendTarget e het he hi
  exact ⟨E, (hs.trans hes).symm ▸ hKC.trans (hCB.trans hu), ht, hE, hEi⟩

end

end OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
