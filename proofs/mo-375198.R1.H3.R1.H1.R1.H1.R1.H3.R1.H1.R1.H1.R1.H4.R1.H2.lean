import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2


open Manifold Set Metric TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace BoundaryAtlas
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Half := EuclideanHalfSpace 2

private def halfZero : Half := ⟨0, by simp⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]

structure AmbientChart (D : Set M) where
  map : OpenPartialHomeomorph M Plane
  smooth : ContMDiffOn (𝓡 2) (𝓡 2) ∞ map map.source
  smooth_symm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ map.symm map.target
  side : ∀ x ∈ map.source, x ∈ D ↔ 0 ≤ map x 0

variable {D : Set M} [Nonempty D]

open scoped Classical in
def AmbientChart.restrict (c : AmbientChart D) : OpenPartialHomeomorph D Half where
  toFun x := if h : 0 ≤ c.map x 0 then ⟨c.map x, h⟩ else halfZero
  invFun y := if h : c.map.symm y.val ∈ D then ⟨c.map.symm y.val, h⟩ else Classical.choice inferInstance
  source := Subtype.val ⁻¹' c.map.source
  target := Subtype.val ⁻¹' c.map.target
  map_source' x hx := by
    dsimp only [mem_preimage] at hx ⊢
    rw [dif_pos ((c.side x hx).mp x.property)]
    exact c.map.map_source hx
  map_target' y hy := by
    change y.val ∈ c.map.target at hy
    have hm := c.map.map_target hy
    have hp : 0 ≤ c.map (c.map.symm y.val) 0 := by rw [c.map.right_inv hy]; exact y.property
    change (if h : c.map.symm y.val ∈ D then (⟨c.map.symm y.val, h⟩ : D)
      else Classical.choice inferInstance).val ∈ c.map.source
    rw [dif_pos ((c.side _ hm).mpr hp)]
    exact hm
  left_inv' x hx := by
    change x.val ∈ c.map.source at hx
    have hp : 0 ≤ c.map x 0 := (c.side x hx).mp x.property
    simp only [dif_pos hp]
    have hmem : c.map.symm (c.map x) ∈ D := by rw [c.map.left_inv hx]; exact x.property
    simpa only [dif_pos hmem] using (Subtype.ext (c.map.left_inv hx) :
      (⟨c.map.symm (c.map x), hmem⟩ : D) = x)
  right_inv' y hy := by
    change y.val ∈ c.map.target at hy
    have hm := c.map.map_target hy
    have hp : 0 ≤ c.map (c.map.symm y.val) 0 := by rw [c.map.right_inv hy]; exact y.property
    have hmem := (c.side _ hm).mpr hp
    simp only [dif_pos hmem, dif_pos hp]
    exact Subtype.ext (c.map.right_inv hy)
  open_source := c.map.open_source.preimage continuous_subtype_val
  open_target := c.map.open_target.preimage continuous_subtype_val
  continuousOn_toFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    refine (c.map.continuousOn.comp continuous_subtype_val.continuousOn
      (mapsTo_preimage (Subtype.val : D → M) c.map.source)).congr ?_
    intro x hx
    change (if h : 0 ≤ c.map x 0 then (⟨c.map x, h⟩ : Half) else halfZero).val = c.map x
    rw [dif_pos ((c.side x hx).mp x.property)]
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    refine (c.map.continuousOn_symm.comp continuous_subtype_val.continuousOn
      (mapsTo_preimage (Subtype.val : Half → Plane) c.map.target)).congr ?_
    intro y hy
    have hy' : y.val ∈ c.map.target := hy
    have hm := c.map.map_target hy'
    have hp : 0 ≤ c.map (c.map.symm y.val) 0 := by rw [c.map.right_inv hy']; exact y.property
    change (if h : c.map.symm y.val ∈ D then (⟨c.map.symm y.val, h⟩ : D)
      else Classical.choice inferInstance).val = c.map.symm y.val
    rw [dif_pos ((c.side _ hm).mpr hp)]

@[simp] theorem AmbientChart.restrict_source (c : AmbientChart D) :
    c.restrict.source = Subtype.val ⁻¹' c.map.source := rfl

@[simp] theorem AmbientChart.restrict_target (c : AmbientChart D) :
    c.restrict.target = Subtype.val ⁻¹' c.map.target := rfl

theorem AmbientChart.restrict_apply (c : AmbientChart D) {x : D} (hx : x ∈ c.restrict.source) :
    (c.restrict x).val = c.map x := by
  change x.val ∈ c.map.source at hx
  change (if h : 0 ≤ c.map x 0 then (⟨c.map x, h⟩ : Half) else halfZero).val = c.map x
  rw [dif_pos ((c.side x hx).mp x.property)]

theorem AmbientChart.restrict_symm_apply (c : AmbientChart D) {y : Half}
    (hy : y ∈ c.restrict.target) : (c.restrict.symm y : M) = c.map.symm y.val := by
  have hy' : y.val ∈ c.map.target := hy
  apply c.map.injOn (c.restrict.map_target hy) (c.map.map_target hy')
  rw [c.map.right_inv hy', ← c.restrict_apply (c.restrict.map_target hy), c.restrict.right_inv hy]


private theorem transition (c d : AmbientChart D) :
    ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ (c.restrict.symm.trans d.restrict) ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' (c.restrict.symm.trans d.restrict).source ∩ range (𝓡∂ 2)) := by
  let t := c.restrict.symm.trans d.restrict
  let W := (𝓡∂ 2).symm ⁻¹' t.source ∩ range (𝓡∂ 2)
  have hdata (z : Plane) (hz : z ∈ W) :
      (𝓡∂ 2).symm z ∈ c.restrict.target ∧
      c.restrict.symm ((𝓡∂ 2).symm z) ∈ d.restrict.source ∧
      ((𝓡∂ 2).symm z).val = z := by
    obtain ⟨h₁, h₂⟩ := hz
    change (𝓡∂ 2).symm z ∈ t.source at h₁
    rw [OpenPartialHomeomorph.trans_source] at h₁
    exact ⟨h₁.1, h₁.2, (𝓡∂ 2).right_inv h₂⟩
  have hc : MapsTo id W c.map.target := by
    intro z hz
    obtain ⟨h₁, _, h₃⟩ := hdata z hz
    change ((𝓡∂ 2).symm z).val ∈ c.map.target at h₁
    exact h₃ ▸ h₁
  have hd : MapsTo c.map.symm W d.map.source := by
    intro z hz
    obtain ⟨h₁, h₂, h₃⟩ := hdata z hz
    change (c.restrict.symm ((𝓡∂ 2).symm z) : M) ∈ d.map.source at h₂
    rwa [c.restrict_symm_apply h₁, h₃] at h₂
  refine (d.smooth.comp (c.smooth_symm.mono hc) hd).contDiffOn.congr ?_
  intro z hz
  obtain ⟨h₁, h₂, h₃⟩ := hdata z hz
  change (d.restrict (c.restrict.symm ((𝓡∂ 2).symm z))).val = d.map (c.map.symm z)
  rw [d.restrict_apply h₂, c.restrict_symm_apply h₁, h₃]

def atlasOf (A : D → AmbientChart D) (hA : ∀ x : D, x.val ∈ (A x).map.source) :
    ChartedSpace Half D where
  atlas := range (fun x => (A x).restrict)
  chartAt x := (A x).restrict
  mem_chart_source := hA
  chart_mem_atlas x := mem_range_self x

theorem manifoldOf (A : D → AmbientChart D) (hA : ∀ x : D, x.val ∈ (A x).map.source) :
    letI := atlasOf A hA
    IsManifold (𝓡∂ 2) ∞ D := by
  letI := atlasOf A hA
  refine { compatible := ?_ }
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  refine ⟨?_, ?_⟩
  · exact transition (A x) (A y)
  · change (contDiffPregroupoid ∞ (𝓡∂ 2)).property
      ((A x).restrict.symm.trans (A y).restrict).symm
      ((A x).restrict.symm.trans (A y).restrict).symm.source
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
    exact transition (A y) (A x)

variable [IsManifold (𝓡 2) ∞ M]

theorem smoothOut (A : D → AmbientChart D) (hA : ∀ x : D, x.val ∈ (A x).map.source) :
    letI := atlasOf A hA
    ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (Subtype.val : D → M) := by
  letI := atlasOf A hA
  letI := manifoldOf A hA
  intro x
  let a := A x
  have hx : x ∈ a.restrict.source := hA x
  have ha : a.restrict ∈ maximalAtlas (𝓡∂ 2) ∞ D := chart_mem_maximalAtlas x
  have hb := a.map.mem_maximalAtlas_of_contMDiffOn a.smooth a.smooth_symm
  have hs : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ (Subtype.val : D → M) a.restrict.source := by
    apply (contMDiffOn_iff_of_mem_maximalAtlas' ha hb Subset.rfl (fun _ hx' => hx')).mpr
    refine contDiffOn_id.congr ?_
    rintro _ ⟨y, hy, rfl⟩
    unfold Function.comp
    rw [(a.restrict.extend (𝓡∂ 2)).left_inv (by simpa using hy)]
    change a.map y = (a.restrict y).val
    exact (a.restrict_apply hy).symm
  exact (hs x hx).contMDiffAt (a.restrict.open_source.mem_nhds hx)

theorem smoothIn (A : D → AmbientChart D) (hA : ∀ x : D, x.val ∈ (A x).map.source)
    (U : Opens M) (hU : (U : Set M) ⊆ D) :
    letI := atlasOf A hA
    ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (fun x : U => (⟨x.val, hU x.property⟩ : D)) := by
  letI := atlasOf A hA
  letI := manifoldOf A hA
  intro x
  let a := A (Set.inclusion hU x)
  let c := a.map.subtypeRestr (show Nonempty U from ⟨x⟩)
  have hx : x ∈ c.source := by simpa [c] using hA (Set.inclusion hU x)
  have ha : a.restrict ∈ maximalAtlas (𝓡∂ 2) ∞ D :=
    chart_mem_maximalAtlas (Set.inclusion hU x)
  have hb : c ∈ maximalAtlas (𝓡 2) ∞ U := by
    apply c.mem_maximalAtlas_of_contMDiffOn
    · apply a.smooth.comp contMDiff_subtype_val.contMDiffOn
      simpa [c]
    · intro y hy
      apply (ContMDiffWithinAt.subtypeVal_comp_iff U _ _ _).mp
      have hs : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (Subtype.val ∘ c.symm) c.target :=
        (a.smooth_symm.mono (a.map.subtypeRestr_target_subset ⟨x⟩)).congr
          (fun z hz => a.map.subtypeRestr_symm_apply ⟨x⟩ hz)
      exact hs y hy
  have hs : ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ (fun x : U => (⟨x.val, hU x.property⟩ : D)) c.source := by
    apply (contMDiffOn_iff_of_mem_maximalAtlas' hb ha Subset.rfl ?_).mpr
    · refine contDiffOn_id.congr ?_
      rintro _ ⟨y, hy, rfl⟩
      unfold Function.comp
      rw [(c.extend (𝓡 2)).left_inv (by simpa using hy)]
      have hy' : (y : M) ∈ a.map.source := by simpa [c] using hy
      change (a.restrict (Set.inclusion hU y)).val = a.map y
      exact a.restrict_apply hy'
    · intro y hy
      change y.val ∈ a.map.source
      simpa [c] using hy
  exact (hs x hx).contMDiffAt (c.open_source.mem_nhds hx)

end
end BoundaryAtlas

open Manifold Set Metric TopologicalSpace Topology
open scoped ContDiff Manifold Topology

namespace JordanFlatten
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Line := EuclideanSpace ℝ (Fin 1)

theorem chart {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Plane M] [IsManifold (𝓡 2) ∞ M]
    {γ : Circle → M} (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ) (x : Circle) :
    ∃ e : OpenPartialHomeomorph M Plane, ∃ r : ℝ, 0 < r ∧ γ x ∈ e.source ∧
      e.target = ball (e (γ x)) r ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      ∀ y ∈ e.source, y ∈ range γ ↔ e y 0 = 0 := by
  let h := hγ.isImmersion.isImmersionAt x
  let a := h.domChart
  let b := h.codChart
  let E := h.equiv
  letI : FiniteDimensional ℝ (Line × h.complement) :=
    FiniteDimensional.of_injective E.toLinearEquiv.toLinearMap E.injective
  letI : FiniteDimensional ℝ h.complement :=
    FiniteDimensional.of_injective (LinearMap.inr ℝ Line _) (fun _ _ he => congrArg Prod.snd he)
  have hd := E.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hd
  let L₁ : Line ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, Module.finrank_self])
  let L₂ : h.complement ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_self]; omega)
  let C : Plane ≃L[ℝ] Plane :=
    E.symm.trans <| (L₁.prodCongr L₂).trans <|
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans <|
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans <|
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  have hC (w : Plane) : (C w) 0 = L₂ (E.symm w).2 := rfl
  let c := b.trans C.toHomeomorph.toOpenPartialHomeomorph
  have hcs : c.source = b.source := by simp [c]
  have hcapply (y : M) : c y = C (b y) := rfl
  have hcX : γ x ∈ c.source := hcs ▸ h.mem_codChart_source
  have haX : x ∈ a.source := h.mem_domChart_source
  have hrow (z : Circle) (hz : z ∈ a.source) : b (γ z) = E (a z, 0) := by
    have hw := h.writtenInCharts ((a.extend (𝓡 1)).map_source (by simpa only [OpenPartialHomeomorph.extend_source] using hz))
    change b (γ (a.symm (a z))) = E (a z, 0) at hw
    rwa [a.left_inv hz] at hw
  have hcsmooth : ContMDiffOn (𝓡 2) (𝓡 2) ∞ c c.source := by
    rw [hcs]
    exact C.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)
  have hcis : ContMDiffOn (𝓡 2) (𝓡 2) ∞ c.symm c.target := by
    apply (contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
      C.symm.contDiff.contMDiff.contMDiffOn
    intro y hy
    change y ∈ (b.trans C.toHomeomorph.toOpenPartialHomeomorph).target at hy
    rw [OpenPartialHomeomorph.trans_target] at hy
    exact hy.2
  let P : Plane → Line := fun z => (E.symm (C.symm z)).1
  have hP : Continuous P := continuous_fst.comp (E.symm.continuous.comp C.symm.continuous)
  let K := γ '' a.sourceᶜ
  have hK : IsClosed K := (a.open_source.isClosed_compl.isCompact.image hγ.isEmbedding.continuous).isClosed
  let W := c.target ∩ P ⁻¹' a.target ∩ (c.symm ⁻¹' K)ᶜ
  have hWopen : IsOpen W := by
    change IsOpen ((c.target ∩ P ⁻¹' a.target) ∩ (c.symm ⁻¹' K)ᶜ)
    rw [inter_right_comm, ← preimage_compl]
    exact (c.isOpen_inter_preimage_symm hK.isOpen_compl).inter (a.open_target.preimage hP)
  have hWX : c (γ x) ∈ W := by
    refine ⟨⟨c.map_source hcX, ?_⟩, ?_⟩
    · change P (c (γ x)) ∈ a.target
      simpa [P, hcapply, hrow _ haX] using a.map_source haX
    · change c.symm (c (γ x)) ∉ K
      rw [c.left_inv hcX]
      rintro ⟨z, hz, hzx⟩
      exact hz (hγ.isEmbedding.injective hzx ▸ haX)
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp hWopen _ hWX
  let B := ball (c (γ x)) r
  have hBt : B ⊆ c.target := fun _ hy => (hB hy).1.1
  let V := c.source ∩ c ⁻¹' B
  let e := c.restrOpen V (c.isOpen_inter_preimage isOpen_ball)
  have heS : e.source = V := by
    rw [OpenPartialHomeomorph.restrOpen_source, inter_eq_right.mpr inter_subset_left]
  have heT : e.target = B := by
    rw [← e.image_source_eq_target, heS]
    change c '' V = B
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2
    · intro hy
      exact ⟨c.symm y, ⟨c.map_target (hBt hy), by change c (c.symm y) ∈ B; rwa [c.right_inv (hBt hy)]⟩,
        c.right_inv (hBt hy)⟩
  have heX : γ x ∈ e.source := heS.symm ▸ ⟨hcX, mem_ball_self hr⟩
  refine ⟨e, r, hr, heX, heT, ?_, ?_, ?_⟩
  · exact hcsmooth.mono (heS.symm ▸ inter_subset_left)
  · exact hcis.mono (heT.symm ▸ hBt)
  · intro y hy
    have hyV : y ∈ V := heS ▸ hy
    have hyW : c y ∈ W := hB hyV.2
    have hPK : P (c y) ∈ a.target := hyW.1.2
    have hynK : y ∉ K := fun hyK => hyW.2 (by simpa only [mem_preimage, c.left_inv hyV.1] using hyK)
    change y ∈ range γ ↔ c y 0 = 0
    constructor
    · rintro ⟨z, rfl⟩
      have hz : z ∈ a.source := by
        by_contra hn
        exact hynK ⟨z, hn, rfl⟩
      rw [hcapply, hC, hrow _ hz, E.symm_apply_apply]
      exact L₂.map_zero
    · intro hy0
      have hz0 : (E.symm (b y)).2 = 0 := by
        apply L₂.injective
        rw [← hC, ← hcapply, hy0, L₂.map_zero]
      have hPval : P (c y) = (E.symm (b y)).1 := by simp [P, hcapply]
      let z := a.symm (P (c y))
      have hz : z ∈ a.source := a.map_target hPK
      have hbz : γ z ∈ b.source := h.source_subset_preimage_source hz
      refine ⟨z, b.injOn hbz (hcs ▸ hyV.1) ?_⟩
      rw [hrow _ hz, show a z = P (c y) from a.right_inv hPK, hPval, ← hz0]
      exact E.apply_symm_apply (b y)

end
end JordanFlatten

open Manifold Set Metric TopologicalSpace Topology
open scoped ContDiff Manifold Topology

namespace JordanSide
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem locate {M : Type} [TopologicalSpace M] {U : Set M} (ho : IsOpen U)
    (e : OpenPartialHomeomorph M Plane) (p : M) (hp : p ∈ e.source)
    (hc : p ∈ closure U) (hx : p ∈ closure (closure U)ᶜ)
    (r : ℝ) (ht : e.target = ball (e p) r)
    (hf : ∀ y ∈ e.source, y ∈ frontier U ↔ e y 0 = 0) :
    (∀ y ∈ e.source, y ∈ closure U ↔ 0 ≤ e y 0) ∨
    (∀ y ∈ e.source, y ∈ closure U ↔ e y 0 ≤ 0) := by
  let P := e.symm '' (e.target ∩ {z : Plane | 0 < z 0})
  let N := e.symm '' (e.target ∩ {z : Plane | z 0 < 0})
  let v : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  have hP : IsPreconnected P := by
    apply IsPreconnected.image _ e.symm (e.continuousOn_symm.mono inter_subset_left)
    rw [ht]
    exact ((convex_ball _ _).inter (convex_halfSpace_gt v.toLinearMap.isLinear 0)).isPreconnected
  have hN : IsPreconnected N := by
    apply IsPreconnected.image _ e.symm (e.continuousOn_symm.mono inter_subset_left)
    rw [ht]
    exact ((convex_ball _ _).inter (convex_halfSpace_lt v.toLinearMap.isLinear 0)).isPreconnected
  have hpMem {y : M} (hy : y ∈ e.source) (h : 0 < e y 0) : y ∈ P :=
    ⟨e y, ⟨e.map_source hy, h⟩, e.left_inv hy⟩
  have hnMem {y : M} (hy : y ∈ e.source) (h : e y 0 < 0) : y ∈ N :=
    ⟨e y, ⟨e.map_source hy, h⟩, e.left_inv hy⟩
  have hsP : P ⊆ U ∪ (closure U)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases h : e.symm z ∈ U
    · exact Or.inl h
    · right
      intro h'
      have hfr : e.symm z ∈ frontier U := by rw [ho.frontier_eq]; exact ⟨h', h⟩
      exact hz.2.ne' (by simpa only [e.right_inv hz.1] using (hf _ (e.map_target hz.1)).mp hfr)
  have hsN : N ⊆ U ∪ (closure U)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases h : e.symm z ∈ U
    · exact Or.inl h
    · right
      intro h'
      have hfr : e.symm z ∈ frontier U := by rw [ho.frontier_eq]; exact ⟨h', h⟩
      exact hz.2.ne (by simpa only [e.right_inv hz.1] using (hf _ (e.map_target hz.1)).mp hfr)
  obtain ⟨y, hy, hyU⟩ := mem_closure_iff_nhds.mp hc _ (e.open_source.mem_nhds hp)
  obtain ⟨z, hz, hzU⟩ := mem_closure_iff_nhds.mp hx _ (e.open_source.mem_nhds hp)
  have hy0 : e y 0 ≠ 0 := by
    intro h
    have h' := (hf y hy).mpr h
    rw [ho.frontier_eq] at h'
    exact h'.2 hyU
  have hz0 : e z 0 ≠ 0 := fun h => hzU (frontier_subset_closure ((hf z hz).mpr h))
  have hdis : Disjoint U (closure U)ᶜ := disjoint_compl_right.mono_left subset_closure
  have hOutsideOpen : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
  have hhyp {w : M} (hw : w ∈ e.source) (hw0 : e w 0 = 0) : w ∈ closure U :=
    frontier_subset_closure ((hf w hw).mpr hw0)
  rcases hy0.lt_or_gt with hyN | hyP
  · have hNU := hN.subset_left_of_subset_union ho hOutsideOpen hdis hsN ⟨y, hnMem hy hyN, hyU⟩
    have hzP : 0 < e z 0 := hz0.lt_or_gt.resolve_left (fun h => hzU (subset_closure (hNU (hnMem hz h))))
    have hPC := hP.subset_right_of_subset_union ho hOutsideOpen hdis hsP ⟨z, hpMem hz hzP, hzU⟩
    right
    intro w hw
    constructor
    · intro h
      exact le_of_not_gt (fun h' => hPC (hpMem hw h') h)
    · intro h
      exact h.lt_or_eq.elim (fun h' => subset_closure (hNU (hnMem hw h'))) (hhyp hw)
  · have hPU := hP.subset_left_of_subset_union ho hOutsideOpen hdis hsP ⟨y, hpMem hy hyP, hyU⟩
    have hzN : e z 0 < 0 := hz0.lt_or_gt.resolve_right (fun h => hzU (subset_closure (hPU (hpMem hz h))))
    have hNC := hN.subset_right_of_subset_union ho hOutsideOpen hdis hsN ⟨z, hnMem hz hzN, hzU⟩
    left
    intro w hw
    constructor
    · intro h
      exact le_of_not_gt (fun h' => hNC (hnMem hw h') h)
    · intro h
      exact h.lt_or_eq.elim (fun h' => subset_closure (hPU (hpMem hw h'))) (fun h' => hhyp hw h'.symm)

end
end JordanSide

open Manifold Set Metric TopologicalSpace Topology
open scoped ContDiff Manifold Topology

namespace JordanAssembly
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [IsManifold (𝓡 2) ∞ M]

private theorem postSmooth (e : OpenPartialHomeomorph M Plane) (d : Plane ≃ₜ Plane)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (hd : ContMDiff (𝓡 2) (𝓡 2) ∞ d) (hdi : ContMDiff (𝓡 2) (𝓡 2) ∞ d.symm) :
    let a := e.trans d.toOpenPartialHomeomorph
    a.source = e.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ a a.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ a.symm a.target := by
  dsimp only
  have hs : (e.trans d.toOpenPartialHomeomorph).source = e.source := by
    simp [OpenPartialHomeomorph.trans_source]
  refine ⟨hs, ?_, ?_⟩
  · rw [hs]
    exact hd.comp_contMDiffOn he
  · apply hei.comp hdi.contMDiffOn
    intro y hy
    rw [OpenPartialHomeomorph.trans_target] at hy
    exact hy.2

private theorem interiorChart (U : Opens M) {x : M} (hx : x ∈ U) :
    ∃ a : BoundaryAtlas.AmbientChart (closure (U : Set M)), x ∈ a.map.source := by
  let e := chartAt Plane x
  let k : Plane := EuclideanSpace.single 0 1 - e x
  let d := Homeomorph.addRight k
  let e' := e.trans d.toOpenPartialHomeomorph
  have hd : ContMDiff (𝓡 2) (𝓡 2) ∞ d :=
    (contDiff_id.add contDiff_const).contMDiff
  have hdi : ContMDiff (𝓡 2) (𝓡 2) ∞ d.symm :=
    (contDiff_id.sub contDiff_const).contMDiff
  obtain ⟨hs, he, hei⟩ := postSmooth e d contMDiffOn_chart contMDiffOn_chart_symm hd hdi
  have hxS : x ∈ e'.source := hs ▸ mem_chart_source Plane x
  have h0 : e' x 0 = 1 := by
    change (e x + (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - e x)).ofLp 0 = 1
    rw [add_comm (e x), sub_add_cancel]
    simp
  let P := {v : Plane | 0 < v 0}
  let S := e'.source ∩ e' ⁻¹' P ∩ (U : Set M)
  have hS : IsOpen S := (e'.isOpen_inter_preimage
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))).inter U.isOpen
  let a := e'.restrOpen S hS
  have ha : a.source = S := by
    rw [OpenPartialHomeomorph.restrOpen_source, inter_eq_right.mpr]
    exact fun _ h => h.1.1
  have htarget : a.target ⊆ e'.target := by
    intro y hy
    rw [← a.image_source_eq_target] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact e'.map_source ((show z ∈ S from ha ▸ hz).1.1)
  refine ⟨⟨a, he.mono ?_, hei.mono htarget, ?_⟩, ?_⟩
  · exact fun _ hz => (show _ ∈ S from ha ▸ hz).1.1
  · intro z hz
    have hzS : z ∈ S := ha ▸ hz
    exact ⟨fun _ => hzS.1.2.le, fun _ => subset_closure hzS.2⟩
  · rw [ha]
    exact ⟨⟨hxS, show 0 < e' x 0 by rw [h0]; exact zero_lt_one⟩, hx⟩

private theorem frontierChart (U : Opens M) (γ : Circle → M)
    (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ)
    (hf : range γ = frontier (U : Set M))
    (hExt : frontier (U : Set M) ⊆ closure ((closure (U : Set M))ᶜ))
    (x : M) (hx : x ∈ frontier (U : Set M)) :
    ∃ a : BoundaryAtlas.AmbientChart (closure (U : Set M)), x ∈ a.map.source := by
  rw [← hf] at hx
  obtain ⟨z, rfl⟩ := hx
  have hx : γ z ∈ frontier (U : Set M) := hf ▸ mem_range_self z
  obtain ⟨e, r, _, hp, ht, he, hei, hr⟩ := JordanFlatten.chart hγ z
  have hfront (y : M) (hy : y ∈ e.source) : y ∈ frontier (U : Set M) ↔ e y 0 = 0 := by
    rw [← hf]
    exact hr y hy
  rcases JordanSide.locate U.isOpen e (γ z) hp (frontier_subset_closure hx) (hExt hx) r ht hfront
    with hpos | hneg
  · exact ⟨⟨e, he, hei, hpos⟩, hp⟩
  · let d : Plane ≃ₜ Plane := Homeomorph.neg Plane
    have hd : ContMDiff (𝓡 2) (𝓡 2) ∞ d := contDiff_id.neg.contMDiff
    obtain ⟨hs, ha, hai⟩ := postSmooth e d he hei hd hd
    refine ⟨⟨e.trans d.toOpenPartialHomeomorph, ha, hai, ?_⟩, hs ▸ hp⟩
    intro y hy
    change y ∈ closure (U : Set M) ↔ 0 ≤ -(e y 0)
    rw [neg_nonneg]
    exact hneg y (hs ▸ hy)

theorem smoothClosure (U : Opens M) (γ : Circle → M)
    (hU : IsConnected (U : Set M))
    (hExt : frontier (U : Set M) ⊆ closure ((closure (U : Set M))ᶜ))
    (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ) (hf : range γ = frontier (U : Set M)) :
    ∃ C : ChartedSpace (EuclideanHalfSpace 2) (closure (U : Set M)),
      letI := C
      IsManifold (𝓡∂ 2) ∞ (closure (U : Set M)) ∧
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (Subtype.val : closure (U : Set M) → M) ∧
      ContMDiff (𝓡 2) (𝓡∂ 2) ∞
        (fun x : U => (⟨x.val, subset_closure x.property⟩ : closure (U : Set M))) := by
  classical
  letI : Nonempty (closure (U : Set M)) := (hU.nonempty.mono subset_closure).to_subtype
  have hex (x : closure (U : Set M)) :
      ∃ a : BoundaryAtlas.AmbientChart (closure (U : Set M)), x.val ∈ a.map.source := by
    by_cases hx : x.val ∈ U
    · exact interiorChart U hx
    · apply frontierChart U γ hγ hf hExt
      rw [U.isOpen.frontier_eq]
      exact ⟨x.property, hx⟩
  choose A hA using hex
  exact ⟨BoundaryAtlas.atlasOf A hA, BoundaryAtlas.manifoldOf A hA,
    BoundaryAtlas.smoothOut A hA, BoundaryAtlas.smoothIn A hA U subset_closure⟩

end
end JordanAssembly

end OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro M _ _ _ _ U γ hU _ hExt hγ hf
  exact OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2.JordanAssembly.smoothClosure U γ hU hExt hγ hf
