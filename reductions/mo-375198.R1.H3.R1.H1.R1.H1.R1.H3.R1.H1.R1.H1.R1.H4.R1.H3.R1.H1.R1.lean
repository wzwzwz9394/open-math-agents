import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1

open Manifold Set Metric TopologicalSpace Topology Filter
open scoped Manifold ContDiff Topology

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Disk := closedBall (0 : Plane) 1
private abbrev Half := EuclideanHalfSpace 2

private theorem extend_target_interior {M : Type} [TopologicalSpace M]
    (c : OpenPartialHomeomorph M Half) (x : M) (hx : x ∈ c.source) :
    (interior (c.extend (𝓡∂ 2)).target).Nonempty := by
  let I := 𝓡∂ 2
  obtain ⟨V, hV, hVi⟩ := I.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp c.open_target
  have ht : (c.extend I).target = V ∩ range I := by
    rw [OpenPartialHomeomorph.extend_target', ← hVi,
      image_preimage_eq_inter_range]
  let p := I (c x)
  have hp : p ∈ V := by
    change c x ∈ I ⁻¹' V
    exact hVi.symm ▸ c.map_source hx
  have hc : p ∈ closure (interior (range I)) :=
    I.range_subset_closure_interior (mem_range_self _)
  have hn := mem_closure_iff_nhds.mp hc V (hV.mem_nhds hp)
  exact hn.mono (by rw [ht, interior_inter, hV.interior_eq])

private theorem immersion_range_interior {M : Type} [TopologicalSpace M] [Nonempty M]
    [ChartedSpace Half M] {f : M → Plane}
    (hf : IsImmersion (𝓡∂ 2) (𝓡 2) ∞ f) :
    (interior (range f)).Nonempty := by
  let x : M := Classical.choice inferInstance
  obtain ⟨F, _, _, him⟩ := hf
  let h := him x
  let U := interior (h.domChart.extend (𝓡∂ 2)).target
  have hU : U.Nonempty := extend_target_interior h.domChart x h.mem_domChart_source
  let A : Plane →L[ℝ] Plane := h.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Plane F)
  have hA : Function.Injective A := by
    intro a b he
    exact congrArg Prod.fst (h.equiv.injective he)
  let L := (LinearEquiv.ofInjectiveEndo A.toLinearMap hA).toContinuousLinearEquiv
  have hLt : L '' U ⊆ h.codChart.target := by
    rintro _ ⟨y, hy, rfl⟩
    have ht : (h.codChart.extend (𝓡 2)).target = h.codChart.target := by
      rw [OpenPartialHomeomorph.extend_target']
      simp
    rw [← ht]
    exact h.map_target_subset_target ⟨y, interior_subset hy, rfl⟩
  have hLo : IsOpen (L '' U) := L.toHomeomorph.isOpenMap _ isOpen_interior
  let W := h.codChart.symm '' (L '' U)
  have hW : IsOpen W := h.codChart.isOpen_image_symm_of_subset_target hLo hLt
  have hsub : W ⊆ range f := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hy' := interior_subset hy
    let z := (h.domChart.extend (𝓡∂ 2)).symm y
    have hz : z ∈ h.domChart.source := by
      have hh := (h.domChart.extend (𝓡∂ 2)).map_target hy'
      rwa [OpenPartialHomeomorph.extend_source] at hh
    have hsource := h.source_subset_preimage_source hz
    have he : h.codChart (f z) = L y := h.writtenInCharts hy'
    refine ⟨z, ?_⟩
    rw [← he, h.codChart.left_inv hsource]
  exact ((hU.image L).image h.codChart.symm).mono
    (interior_maximal hsub hW)


private theorem embedding_range_interior {M : Type} [TopologicalSpace M] [Nonempty M]
    [ChartedSpace Half M] {f : M → Plane}
    (hf : IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ f) :
    (interior (range f)).Nonempty := immersion_range_interior hf.isImmersion

private theorem disk_of_frontier (K : Set Plane)
    (hk : IsCompact K) (hne : (interior K).Nonempty)
    (hf : frontier K = sphere 0 1) : K = Disk := by
  have hclosed := hk.isClosed
  obtain ⟨x, hx, hmax⟩ := hk.exists_isMaxOn (hne.mono interior_subset)
    continuous_norm.continuousOn
  have hbound : K ⊆ closedBall 0 ‖x‖ := fun y hy =>
    mem_closedBall_zero_iff.mpr (hmax hy)
  have hxint : x ∉ interior K := by
    intro hxint
    have hin := interior_mono hbound hxint
    rw [interior_closedBall'] at hin
    exact (lt_irrefl _) (mem_ball_zero_iff.mp hin)
  have hfront : K \ interior K = sphere (0 : Plane) 1 := by
    simpa [frontier, hclosed.closure_eq] using hf
  have hxnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (hfront ▸ ⟨hx, hxint⟩)
  have hsub : K ⊆ Disk := by simpa only [hxnorm] using hbound
  have hi : interior K ⊆ ball 0 1 := by
    simpa [interior_closedBall'] using interior_mono hsub
  have hball : ball 0 1 ⊆ interior K := by
    refine (convex_ball (0 : Plane) 1).isPreconnected.subset_of_closure_inter_subset
      isOpen_interior ?_ ?_
    · obtain ⟨p, hp⟩ := hne
      exact ⟨p, hi hp, hp⟩
    · intro y hy
      by_contra hyi
      have hyK : y ∈ K := closure_minimal interior_subset hclosed hy.1
      have hys : y ∈ sphere (0 : Plane) 1 := hfront ▸ ⟨hyK, hyi⟩
      exact (mem_ball_zero_iff.mp hy.2).ne (mem_sphere_zero_iff_norm.mp hys)
  apply hsub.antisymm
  change closedBall (0 : Plane) 1 ⊆ K
  rw [← closure_ball (0 : Plane) one_ne_zero]
  exact closure_minimal (hball.trans interior_subset) hclosed

private theorem diffeo_of_image {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace Half M] [ChartedSpace Half N]
    {f : M → Plane} {g : N → Plane}
    (hf : IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ f)
    (hg : IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ g)
    (d : Diffeomorph (𝓡 2) (𝓡 2) Plane Plane ∞)
    (hr : d '' range f = range g) :
    Nonempty (Diffeomorph (𝓡∂ 2) (𝓡∂ 2) M N ∞) := by
  let F := (d.toHomeomorph.isEmbedding.comp hf.isEmbedding).toHomeomorph
  let G := hg.isEmbedding.toHomeomorph
  let T : range (d ∘ f) ≃ₜ range g := Homeomorph.setCongr ((range_comp d f).trans hr)
  let e := F.trans (T.trans G.symm)
  have he (x : M) : g (e x) = d (f x) := by
    change ((G (G.symm (T (F x)))) : Plane) = d (f x)
    rw [G.apply_symm_apply]
    rfl
  have hei (y : N) : f (e.symm y) = d.symm (g y) := by
    have h := he (e.symm y)
    rw [e.apply_symm_apply] at h
    rw [h, d.symm_apply_apply]
  refine ⟨{ toEquiv := e.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩
  · apply (ContMDiff.iff_comp_isImmersion hg.isImmersion).mpr
    exact ⟨e.continuous, (d.contMDiff.comp hf.contMDiff).congr he⟩
  · apply (ContMDiff.iff_comp_isImmersion hf.isImmersion).mpr
    exact ⟨e.symm.continuous, (d.symm.contMDiff.comp hg.contMDiff).congr hei⟩

/-- Each smooth disk admits an embedding into the plane as a compact
domain with a smooth Jordan boundary. -/
def H1 : Prop :=
  ∀ (C : ChartedSpace Half Disk),
    (letI := C; IsManifold (𝓡∂ 2) ∞ Disk) →
    letI := C
    ∃ f : Disk → Plane, IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ f ∧
      ∃ γ : Circle → Plane, IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ ∧
        range γ = frontier (range f)

/-- Smooth embedded planar circles can be put in radial graph form by an
ambient change of coordinates. -/
def H2 : Prop :=
  ∀ γ : Circle → Plane, IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ →
    ∃ (d : Diffeomorph (𝓡 2) (𝓡 2) Plane Plane ∞) (ρ : Plane → ℝ),
      ContDiffOn ℝ ∞ ρ ({0}ᶜ : Set Plane) ∧ (∀ x, 1 ≤ ρ x) ∧
      (∀ t : ℝ, 0 < t → ∀ x, ρ (t • x) = ρ x) ∧
      d '' range γ = (fun x => ρ x • x) '' sphere 0 1

/-- A smooth radial graph of radius at least one is the image of the unit
circle under a diffeomorphism of the plane. -/
def H3 : Prop :=
  ∀ ρ : Plane → ℝ, ContDiffOn ℝ ∞ ρ ({0}ᶜ : Set Plane) → (∀ x, 1 ≤ ρ x) →
    (∀ t : ℝ, 0 < t → ∀ x, ρ (t • x) = ρ x) →
    ∃ d : Diffeomorph (𝓡 2) (𝓡 2) Plane Plane ∞,
      d '' sphere 0 1 = (fun x => ρ x • x) '' sphere 0 1

section

private theorem symm_image_eq (d : Diffeomorph (𝓡 2) (𝓡 2) Plane Plane ∞)
    {A B : Set Plane} (h : d '' A = B) : d.symm '' B = A := by
  rw [← h]
  change d.toHomeomorph.symm '' (d.toHomeomorph '' A) = A
  rw [d.toHomeomorph.image_symm, preimage_image_eq _ d.toHomeomorph.injective]

private theorem normalize_image
    (h2 : H2) (h3 : H3) {K : Set Plane} (hk : IsCompact K) (hi : (interior K).Nonempty)
    {γ : Circle → Plane} (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ)
    (heq : range γ = frontier K) :
    ∃ d : Diffeomorph (𝓡 2) (𝓡 2) Plane Plane ∞, d '' K = Disk := by
  obtain ⟨a, ρ, hs, hρ, hh, ha⟩ := h2 γ hγ
  obtain ⟨b, hb⟩ := h3 ρ hs hρ hh
  let d := a.trans b.symm
  have hd : d '' range γ = sphere 0 1 := by
    change (fun x => b.symm (a x)) '' range γ = sphere 0 1
    rw [← image_image (b.symm : Plane → Plane) (a : Plane → Plane), ha, symm_image_eq b hb]
  change d.toHomeomorph '' range γ = sphere 0 1 at hd
  have hfront : frontier (d.toHomeomorph '' K) = sphere 0 1 := by
    rwa [← d.toHomeomorph.image_frontier, ← heq]
  have hint : (interior (d.toHomeomorph '' K)).Nonempty := by
    rw [← d.toHomeomorph.image_interior]
    exact hi.image _
  exact ⟨d, disk_of_frontier _ (hk.image d.contMDiff.continuous) hint hfront⟩

private theorem compact_range {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace Half M] {f : M → Plane}
    (hf : IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ f) : IsCompact (range f) :=
  isCompact_range hf.contMDiff.continuous

theorem main : H1 → H2 → H3 → OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3 C C' hC hC'
  obtain ⟨f, hf, γ, hγ, hγeq⟩ := h1 C hC
  obtain ⟨g, hg, η, hη, hηeq⟩ := h1 C' hC'
  have : Nonempty Disk := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  have hfi := @embedding_range_interior Disk _ _ C f hf
  have hgi := @embedding_range_interior Disk _ _ C' g hg
  have hkf := @compact_range Disk _ _ C f hf
  have hkg := @compact_range Disk _ _ C' g hg
  obtain ⟨d, hd⟩ := normalize_image h2 h3 hkf hfi hγ hγeq
  obtain ⟨d', hd'⟩ := normalize_image h2 h3 hkg hgi hη hηeq
  have hr : (d.trans d'.symm) '' range f = range g := by
    change (fun x => d'.symm (d x)) '' range f = range g
    rw [← image_image (d'.symm : Plane → Plane) (d : Plane → Plane), hd, symm_image_eq d' hd']
  exact @diffeo_of_image Disk Disk _ _ C C' f g hf hg (d.trans d'.symm) hr

end

end

end OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
