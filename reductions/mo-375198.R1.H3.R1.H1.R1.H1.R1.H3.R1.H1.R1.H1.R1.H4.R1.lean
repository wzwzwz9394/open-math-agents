import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1

open Manifold Set Metric TopologicalSpace Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Disk := closedBall (0 : Plane) 1
private def openDisk : Opens Plane := ⟨ball 0 1, isOpen_ball⟩

private def intoClosure {M : Type} [TopologicalSpace M] (U : Opens M) :
    U → closure (U : Set M) := Set.inclusion subset_closure

private def intoDisk : openDisk → Disk := Set.inclusion ball_subset_closedBall

private theorem open_eq_ball (W : Set Plane) (ho : IsOpen W) (hne : W.Nonempty)
    (hc : IsCompact (closure W)) (hf : frontier W = sphere 0 1) :
    W = ball 0 1 := by
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn (hne.mono subset_closure) continuous_norm.continuousOn
  have hbound : closure W ⊆ closedBall 0 ‖x‖ := fun y hy =>
    mem_closedBall_zero_iff.mpr (hmax hy)
  have hxW : x ∉ W := by
    intro hxW
    have hxint := interior_mono (subset_closure.trans hbound) (ho.interior_eq.symm ▸ hxW)
    rw [interior_closedBall'] at hxint
    exact (lt_irrefl _) (mem_ball_zero_iff.mp hxint)
  have hxf : x ∈ frontier W := by
    rw [ho.frontier_eq]
    exact ⟨hx, hxW⟩
  have hxnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (hf ▸ hxf)
  have hsub : W ⊆ ball 0 1 := by
    have hclosed : W ⊆ closedBall 0 1 := hxnorm ▸ subset_closure.trans hbound
    simpa [ho.interior_eq, interior_closedBall'] using interior_mono hclosed
  have hfront : closure W \ W = sphere (0 : Plane) 1 := ho.frontier_eq ▸ hf
  refine hsub.antisymm ((convex_ball (0 : Plane) 1).isPreconnected.subset_of_closure_inter_subset
    ho ?_ ?_)
  · obtain ⟨p, hp⟩ := hne
    exact ⟨p, hsub hp, hp⟩
  · intro y hy
    by_contra hyW
    have hys : y ∈ sphere (0 : Plane) 1 := hfront ▸ ⟨hy.1, hyW⟩
    exact (mem_ball_zero_iff.mp hy.2).ne (mem_sphere_zero_iff_norm.mp hys)

private theorem topologicalDisk
    (h1 : ∀ γ : Circle → ℂ, IsEmbedding γ →
      ∃ e : ℂ ≃ₜ ℂ, e '' range γ = sphere 0 1) {M : Type} [TopologicalSpace M]
    (T : M ≃ₜ Plane) (U : Opens M) (γ : Circle → M)
    (hU : IsConnected (U : Set M)) (hc : IsCompact (closure (U : Set M)))
    (he : IsEmbedding γ) (hf : range γ = frontier (U : Set M)) :
    ∃ F : closure (U : Set M) ≃ₜ Disk,
      (∀ x : closure (U : Set M), (F x : Plane) ∈ ball 0 1 ↔ x.val ∈ U) ∧
      frontier (U : Set M) ⊆ closure ((closure (U : Set M))ᶜ) := by
  let L := Complex.orthonormalBasisOneI.repr
  let S := T.trans L.symm.toHomeomorph
  obtain ⟨e, heq⟩ := h1 (S ∘ γ) (S.isEmbedding.comp he)
  let G : M ≃ₜ Plane := S.trans (e.trans L.toHomeomorph)
  have hG : G '' frontier (U : Set M) = sphere 0 1 := by
    rw [← hf]
    have hcomp : G '' range γ = L.toHomeomorph '' (e '' range (S ∘ γ)) := by
      rw [range_comp, image_image, image_image]
      rfl
    rw [hcomp, heq]
    change L.toIsometryEquiv '' sphere 0 1 = sphere 0 1
    rw [L.toIsometryEquiv.image_sphere]
    simp [L]
  have hab : G '' (U : Set M) = ball 0 1 := by
    apply open_eq_ball _ (G.isOpenMap _ U.isOpen) (hU.nonempty.image _)
    · rw [← G.image_closure]
      exact hc.image G.continuous
    · rwa [← G.image_frontier]
  have hcl : G '' closure (U : Set M) = Disk := by
    rw [G.image_closure, hab, closure_ball _ one_ne_zero]
  have hmem (A : Set M) (x : M) : G x ∈ G '' A ↔ x ∈ A :=
    ⟨fun ⟨y, hy, hyx⟩ => (G.injective hyx) ▸ hy, fun hx => mem_image_of_mem _ hx⟩
  refine ⟨G.subtype (fun x => by rw [← hcl, hmem]), ?_, ?_⟩
  · intro x
    change G x.val ∈ ball 0 1 ↔ x.val ∈ U
    rw [← hab, hmem]
    rfl
  · have hp : G ⁻¹' Disk = closure (U : Set M) := by rw [← hcl, preimage_image_eq _ G.injective]
    intro x hx
    have hx' : G x ∈ sphere 0 1 := hG ▸ mem_image_of_mem G hx
    rw [← hp, ← preimage_compl, ← G.preimage_closure, mem_preimage, closure_compl,
      interior_closedBall _ one_ne_zero]
    exact fun hy => (mem_ball_zero_iff.mp hy).ne (mem_sphere_zero_iff_norm.mp hx')

private theorem chartOfClosedDisk {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    (U : Opens M) (hne : (U : Set M).Nonempty)
    [ChartedSpace (EuclideanHalfSpace 2) (closure (U : Set M))]
    (hin : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (intoClosure U))
    (hout : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (Subtype.val : closure (U : Set M) → M))
    (F : closure (U : Set M) ≃ₜ Disk)
    (hf : ∀ x : closure (U : Set M), (F x : Plane) ∈ ball 0 1 ↔ x.val ∈ U)
    (hF : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (fun x : closure (U : Set M) => (F x : Plane)))
    (hFi : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (F.symm ∘ intoDisk)) :
    ∃ e : OpenPartialHomeomorph M Plane, e.source = U ∧ e.target = ball 0 1 ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target := by
  let f (x : U) : openDisk := ⟨(F (intoClosure U x)).val, (hf _).mpr x.property⟩
  let g (y : openDisk) : U := ⟨(F.symm (intoDisk y)).val, (hf _).mp (by
    rw [F.apply_symm_apply]
    exact y.property)⟩
  let d : U ≃ₜ openDisk :=
    { toFun := f
      invFun := g
      left_inv := fun x => by
        apply Subtype.ext
        change (F.symm (F (intoClosure U x))).val = x.val
        rw [F.symm_apply_apply]
        rfl
      right_inv := fun y => by
        apply Subtype.ext
        change (F (F.symm (intoDisk y))).val = y.val
        rw [F.apply_symm_apply]
        rfl
      continuous_toFun := (F.continuous.comp (continuous_inclusion subset_closure)).subtype_val.subtype_mk _
      continuous_invFun :=
        (F.symm.continuous.comp (continuous_inclusion ball_subset_closedBall)).subtype_val.subtype_mk _ }
  have hdf : ContMDiff (𝓡 2) (𝓡 2) ∞ d :=
    (ContMDiff.subtypeVal_comp_iff openDisk _).mp (hF.comp hin)
  have hdg : ContMDiff (𝓡 2) (𝓡 2) ∞ d.symm :=
    (ContMDiff.subtypeVal_comp_iff U _).mp (hout.comp hFi)
  letI : Nonempty U := hne.to_subtype
  let hb : Nonempty openDisk := ⟨⟨0, mem_ball_self zero_lt_one⟩⟩
  let u := U.openPartialHomeomorphSubtypeCoe inferInstance
  let b := openDisk.openPartialHomeomorphSubtypeCoe hb
  let e := (u.symm.trans d.toOpenPartialHomeomorph).trans b
  have hsrc : e.source = U := by
    simp [e, u, b]
  have htgt : e.target = ball 0 1 := by
    change e.target = (openDisk : Set Plane)
    simp [e, u, b]
  refine ⟨e, hsrc, htgt, ?_, ?_⟩
  · intro x hx
    have hxU : x ∈ (U : Set M) := hsrc ▸ hx
    let xU : U := ⟨x, hxU⟩
    have ha : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun y : U => (d y : Plane)) xU :=
      (contMDiff_subtype_val.comp hdf).contMDiffAt
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (f := (e : M → Plane)) (x := xU)).mp
    convert ha using 1
    funext y
    change (d (u.symm (u y)) : Plane) = d y
    rw [u.left_inv (by simp [u])]
  · intro y hy
    have hyB : y ∈ ball (0 : Plane) 1 := htgt ▸ hy
    let yB : openDisk := ⟨y, hyB⟩
    have ha : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun z : openDisk => (d.symm z : M)) yB :=
      (contMDiff_subtype_val.comp hdg).contMDiffAt
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (f := (e.symm : Plane → M)) (x := yB)).mp
    convert ha using 1
    funext z
    change (d.symm (b.symm (b z)) : M) = d.symm z
    rw [b.left_inv (by simp [b])]

/-- Topological Schoenflies in the complex plane. -/
def H1 : Prop :=
  ∀ γ : Circle → ℂ, IsEmbedding γ →
    ∃ e : ℂ ≃ₜ ℂ, e '' range γ = sphere 0 1

/-- A relatively compact smooth Jordan domain has a smooth structure on
its closure, with smooth inclusions from the interior and into the ambient surface. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [IsManifold (𝓡 2) ∞ M] (U : Opens M) (γ : Circle → M),
    IsConnected (U : Set M) → IsCompact (closure (U : Set M)) →
    frontier (U : Set M) ⊆ closure ((closure (U : Set M))ᶜ) →
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ → range γ = frontier (U : Set M) →
    ∃ C : ChartedSpace (EuclideanHalfSpace 2) (closure (U : Set M)),
      letI := C
      IsManifold (𝓡∂ 2) ∞ (closure (U : Set M)) ∧
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (Subtype.val : closure (U : Set M) → M) ∧
      ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (intoClosure U)

/-- Smooth classification of a compact manifold with boundary homeomorphic to
the closed disk. The conditions express smoothness into the standard disk in
ambient coordinates and smoothness of the inverse on its interior. -/
def H3 : Prop :=
  ∀ (D : Type) [TopologicalSpace D] [T2Space D] [CompactSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    (h : D ≃ₜ Disk),
    ∃ F : D ≃ₜ Disk,
      (∀ x : D, (F x : Plane) ∈ ball 0 1 ↔ (h x : Plane) ∈ ball 0 1) ∧
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (fun x : D => (F x : Plane)) ∧
      ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (F.symm ∘ intoDisk)

theorem main : H1 → H2 → H3 → OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 M _ _ _ _ T U γ ho hU hc he hf
  let V : Opens M := ⟨U, ho⟩
  obtain ⟨G, hG, hExt⟩ := topologicalDisk h1 T V γ hU hc he.isEmbedding hf
  obtain ⟨C, hM, hout, hin⟩ := h2 M V γ hU hc hExt he hf
  letI := C
  letI : CompactSpace (closure U) := isCompact_iff_compactSpace.mp hc
  obtain ⟨F, hF, hs, hsi⟩ := h3 (closure U) G
  exact chartOfClosedDisk V hU.nonempty hin hout F (fun x => (hF x).trans (hG x)) hs hsi

end

end OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
