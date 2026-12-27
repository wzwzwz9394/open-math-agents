import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1

open Manifold Set Metric TopologicalSpace Topology
open scoped Manifold ContDiff Topology

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Disk := closedBall (0 : Plane) 1
private def openDisk : Opens Plane := ⟨ball 0 1, isOpen_ball⟩
private def intoDisk : openDisk → Disk := Set.inclusion ball_subset_closedBall

private abbrev Half := EuclideanHalfSpace 2

-- The transport argument follows the atlas pullback for the smooth Poincare reductions.
/-- Pull the atlas back along a homeomorphism. -/
private theorem transportAtlas {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace Half M] [IsManifold (𝓡∂ 2) ∞ M] (h : N ≃ₜ M) :
    ∃ C : ChartedSpace Half N,
      letI := C
      IsManifold (𝓡∂ 2) ∞ N ∧ Nonempty (Diffeomorph (𝓡∂ 2) (𝓡∂ 2) N M ∞) := by
  let T (a : OpenPartialHomeomorph M Half) := h.transOpenPartialHomeomorph a
  have hchange (a b : OpenPartialHomeomorph M Half) :
      (T a).symm.trans (T b) = a.symm.trans b := by
    apply OpenPartialHomeomorph.ext
    · intro z
      change b (h (h.symm (a.symm z))) = b (a.symm z)
      rw [h.apply_symm_apply]
    · intro z
      change a (h (h.symm (b.symm z))) = a (b.symm z)
      rw [h.apply_symm_apply]
    · ext z
      change (z ∈ a.target ∧ h (h.symm (a.symm z)) ∈ b.source) ↔
        (z ∈ a.target ∧ a.symm z ∈ b.source)
      rw [h.apply_symm_apply]
  let charts : ChartedSpace Half N :=
    { atlas := T '' atlas Half M
      chartAt := fun x => T (chartAt Half (h x))
      mem_chart_source := fun x => mem_chart_source Half (h x)
      chart_mem_atlas := fun x => ⟨_, chart_mem_atlas Half (h x), rfl⟩ }
  have group : HasGroupoid N (contDiffGroupoid ∞ (𝓡∂ 2)) := by
    constructor
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [hchange]
    exact (contDiffGroupoid ∞ (𝓡∂ 2)).compatible ha hb
  have smooth : IsManifold (𝓡∂ 2) ∞ N := IsManifold.mk' _ _ _
  refine ⟨charts, smooth, ⟨{ toEquiv := h.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩⟩
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨h.continuous.continuousAt, ?_⟩
    let c := chartAt Half (h x)
    change ContDiffWithinAt ℝ ∞ (fun z => (𝓡∂ 2) (c (h (h.symm (c.symm ((𝓡∂ 2).symm z))))))
      _ ((𝓡∂ 2) (c (h x)))
    simp only [h.apply_symm_apply]
    exact (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓡∂ 2) (n := ∞) (x := h x))).2
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨h.symm.continuous.continuousAt, ?_⟩
    let c := chartAt Half x
    change ContDiffWithinAt ℝ ∞
      (fun z => (𝓡∂ 2) (chartAt Half (h (h.symm x)) (h (h.symm (c.symm ((𝓡∂ 2).symm z))))))
      _ ((𝓡∂ 2) (c x))
    simp only [h.apply_symm_apply]
    exact (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓡∂ 2) (n := ∞) (x := x))).2

private theorem composeVia {A B Z : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] [ChartedSpace Half A] [target : ChartedSpace Half Z]
    (C : ChartedSpace Half B)
    (e : letI := C; Diffeomorph (𝓡∂ 2) (𝓡∂ 2) B A ∞)
    (g : Nonempty (letI := C; Diffeomorph (𝓡∂ 2) (𝓡∂ 2) B Z ∞)) :
    Nonempty (Diffeomorph (𝓡∂ 2) (𝓡∂ 2) A Z ∞) := by
  let _ := C
  exact g.map (fun d => e.symm.trans d)

private theorem classifyDisk_fromAtlasUniqueness
    (uniqueness : ∀ (C C' : ChartedSpace Half Disk),
      (letI := C; IsManifold (𝓡∂ 2) ∞ Disk) →
      (letI := C'; IsManifold (𝓡∂ 2) ∞ Disk) →
      Nonempty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _
        (𝓡∂ 2) (𝓡∂ 2) Disk _ C Disk _ C' ∞))
    (D : Type) [TopologicalSpace D]
    [ChartedSpace Half D] [IsManifold (𝓡∂ 2) ∞ D]
    [standard : ChartedSpace Half Disk] [IsManifold (𝓡∂ 2) ∞ Disk]
    (h : D ≃ₜ Disk) : Nonempty (Diffeomorph (𝓡∂ 2) (𝓡∂ 2) D Disk ∞) := by
  obtain ⟨C, hC, ⟨e⟩⟩ := transportAtlas h.symm
  exact composeVia (target := standard) C e (uniqueness C standard hC inferInstance)

/-- Uniqueness up to diffeomorphism of smooth atlases on the closed disk. -/
def H1 : Prop :=
  ∀ (C C' : ChartedSpace Half Disk),
    (letI := C; IsManifold (𝓡∂ 2) ∞ Disk) →
    (letI := C'; IsManifold (𝓡∂ 2) ∞ Disk) →
    Nonempty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _
      (𝓡∂ 2) (𝓡∂ 2) Disk _ C Disk _ C' ∞)

/-- A homeomorphism of the closed disk maps its interior into its interior. -/
def H2 : Prop :=
  ∀ (e : Disk ≃ₜ Disk) (x : Disk), x.val ∈ ball (0 : Plane) 1 →
    (e x).val ∈ ball (0 : Plane) 1

/-- The standard smooth structure on the closed unit disk. -/
def H3 : Prop :=
  ∃ C : ChartedSpace (EuclideanHalfSpace 2) Disk,
    letI := C
    IsManifold (𝓡∂ 2) ∞ Disk ∧
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (Subtype.val : Disk → Plane) ∧
      ContMDiff (𝓡 2) (𝓡∂ 2) ∞ intoDisk

theorem main : H1 → H2 → H3 → OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3 D _ _ _ _ _ h
  obtain ⟨C, hC, hval, hin⟩ := h3
  letI := C
  letI := hC
  obtain ⟨F⟩ := classifyDisk_fromAtlasUniqueness h1 D h
  let e : Disk ≃ₜ Disk := h.symm.trans F.toHomeomorph
  refine ⟨F.toHomeomorph, fun x => ?_, hval.comp F.contMDiff, F.symm.contMDiff.comp hin⟩
  constructor
  · intro hx
    simpa [e] using h2 e.symm (F x) hx
  · intro hx
    simpa [e] using h2 e (h x) hx

end

end OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
