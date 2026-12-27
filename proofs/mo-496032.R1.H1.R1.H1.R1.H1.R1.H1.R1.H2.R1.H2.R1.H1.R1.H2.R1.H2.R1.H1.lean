import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Manifold ContDiff Topology Matrix
open OMA.S_mo_496032 Set Filter Function

namespace OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]

private theorem smooth_frame {F : ℝ → S → E3} (hs : SmoothFamily F)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, IsImmersion (F t))
    (p : ℝ × S) (hp : p ∈ Icc 0 1 ×ˢ univ) :
    ∃ A : ℝ × S → E2 →L[ℝ] E3,
      ContMDiffWithinAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E2 →L[ℝ] E3)) ∞ A
        (Icc 0 1 ×ˢ univ) p ∧
      ∀ᶠ q in 𝓝[Icc 0 1 ×ˢ univ] p, Injective (A q) ∧
        ∀ v, A q v ∈ (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F q.1) q.2).toLinearMap.range := by
  let K : Set (ℝ × S) := Icc 0 1 ×ˢ univ
  let A := inTangentCoordinates (𝓘(ℝ, E2)) (𝓘(ℝ, E3))
    (Prod.snd : ℝ × S → S) (fun (q : ℝ × S) => F q.1 q.2)
    (fun q => mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F q.1) q.2) p
  have hs' : ContMDiffWithinAt
      (((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞
      (fun q : (ℝ × S) × S => F q.1.1 q.2) (K ×ˢ univ) (p, p.2) := by
    have hm : MapsTo (fun q : (ℝ × S) × S => (q.1.1, q.2)) (K ×ˢ univ) K :=
      fun _ hq => ⟨hq.1.1, mem_univ _⟩
    have hfst : ContMDiffWithinAt
        (((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))).prod (𝓘(ℝ, E2))) ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) ∞
        (Prod.fst : (ℝ × S) × S → ℝ × S) (K ×ˢ univ) (p, p.2) :=
      contMDiffWithinAt_fst
    exact (hs p hp).comp (p, p.2) (hfst.fst.prodMk contMDiffWithinAt_snd) hm
  have hA : ContMDiffWithinAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E2 →L[ℝ] E3)) ∞ A K p := by
    simpa only [A, mfderivWithin_univ] using
      (hs'.mfderivWithin (g := Prod.snd) contMDiffWithinAt_snd hp (mapsTo_univ _ _) (by simp)
        uniqueMDiffOn_univ)
  have hAeq (q : ℝ × S) (hq : q.2 ∈ (extChartAt (𝓘(ℝ, E2)) p.2).source) :
      A q = (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F q.1) q.2).comp
        (mfderivWithin (𝓘(ℝ, E2)) (𝓘(ℝ, E2)) (extChartAt (𝓘(ℝ, E2)) p.2).symm
          (range (𝓘(ℝ, E2))) (extChartAt (𝓘(ℝ, E2)) p.2 q.2)) := by
    unfold A
    rw [inTangentCoordinates_eq_mfderiv_comp (by simpa using hq)
      (by rw [chartAt_self_eq]; exact mem_univ _),
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_id,
      ContinuousLinearMap.id_comp]
  refine ⟨A, hA, ?_⟩
  · have hevent : ∀ᶠ q : ℝ × S in 𝓝[K] p,
        q.2 ∈ (extChartAt (𝓘(ℝ, E2)) p.2).source :=
      continuous_snd.continuousWithinAt.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds _)
    filter_upwards [hevent, self_mem_nhdsWithin (s := K) (a := p)] with q hq hk
    rw [hAeq q hq]
    have hb := isInvertible_mfderivWithin_extChartAt_symm
      ((extChartAt (𝓘(ℝ, E2)) p.2).map_source hq)
    exact ⟨((hi q.1 hk.1).2 q.2).comp hb.injective, fun v => ⟨_, rfl⟩⟩

end OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro S _ _ _ F smooth imm p hp
  exact OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.smooth_frame smooth imm p hp
