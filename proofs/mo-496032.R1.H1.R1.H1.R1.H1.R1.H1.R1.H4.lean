import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped ContDiff Manifold Topology
open OMA.S_mo_496032 Set
open OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4

set_option maxHeartbeats 800000 in
theorem spatial_derivative : H4 := by
  intro S _ _ _ F hF x
  let c := chartAt E2 x
  let D : Set (ℝ × E2) := Icc 0 1 ×ˢ c.target
  let k (p : ℝ × E2) := F p.1 (c.symm p.2)
  have hs : ContMDiffOn (𝓘(ℝ, E2)) (𝓘(ℝ, E2)) ∞ c.symm c.target :=
    contMDiffOn_chart_symm
  have htime : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ (id : ℝ → ℝ) (Icc (0 : ℝ) 1) :=
    contMDiff_id.contMDiffOn
  have hchart := htime.prodMap hs
  have hF' : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞ k D := by
    exact hF.comp hchart (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hk : ContDiffOn ℝ ∞ k D := by
    simp_rw +instances [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hF'
    exact hF'.contDiffOn
  let b (p : ℝ × E2) (y : E2) := F p.1 (c.symm y)
  have hb : ContDiffOn ℝ ∞ (Function.uncurry b) (D ×ˢ c.target) :=
    hk.comp ((contDiff_fst.fst.prodMk contDiff_snd).contDiffOn)
      (fun p hp => ⟨hp.1.1, hp.2⟩)
  change ContinuousOn (fun p : ℝ × E2 => fderiv ℝ (b p) p.2) D
  have hder : ContinuousOn (fun p : ℝ × E2 => fderivWithin ℝ (b p) c.target p.2) D := by
    intro p hp
    have h := (hb (p, p.2) ⟨hp, hp.2⟩).fderivWithin
      (contDiffWithinAt_snd (n := 0)) c.open_target.uniqueDiffOn (by simp) hp
      (fun q hq => hq.2)
    exact h.continuousWithinAt
  exact hder.congr fun p hp => (fderivWithin_of_mem_nhds (c.open_target.mem_nhds hp.2)).symm

end OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 :=
  OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4.spatial_derivative
