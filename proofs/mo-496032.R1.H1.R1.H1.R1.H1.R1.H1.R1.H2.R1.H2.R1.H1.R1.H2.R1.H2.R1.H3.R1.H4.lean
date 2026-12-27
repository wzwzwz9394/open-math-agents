import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Topology
open OMA.S_mo_496032 Set Filter Metric
open OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

namespace OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4

private def boundedSide (A : Set E3) : Set E3 :=
  {p | p ∉ A ∧ Bornology.IsBounded (connectedComponentIn Aᶜ p)}

theorem compactClosure {A : Set E3} (hA : Bornology.IsBounded A) :
    IsCompact (closure (boundedSide A)) := by
  obtain ⟨M, hM⟩ := hA.exists_norm_le
  let r := max M 0 + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hMr : M < r := by dsimp [r]; linarith [le_max_left M 0]
  have hinside : boundedSide A ⊆ closedBall (0 : E3) r := by
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    have hxr : r < ‖x‖ := lt_of_not_ge h
    have hpos := hr.trans hxr
    let ray : ℝ → E3 := fun t => t • x
    have hcont : Continuous ray := continuous_id.smul continuous_const
    have hpre : IsPreconnected (ray '' Ici (1 : ℝ)) :=
      (isPreconnected_Ici (a := (1 : ℝ))).image ray hcont.continuousOn
    have hxray : x ∈ ray '' Ici 1 := ⟨1, mem_Ici.mpr (le_refl (1 : ℝ)), one_smul ℝ x⟩
    have hout : ray '' Ici 1 ⊆ Aᶜ := by
      rintro _ ⟨t, ht, rfl⟩ ha
      have ht' : 1 ≤ t := ht
      have hn : ‖ray t‖ = t * ‖x‖ := by
        simp [ray, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ht')]
      have hle := hM _ ha
      rw [hn] at hle
      nlinarith [mul_nonneg (sub_nonneg.mpr ht') (norm_nonneg x)]
    obtain ⟨B, hB⟩ := hx.2.exists_norm_le
    let t := max 1 ((max B 0 + 1) / ‖x‖)
    have ht : 1 ≤ t := le_max_left _ _
    have hrt : ray t ∈ connectedComponentIn Aᶜ x :=
      hpre.subset_connectedComponentIn hxray hout ⟨t, ht, rfl⟩
    have hbound := hB _ hrt
    have hnorm : ‖ray t‖ = t * ‖x‖ := by
      simp [ray, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ht)]
    have hbig : max B 0 + 1 ≤ t * ‖x‖ := (div_le_iff₀ hpos).mp (le_max_right _ _)
    rw [hnorm] at hbound
    linarith [le_max_left B 0]
  exact (isCompact_closedBall (0 : E3) r).of_isClosed_subset isClosed_closure
    (closure_minimal hinside isClosed_closedBall)


end OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro A hA
  exact OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4.compactClosure hA
