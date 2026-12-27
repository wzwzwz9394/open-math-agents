import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2

open Set Metric Topology TopologicalSpace
open scoped Topology
noncomputable section

private theorem no_exp_section (A : Circle → ℝ) (hA : Continuous A)
    (h : ∀ z, Circle.exp (A z) = z) : False := by
  let d (t : ℝ) := A (Circle.exp t) - t
  have hdc : Continuous d := (hA.comp Circle.exp.continuous).sub continuous_id
  have hd (t : ℝ) : Circle.exp (d t) = 1 := by
    change Circle.exp (A (Circle.exp t) - t) = 1
    rw [Circle.exp_sub, h, div_self']
  let n (t : ℝ) : ℤ := Classical.choose (Circle.exp_eq_one.mp (hd t))
  have hn (t : ℝ) : d t = (n t : ℝ) * (2 * Real.pi) :=
    Classical.choose_spec (Circle.exp_eq_one.mp (hd t))
  have hnC : Continuous n := by
    apply Real.isClosedEmbedding_intCast.isEmbedding.continuous_iff.mpr
    convert hdc.div_const (2 * Real.pi) using 1
    funext t
    exact ((div_eq_iff Real.two_pi_pos.ne').mpr (hn t)).symm
  have he := TotallyDisconnectedSpace.eq_of_continuous n hnC 0 (2 * Real.pi)
  have hh := (hn 0).trans ((congrArg (fun k : ℤ => (k : ℝ) * (2 * Real.pi)) he).trans
    (hn (2 * Real.pi)).symm)
  simp [d] at hh
  linarith [Real.pi_pos]

private theorem no_circle_contraction (F : unitInterval × Circle → Circle) (hF : Continuous F)
    (h0 : ∀ z, F (0, z) = z) (c : Circle) (h1 : ∀ z, F (1, z) = c) : False := by
  let S : Set unitInterval := {t | ∃ A : Circle → ℝ, Continuous A ∧
    ∀ z, Circle.exp (A z) = F (t, z)}
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp Complex.isOpen_slitPlane 1
    (Or.inl (by norm_num : 0 < (1 : ℂ).re))
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) ε hε
  have step (t s : unitInterval) (hts : dist s t < δ) : t ∈ S → s ∈ S := by
    rintro ⟨A, hA, hAexp⟩
    let g (z : Circle) := F (s,z) / F (t,z)
    have hg : Continuous g := (hF.comp (continuous_const.prodMk continuous_id)).div'
      (hF.comp (continuous_const.prodMk continuous_id))
    have hslit (z : Circle) : (g z : ℂ) ∈ Complex.slitPlane := by
      apply hb
      have hp : dist (s,z) (t,z) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hts
      have hq := hδF hp
      rw [Metric.mem_ball, Complex.dist_eq]
      change ‖(F (s,z) : ℂ) / (F (t,z) : ℂ) - 1‖ < ε
      have hn := (F (t,z)).coe_ne_zero
      rw [show (1 : ℂ) = (F (t,z) : ℂ) / (F (t,z) : ℂ) from (div_self hn).symm,
        ← sub_div, norm_div, Circle.norm_coe, div_one]
      change dist (F (s,z) : ℂ) (F (t,z) : ℂ) < ε at hq
      simpa only [Complex.dist_eq] using hq
    let a (z : Circle) := (g z : ℂ).arg
    have ha : Continuous a := by
      rw [continuous_iff_continuousAt]
      intro z
      change ContinuousAt (Complex.arg ∘ (Subtype.val ∘ g)) z
      exact (Complex.continuousAt_arg (hslit z)).comp (f := fun w : Circle => (g w : ℂ))
        (continuous_subtype_val.comp hg).continuousAt
    refine ⟨A + a, hA.add ha, fun z => ?_⟩
    change Circle.exp (A z + a z) = F (s,z)
    rw [Circle.exp_add, hAexp, show Circle.exp (a z) = g z from Circle.exp_arg _]
    simp [g]
  have hopen : IsOpen S := by
    rw [Metric.isOpen_iff]
    exact fun t ht => ⟨δ, hδ, fun s hs => step t s hs ht⟩
  have hcompl : IsOpen Sᶜ := by
    rw [Metric.isOpen_iff]
    refine fun t ht => ⟨δ, hδ, fun s hs hS => ht (step s t ?_ hS)⟩
    rwa [dist_comm]
  have hclosed : IsClosed S := by simpa only [compl_compl] using hcompl.isClosed_compl
  have hSuniv : S = univ := (show IsClopen S from ⟨hclosed, hopen⟩).eq_univ
    ⟨1, ⟨fun _ => (c : ℂ).arg, continuous_const, fun z => (Circle.exp_arg c).trans (h1 z).symm⟩⟩
  obtain ⟨A, hA, h⟩ : (0 : unitInterval) ∈ S := hSuniv ▸ mem_univ _
  exact no_exp_section A hA (fun z => (h z).trans (h0 z))

open scoped Manifold ContDiff
open Manifold

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Disk := closedBall (0 : Plane) 1
private abbrev L := Complex.orthonormalBasisOneI.repr

private def normalizeComplexForDisk (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)])⟩

private theorem disk_homeo_interior (e : Disk ≃ₜ Disk) (p : Disk)
    (hp : p.val ∈ ball (0 : Plane) 1) : (e p).val ∈ ball (0 : Plane) 1 := by
  by_contra hbad
  have hboundary : ‖(e p).val‖ = 1 :=
    le_antisymm (mem_closedBall_zero_iff.mp (e p).property)
      (le_of_not_gt (by simpa only [mem_ball_zero_iff] using hbad))
  let r : ℝ := 1 - ‖p.val‖
  have hr : 0 < r := sub_pos.mpr (mem_ball_zero_iff.mp hp)
  let ringAt (z : Circle) : Disk :=
    ⟨p.val + r • L (z : ℂ), mem_closedBall_zero_iff.mpr (by
      calc
        ‖p.val + r • L (z : ℂ)‖ ≤ ‖p.val‖ + ‖r • L (z : ℂ)‖ := norm_add_le _ _
        _ = 1 := by rw [norm_smul, Real.norm_of_nonneg hr.le, L.norm_map, Circle.norm_coe,
          mul_one]; dsimp [r]; ring)⟩
  have hring (z : Circle) : ringAt z ≠ p := by
    intro h
    have hh := congrArg Subtype.val h
    change p.val + r • L (z : ℂ) = p.val at hh
    have hz : r • L (z : ℂ) = 0 := by simpa using hh
    have hn := congrArg norm hz
    simp [norm_smul, L.norm_map, Circle.norm_coe, Real.norm_of_nonneg hr.le] at hn
    exact hr.ne' hn
  have hringC : Continuous ringAt := Continuous.subtype_mk (by fun_prop) _
  let G (v : unitInterval × Circle) : Disk :=
    ⟨(1 - v.1.val) • (e (ringAt v.2)).val, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr v.1.property.2)]
      refine mul_le_one₀ ?_ (norm_nonneg _) (mem_closedBall_zero_iff.mp (e (ringAt v.2)).property)
      linarith [v.1.property.1])⟩
  have hG : Continuous G := Continuous.subtype_mk (by fun_prop) _
  have hGp (v : unitInterval × Circle) : G v ≠ e p := by
    intro he
    have hv := congrArg (fun d : Disk => ‖d.val‖) he
    change ‖(1 - v.1.val) • (e (ringAt v.2)).val‖ = ‖(e p).val‖ at hv
    rw [hboundary, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr v.1.property.2)] at hv
    have hle : (1 - v.1.val) * ‖(e (ringAt v.2)).val‖ ≤ 1 - v.1.val := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (mem_closedBall_zero_iff.mp (e (ringAt v.2)).property) (sub_nonneg.mpr v.1.property.2)
    have hzero : v.1.val = 0 := by linarith [v.1.property.1]
    have he' : G v = e (ringAt v.2) := by
      apply Subtype.ext
      change (1 - v.1.val) • (e (ringAt v.2)).val = (e (ringAt v.2)).val
      simp [hzero]
    exact hring _ (e.injective (he'.symm.trans he))
  let q (v : unitInterval × Circle) : ℂ := L.symm ((e.symm (G v)).val - p.val)
  have hqC : Continuous q := by fun_prop
  have hq (v : unitInterval × Circle) : q v ≠ 0 := by
    intro h
    have hh : (e.symm (G v)).val - p.val = 0 := by
      apply L.symm.injective
      change L.symm ((e.symm (G v)).val - p.val) = 0 at h
      rwa [map_zero]
    have he : e.symm (G v) = p := Subtype.ext (sub_eq_zero.mp hh)
    exact hGp v (by rw [← he, e.apply_symm_apply])
  let H (v : unitInterval × Circle) : Circle := normalizeComplexForDisk (q v) (hq v)
  have hHC : Continuous H :=
    Continuous.subtype_mk (hqC.div (Complex.continuous_ofReal.comp hqC.norm)
      fun v => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hq v))) _
  have hend0 (z : Circle) : H (0,z) = z := by
    have he : G (0,z) = e (ringAt z) := by
      apply Subtype.ext
      change (1 - (0 : unitInterval).val) • (e (ringAt z)).val = _
      simp
    have hq0 : q (0,z) = r • (z : ℂ) := by
      simp only [q, he, e.symm_apply_apply]
      change L.symm (p.val + r • L (z : ℂ) - p.val) = _
      rw [add_sub_cancel_left, map_smul, L.symm_apply_apply]
    apply Subtype.ext
    change q (0,z) / (‖q (0,z)‖ : ℂ) = (z : ℂ)
    rw [hq0, norm_smul, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one,
      Complex.real_smul, mul_comm]
    exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')
  have hend1 (z : Circle) : H (1,z) = H (1,1) := by
    have hh : G (1,z) = G (1,1) := by
      apply Subtype.ext
      change (1 - (1 : unitInterval).val) • (e (ringAt z)).val =
        (1 - (1 : unitInterval).val) • (e (ringAt 1)).val
      simp
    apply Subtype.ext
    simp [H, normalizeComplexForDisk, q, hh]
  exact no_circle_contraction H hHC hend0 (H (1,1)) hend1

end

end OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 :=
  OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2.disk_homeo_interior
