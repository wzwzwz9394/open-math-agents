import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3

open Manifold Set Metric TopologicalSpace Topology
open scoped Manifold ContDiff Topology
noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Disk := closedBall (0 : Plane) 1
private abbrev Half := EuclideanHalfSpace 2
private abbrev L := Complex.orthonormalBasisOneI.repr

private def sign (b : Bool) : ℂ := if b then -1 else 1
private theorem sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]
private theorem norm_sign (b : Bool) : ‖sign b‖ = 1 := by cases b <;> simp [sign]

private def cayley (z : ℂ) : ℂ := (1 + z) / (1 - z)
private def uncayley (w : ℂ) : ℂ := (w - 1) / (w + 1)

private theorem re_cayley (z : ℂ) :
    (cayley z).re = (1 - ‖z‖ ^ 2) / Complex.normSq (1 - z) := by
  rw [cayley, Complex.div_re, ← add_div, Complex.sq_norm]
  congr 1
  simp [Complex.normSq_apply]
  ring

private theorem normSq_sub_add (w : ℂ) :
    Complex.normSq (w + 1) - Complex.normSq (w - 1) = 4 * w.re := by
  simp [Complex.normSq_apply]
  ring

private theorem uncayley_cayley {z : ℂ} (hz : z ≠ 1) : uncayley (cayley z) = z := by
  have h : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have h' : cayley z + 1 ≠ 0 := by
    intro he
    have hh : cayley z = -1 := eq_neg_of_add_eq_zero_left he
    have hs := (div_eq_iff h).mp hh
    have hh2 : (2 : ℂ) = 0 := by linear_combination hs
    norm_num at hh2
  apply (div_eq_iff h').mpr
  unfold cayley
  field_simp
  <;> ring

private theorem cayley_uncayley {w : ℂ} (hw : w + 1 ≠ 0) : cayley (uncayley w) = w := by
  have h' : 1 - uncayley w ≠ 0 := by
    intro he
    have hh : uncayley w = 1 := (sub_eq_zero.mp he).symm
    have hs := (div_eq_iff hw).mp hh
    have hh2 : (2 : ℂ) = 0 := by linear_combination -hs
    norm_num at hh2
  apply (div_eq_iff h').mpr
  unfold uncayley
  field_simp
  <;> ring

private def forward (b : Bool) (x : Plane) : Plane := L (cayley (sign b * L.symm x))
private def backward (b : Bool) (y : Plane) : Plane := L (sign b * uncayley (L.symm y))

private def source (b : Bool) : Set Plane := {x | sign b * L.symm x ≠ 1}
private def target : Set Plane := {y | L.symm y + 1 ≠ 0}

private theorem repr_zero (z : ℂ) : L z 0 = z.re := by simp [Complex.orthonormalBasisOneI_repr_apply]

private theorem inverse_source (b : Bool) {x : Plane} (hx : x ∈ source b) :
    backward b (forward b x) = x := by
  simp only [backward, forward, LinearIsometryEquiv.symm_apply_apply, uncayley_cayley hx,
    ← mul_assoc, sign_sq, one_mul, LinearIsometryEquiv.apply_symm_apply]

private theorem inverse_target (b : Bool) {y : Plane} (hy : y ∈ target) :
    forward b (backward b y) = y := by
  simp only [backward, forward, LinearIsometryEquiv.symm_apply_apply,
    ← mul_assoc, sign_sq, one_mul, cayley_uncayley hy, LinearIsometryEquiv.apply_symm_apply]

private theorem half_target (y : Half) : y.val ∈ target := by
  have hy : 0 ≤ (L.symm y.val).re := by simpa only [← repr_zero, L.apply_symm_apply] using y.property
  change L.symm y.val + 1 ≠ 0
  intro h
  have h' := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h'
  linarith

private theorem forward_half (b : Bool) (x : Disk) : 0 ≤ forward b x.val 0 := by
  have h : ‖sign b * L.symm x.val‖ ≤ 1 := by
    rw [norm_mul, norm_sign, one_mul, L.symm.norm_map]
    exact mem_closedBall_zero_iff.mp x.property
  rw [forward, repr_zero, re_cayley]
  exact div_nonneg (by nlinarith [norm_nonneg (sign b * L.symm x.val)]) (Complex.normSq_nonneg _)

private theorem backward_disk (b : Bool) (y : Half) : backward b y.val ∈ closedBall (0 : Plane) 1 := by
  have hy : 0 ≤ (L.symm y.val).re := by simpa only [← repr_zero, L.apply_symm_apply] using y.property
  have hn := Complex.normSq_pos.mpr (half_target y)
  rw [mem_closedBall_zero_iff, backward, L.norm_map, norm_mul, norm_sign, one_mul]
  have hq : Complex.normSq (uncayley (L.symm y.val)) ≤ 1 := by
    rw [uncayley, Complex.normSq_div, div_le_iff₀ hn, one_mul]
    linarith [normSq_sub_add (L.symm y.val)]
  rw [← Complex.sq_norm] at hq
  nlinarith [norm_nonneg (uncayley (L.symm y.val))]

private theorem backward_source (b : Bool) (y : Half) : backward b y.val ∈ source b := by
  change sign b * (L.symm (L (sign b * uncayley (L.symm y.val)))) ≠ 1
  simp only [L.symm_apply_apply, ← mul_assoc, sign_sq, one_mul]
  intro he
  have hh := (div_eq_iff (half_target y)).mp he
  have h2 : (2 : ℂ) = 0 := by linear_combination -hh
  norm_num at h2

private theorem contDiff_forward (b : Bool) {x : Plane} (hx : x ∈ source b) :
    ContDiffAt ℝ ∞ (forward b) x := by
  have h : (1 : ℂ) - sign b * L.symm x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hs : ContDiffAt ℝ ∞ (fun z : Plane => sign b * L.symm z) x :=
    contDiffAt_const.mul L.symm.contDiff.contDiffAt
  have hc : ContDiffAt ℝ ∞ cayley (sign b * L.symm x) := by
    unfold cayley
    simp only [div_eq_mul_inv]
    fun_prop (disch := exact h)
  have hc' := hc.comp x hs
  change ContDiffAt ℝ ∞ (L ∘ (cayley ∘ fun z : Plane => sign b * L.symm z)) x
  exact L.contDiff.contDiffAt.comp x hc'

private theorem contDiff_backward (b : Bool) {y : Plane} (hy : y ∈ target) :
    ContDiffAt ℝ ∞ (backward b) y := by
  have hc : ContDiffAt ℝ ∞ uncayley (L.symm y) := by
    unfold uncayley
    simp only [div_eq_mul_inv]
    fun_prop (disch := exact hy)
  have hc' := hc.comp y L.symm.contDiff.contDiffAt
  have hs : ContDiffAt ℝ ∞ ((fun _ : Plane => sign b) * (uncayley ∘ L.symm)) y :=
    contDiffAt_const.mul hc'
  change ContDiffAt ℝ ∞ (L ∘ ((fun _ : Plane => sign b) * (uncayley ∘ L.symm))) y
  exact L.contDiff.contDiffAt.comp y hs

private def diskChart (b : Bool) : OpenPartialHomeomorph Disk Half where
  toFun x := ⟨forward b x.val, forward_half b x⟩
  invFun y := ⟨backward b y.val, backward_disk b y⟩
  source := Subtype.val ⁻¹' source b
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun y _ => backward_source b y
  left_inv' := fun _ hx => Subtype.ext (inverse_source b hx)
  right_inv' := fun y _ => Subtype.ext (inverse_target b (half_target y))
  open_source := by
    have h : Continuous (fun x : Disk => sign b * L.symm x.val) := by fun_prop
    exact isOpen_ne_fun h continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    apply IsEmbedding.subtypeVal.continuousOn_iff.mpr
    intro x hx
    exact ((contDiff_forward b hx).continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
  continuousOn_invFun := by
    apply IsEmbedding.subtypeVal.continuousOn_iff.mpr
    intro y _
    exact ((contDiff_backward b (half_target y)).continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt

private def side (x : Disk) : Bool := by
  classical
  exact decide (L.symm x.val = 1)

private theorem mem_diskChart (x : Disk) : x ∈ (diskChart (side x)).source := by
  change sign (side x) * L.symm x.val ≠ 1
  by_cases h : L.symm x.val = 1
  · have hs : side x = true := by simp only [side, h, decide_true]
    rw [hs, h]
    norm_num [sign]
  · have hs : side x = false := by simp only [side, h, decide_false]
    simpa only [hs, sign, Bool.false_eq_true, if_false, one_mul] using h

private def diskAtlas : ChartedSpace Half Disk where
  atlas := range diskChart
  chartAt x := diskChart (side x)
  mem_chart_source := mem_diskChart
  chart_mem_atlas x := mem_range_self _

private theorem chart_change_smooth (a b : Bool) :
    ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ ((diskChart a).symm.trans (diskChart b)) ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' ((diskChart a).symm.trans (diskChart b)).source ∩ range (𝓡∂ 2)) := by
  intro z hz
  rcases hz.2 with ⟨y, rfl⟩
  have hy : y ∈ ((diskChart a).symm.trans (diskChart b)).source := by
    have hy' := hz.1
    change (𝓡∂ 2).symm ((𝓡∂ 2) y) ∈
      ((diskChart a).symm.trans (diskChart b)).source at hy'
    rwa [ModelWithCorners.left_inv] at hy'
  have hby : backward a y.val ∈ source b := by
    change (diskChart a).symm y ∈ (diskChart b).source
    have hb := hy.2
    rw [OpenPartialHomeomorph.symm_symm] at hb
    exact hb
  have h := (contDiff_forward b hby).comp _ (contDiff_backward a (half_target y))
  have heq (w : Half) :
      ((𝓡∂ 2) ∘ ((diskChart a).symm.trans (diskChart b)) ∘ (𝓡∂ 2).symm) ((𝓡∂ 2) w)
        = (forward b ∘ backward a) ((𝓡∂ 2) w) := by
    simp only [Function.comp_apply, ModelWithCorners.left_inv]
    rfl
  apply h.contDiffWithinAt.congr
  · intro z hz'
    obtain ⟨w, hw⟩ := hz'.2
    rw [← hw]
    exact heq w
  · exact heq y

private theorem diskManifold : letI := diskAtlas; IsManifold (𝓡∂ 2) ∞ Disk := by
  letI := diskAtlas
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  exact chart_change_smooth a b

private theorem disk_val_smooth :
    letI := diskAtlas
    ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (Subtype.val : Disk → Plane) := by
  letI := diskAtlas
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h := contDiff_backward (side x) (half_target (diskChart (side x) x))
  apply h.contDiffWithinAt.congr
  · rintro _ ⟨y, rfl⟩
    change (((diskChart (side x)).symm ((𝓡∂ 2).symm ((𝓡∂ 2) y))) : Disk).val =
      backward (side x) y.val
    rw [ModelWithCorners.left_inv] <;> rfl
  · change (((diskChart (side x)).symm ((𝓡∂ 2).symm ((𝓡∂ 2) (diskChart (side x) x)))) : Disk).val =
      backward (side x) (diskChart (side x) x).val
    rw [ModelWithCorners.left_inv] <;> rfl

private def openDisk : Opens Plane := ⟨ball 0 1, isOpen_ball⟩
private def intoDisk : openDisk → Disk := Set.inclusion ball_subset_closedBall

private theorem intoDisk_smooth :
    letI := diskAtlas
    ContMDiff (𝓡 2) (𝓡∂ 2) ∞ intoDisk := by
  letI := diskAtlas
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(continuous_inclusion ball_subset_closedBall).continuousAt, ?_⟩
  have h := contDiff_forward (side (intoDisk x)) (mem_diskChart (intoDisk x))
  let e := extChartAt (𝓡 2) x
  have he : e x = x.val := rfl
  rw [show extChartAt (𝓡 2) x x = x.val from he]
  apply h.contDiffWithinAt.congr_of_eventuallyEq
  · filter_upwards [nhdsWithin_le_nhds ((isOpen_extChartAt_target (I := 𝓡 2) x).mem_nhds
      (show x.val ∈ e.target by rw [← he]; exact mem_extChartAt_target (I := 𝓡 2) x))] with z hz
    change forward (side (intoDisk x)) (e.symm z).val =
      forward (side (intoDisk x)) z
    rw [← show e (e.symm z) = (e.symm z).val from rfl, e.right_inv hz]
  · change forward (side (intoDisk x)) (e.symm x.val).val = forward (side (intoDisk x)) x.val
    rw [← he]
    change forward (side (intoDisk x)) ((extChartAt (𝓡 2) x).symm (extChartAt (𝓡 2) x x)).val = _
    rw [extChartAt_to_inv]
    exact congrArg (forward (side (intoDisk x))) he.symm

end

end OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3

open OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3 in
theorem OMA.solution : OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 :=
  ⟨diskAtlas, diskManifold, disk_val_smooth, intoDisk_smooth⟩
