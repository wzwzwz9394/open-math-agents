import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1

open Set Metric Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal NNReal ContDiff
open OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1 (euclideanLevelChart)

set_option maxHeartbeats 400000 in
private theorem cubic_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x p q : E} {r : ℝ} {C : ℝ≥0}
    (hf : ∀ y ∈ ball x r, DifferentiableAt ℝ f y)
    (hD : ∀ y ∈ ball x r, DifferentiableAt ℝ (fderiv ℝ f) y)
    (hLip : LipschitzOnWith C (fderiv ℝ (fderiv ℝ f)) (ball x r))
    (hp : p ∈ ball x r) (hq : q ∈ ball x r)
    (hpD : fderiv ℝ f p = 0) (hpB : fderiv ℝ (fderiv ℝ f) p = 0) :
    ‖f q - f p‖ ≤ (C : ℝ) * ‖q - p‖ * ‖q - p‖ * ‖q - p‖ := by
  let D := fderiv ℝ f
  let B := fderiv ℝ D
  have hB {y : E} (hy : y ∈ ball x r) : ‖B y - B p‖ ≤ (C : ℝ) * ‖y - p‖ := by
    simpa only [dist_eq_norm] using hLip.dist_le_mul y hy p hp
  let W := ball x r ∩ closedBall p ‖q - p‖
  have hW : Convex ℝ W := (convex_ball x r).inter (convex_closedBall p ‖q - p‖)
  have hpW : p ∈ W := ⟨hp, mem_closedBall_self (norm_nonneg _)⟩
  have hqW : q ∈ W := ⟨hq, Metric.mem_closedBall.mpr (by rw [dist_eq_norm])⟩
  have hboundB (y : E) (hy : y ∈ W) : ‖B y‖ ≤ C * ‖q - p‖ := by
    have hb0 : B p = 0 := hpB
    have hyclose : ‖y - p‖ ≤ ‖q - p‖ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy.2
    simpa only [hb0, sub_zero] using (hB hy.1).trans
      (mul_le_mul_of_nonneg_left hyclose C.coe_nonneg)
  have hboundD (y : E) (hy : y ∈ W) : ‖D y‖ ≤ C * ‖q - p‖ * ‖q - p‖ := by
    have hd0 : D p = 0 := hpD
    have hyclose : ‖y - p‖ ≤ ‖q - p‖ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy.2
    have he := hW.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := D)
      (fun z hz => hD z hz.1)
      hboundB hpW hy
    rw [hd0, sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left hyclose (mul_nonneg C.coe_nonneg (norm_nonneg _)))
  have hdiff := hW.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
    (fun y hy => hf y hy.1)
    hboundD hpW hqW
  exact hdiff

private theorem holder_of_cubic
    {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} {s : Set E} {C : ℝ≥0}
    (h : ∀ p ∈ s, ∀ q ∈ s, ‖f q - f p‖ ≤ (C : ℝ) * ‖q - p‖ * ‖q - p‖ * ‖q - p‖) :
    HolderOnWith C 3 f s := by
  intro p hp q hq
  have hthree : ((3 : ℝ≥0) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [edist_comm (f p) (f q), edist_comm p q, edist_nndist, edist_nndist,
    hthree, ENNReal.rpow_natCast, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_mul, NNReal.coe_pow, ← dist_nndist, ← dist_nndist,
    dist_eq_norm, dist_eq_norm]
  simpa only [pow_three, mul_assoc] using h p hp q hq

set_option maxHeartbeats 400000 in
/-- Vanishing first and second derivatives give a local cubic bound on the flat set. -/
private theorem locally_cubic_on_flat
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV : IsOpen V) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f V)
    {A : Set E} (hA : ∀ x ∈ A, x ∈ V ∧
      fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0) (x : E) (hx : x ∈ A) :
    ∃ C : ℝ≥0, ∃ t ∈ 𝓝[A] x, HolderOnWith C 3 f t := by
  let D := fderiv ℝ f
  let B := fderiv ℝ D
  have hD : ContDiffOn ℝ ∞ D V := hf.fderiv_of_isOpen hV (by simp)
  have hB : ContDiffOn ℝ ∞ B V := hD.fderiv_of_isOpen hV (by simp)
  have hxV := (hA x hx).1
  have hBa : ContDiffAt ℝ 1 B x :=
    ((hB x hxV).contDiffAt (hV.mem_nhds hxV)).of_le (by simp)
  obtain ⟨C, U, hU, hLipU⟩ := hBa.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (hV.mem_nhds hxV))
  have rV : ball x r ⊆ V := fun _ h => (hball h).2
  refine ⟨C, ball x r ∩ A, inter_mem
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr)) self_mem_nhdsWithin, ?_⟩
  apply holder_of_cubic
  intro p hp q hq
  have hf' (y : E) (hy : y ∈ ball x r) : DifferentiableAt ℝ f y :=
    ((hf y (rV hy)).contDiffAt (hV.mem_nhds (rV hy))).differentiableAt (by simp)
  have hD' (y : E) (hy : y ∈ ball x r) : DifferentiableAt ℝ D y :=
    ((hD y (rV hy)).contDiffAt (hV.mem_nhds (rV hy))).differentiableAt (by simp)
  have hLip : LipschitzOnWith C B (ball x r) :=
    hLipU.mono (fun _ hy => (hball hy).1)
  exact cubic_bound hf' hD' hLip hp.1 hq.1 (hA p hp.2).2.1 (hA p hp.2).2.2

set_option maxHeartbeats 400000 in
private theorem image_null_of_locally_cubic
    {X : Type*} [EMetricSpace X] [SecondCountableTopology X]
    {A : Set X} {f : X → ℝ} (hdimA : dimH A ≤ 2)
    (hholder : ∀ x ∈ A, ∃ C : ℝ≥0, ∃ t ∈ 𝓝[A] x, HolderOnWith C 3 f t) :
    volume (f '' A) = 0 := by
  have hdim : dimH (f '' A) ≤ dimH A / 3 :=
    dimH_image_le_of_locally_holder_on (r := 3) (f := f) (s := A) (by norm_num) hholder
  have hthree0 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have hthreeTop : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hdiv : (2 : ℝ≥0∞) / 3 < 1 :=
    (ENNReal.div_lt_iff (a := (1 : ℝ≥0∞)) (b := 3) (c := 2)
      (Or.inl hthree0) (Or.inl hthreeTop)).mpr
      (by rw [one_mul]; norm_num)
  have hlt : dimH (f '' A) < 1 :=
    (hdim.trans (ENNReal.div_le_div_right hdimA 3)).trans_lt hdiv
  have hμ := hausdorffMeasure_of_dimH_lt (s := f '' A) (d := 1)
    (by simpa only [ENNReal.coe_one] using hlt)
  exact hausdorffMeasure_real ▸ hμ

private theorem flat_image_null
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2) {V : Set E} (hV : IsOpen V) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) :
    volume (f '' {x ∈ V | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0}) = 0 := by
  let A : Set E := {x ∈ V | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0}
  change volume (f '' A) = 0
  have hu : dimH (univ : Set E) = 2 := by
    rw [Real.dimH_univ_eq_finrank, hE]
    rfl
  have hdimA : dimH A ≤ 2 := (dimH_mono (subset_univ A)).trans_eq hu
  exact image_null_of_locally_cubic (A := A) (f := f) hdimA
    (locally_cubic_on_flat (A := A) hV hf (fun _ hx => hx))

private theorem curve_critical_image_null {S : Set ℝ} {k : ℝ → ℝ}
    (hk : ∀ t ∈ S, HasFDerivAt k (0 : ℝ →L[ℝ] ℝ) t) : volume (k '' S) = 0 :=
  addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) volume
    (fun t ht => (hk t ht).hasFDerivWithinAt) (fun _ _ => by simp)

set_option maxHeartbeats 400000 in
/-- A nonzero Hessian places nearby critical points on a smooth curve. -/
private theorem nonflat_local_image_null
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2) {V : Set E} (hV : IsOpen V) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) {x : E} (hx : x ∈ V)
    (hn : fderiv ℝ (fderiv ℝ f) x ≠ 0) :
    ∃ W ∈ 𝓝 x, volume (f '' {z ∈ W | fderiv ℝ f z = 0}) = 0 := by
  let D := fderiv ℝ f
  have hD : ContDiffOn ℝ ∞ D V := hf.fderiv_of_isOpen hV (by simp)
  obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ D x w ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext fun w => h w)
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ D x w v ≠ 0 := by
    by_contra! h
    exact hw (ContinuousLinearMap.ext h)
  let L := ContinuousLinearMap.apply ℝ ℝ v
  let g := L ∘ D
  let G := L.comp (fderiv ℝ D x)
  have hG : G.toLinearMap ≠ 0 := by
    intro h
    exact hv (by simpa [G, L] using LinearMap.congr_fun h w)
  have hg : ContDiffOn ℝ ∞ g V := L.contDiff.comp_contDiffOn hD
  have hg' : HasFDerivAt g G x :=
    L.hasFDerivAt.comp x (((hD x hx).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hreg : fderiv ℝ g x ≠ 0 := by
    rw [hg'.fderiv]
    intro h
    exact hG (congrArg ContinuousLinearMap.toLinearMap h)
  obtain ⟨P, hxP, hPV, _, hPi, hcoord⟩ := euclideanLevelChart hE hV hg hx hreg
  let l (t : ℝ) : ℝ × ℝ := (0, t)
  let k := f ∘ P.symm ∘ l
  let S := {t | l t ∈ P.target ∧ D (P.symm (l t)) = 0}
  have hk (t : ℝ) (ht : t ∈ S) : HasFDerivAt k (0 : ℝ →L[ℝ] ℝ) t := by
    have htV := hPV (P.map_target ht.1)
    have hI : DifferentiableAt ℝ P.symm (l t) :=
      ((hPi _ ht.1).contDiffAt (P.open_target.mem_nhds ht.1)).differentiableAt (by simp)
    have hL : DifferentiableAt ℝ l t := by
      dsimp [l]
      fun_prop
    have hF : HasFDerivAt f (0 : E →L[ℝ] ℝ) (P.symm (l t)) := by
      rw [← ht.2]
      exact (((hf _ htV).contDiffAt (hV.mem_nhds htV)).differentiableAt (by simp)).hasFDerivAt
    simpa only [ContinuousLinearMap.zero_comp] using
      hF.comp t ((hI.comp t hL).hasFDerivAt)
  refine ⟨P.source, P.open_source.mem_nhds hxP, measure_mono_null ?_ (curve_critical_image_null hk)⟩
  rintro _ ⟨y, ⟨hy, hy0⟩, rfl⟩
  let t := (P y).2
  have ht : l t = P y := by
    apply Prod.ext
    · change 0 = (P y).1
      rw [hcoord _ hy]
      simp [g, D, hy0]
    · rfl
  refine ⟨t, ?_, ?_⟩
  · change l t ∈ P.target ∧ D (P.symm (l t)) = 0
    rw [ht, P.left_inv hy]
    exact ⟨P.map_source hy, hy0⟩
  · change f (P.symm (l t)) = f y
    rw [ht, P.left_inv hy]

private theorem nonflat_image_null
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2) {V : Set E} (hV : IsOpen V) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) :
    volume (f '' {x ∈ V | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x ≠ 0}) = 0 := by
  let A := {x ∈ V | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x ≠ 0}
  have hn (x : E) (hx : x ∈ A) :=
    nonflat_local_image_null hE hV hf hx.1 hx.2.2
  choose! W hW hnull using hn
  obtain ⟨T, hTA, hT, hcover⟩ := countable_cover_nhdsWithin (s := A) (f := W)
    (fun x hx => mem_nhdsWithin_of_mem_nhds (hW x hx))
  apply measure_mono_null (t := ⋃ x ∈ T, f '' {z ∈ W x | fderiv ℝ f z = 0})
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hyW⟩ := mem_iUnion₂.mp (hcover hy)
    exact mem_iUnion₂.mpr ⟨x, hx, y, ⟨hyW, hy.2.1⟩, rfl⟩
  · exact (measure_biUnion_null_iff hT).mpr (fun x hx => hnull x (hTA hx))

private theorem sard2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2) {V : Set E} (hV : IsOpen V) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) : volume (f '' {x ∈ V | fderiv ℝ f x = 0}) = 0 := by
  classical
  have hu : {x ∈ V | fderiv ℝ f x = 0} =
      {x ∈ V | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0} ∪
      {x ∈ V | fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x ≠ 0} := by
    ext x
    constructor
    · rintro ⟨hx, hDx⟩
      by_cases h : fderiv ℝ (fderiv ℝ f) x = 0
      · exact Or.inl ⟨hx, hDx, h⟩
      · exact Or.inr ⟨hx, hDx, h⟩
    · rintro (⟨hx, hDx, _⟩ | ⟨hx, hDx, _⟩) <;> exact ⟨hx, hDx⟩
  rw [hu, image_union, measure_union_null_iff]
  exact ⟨flat_image_null hE hV hf, nonflat_image_null hE hV hf⟩

end OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro V f hV hf
  exact OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1.sard2 finrank_euclideanSpace_fin hV hf
