import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2

open Manifold Metric Set Filter Function
open scoped ContDiff Manifold Topology NNReal

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev SmoothEquiv :=
  Diffeomorph (𝓡 2) (𝓡 2) Plane Plane ∞

private theorem smallDisplacement (u : Plane → Plane) (hu : ContDiff ℝ ∞ u)
    (hbound : ∀ x, ‖fderiv ℝ u x‖ ≤ (1 / 2 : ℝ)) :
    ∃ d : SmoothEquiv, ∀ x, d x = x + u x := by
  let c : ℝ≥0 := 1 / 2
  have hlip : LipschitzWith c u :=
    lipschitzWith_of_nnnorm_fderiv_le (hu.differentiable (by simp))
      (fun x => by exact_mod_cast hbound x)
  let f (x : Plane) := x + u x
  have hf : ContDiff ℝ ∞ f := contDiff_id.add hu
  have ha : ApproximatesLinearOn f (ContinuousLinearMap.id ℝ Plane) univ c := by
    apply LipschitzOnWith.approximatesLinearOn
    rw [lipschitzOnWith_univ]
    simpa [f, Pi.sub_def] using hlip
  let E : Plane ≃ₜ Plane := ha.toHomeomorph (f' := ContinuousLinearEquiv.refl ℝ Plane) f
    (Or.inr (by norm_num [c, ContinuousLinearMap.nnnorm_id]))
  have hE (x : Plane) : E x = f x := rfl
  have hA (x : Plane) : ∃ B : Plane ≃L[ℝ] Plane,
      HasFDerivAt f (B : Plane →L[ℝ] Plane) x := by
    let A : Plane →L[ℝ] Plane := ContinuousLinearMap.id ℝ Plane + fderiv ℝ u x
    have hder : HasFDerivAt f A x :=
      (hasFDerivAt_id x).add ((hu.differentiable (by simp) x).hasFDerivAt)
    have hs : ‖-fderiv ℝ u x‖ < 1 := by
      rw [norm_neg]
      linarith [hbound x]
    let B := ContinuousLinearEquiv.ofUnit (Units.oneSub _ hs)
    have hB : (B : Plane →L[ℝ] Plane) = A := by
      change ((Units.oneSub _ hs : (Plane →L[ℝ] Plane)ˣ) : Plane →L[ℝ] Plane) = A
      rw [Units.val_oneSub, sub_neg_eq_add, ContinuousLinearMap.one_def]
    exact ⟨B, hB.symm ▸ hder⟩
  choose B hB using hA
  have hi : ContDiff ℝ ∞ E.symm := E.contDiff_symm hB hf
  exact ⟨⟨E.toEquiv, hf.contMDiff, hi.contMDiff⟩, hE⟩


private theorem diskStep (e : OpenPartialHomeomorph Plane Plane) (r R : ℝ)
    (hr : 0 < r) (hR : r < R) (hsub : closedBall 0 R ⊆ e.source)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    ∃ ε > 0, ∀ f : Plane → Plane, (∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ f x) →
      f 0 = e 0 →
      (∀ x ∈ closedBall 0 R, ‖fderiv ℝ f x - fderiv ℝ e x‖ ≤ ε) →
      ∃ d : SmoothEquiv, ∀ x ∈ closedBall 0 r, d (e x) = f x := by
  classical
  let B : ContDiffBump (0 : Plane) := ⟨r, R, hr, hR⟩
  let K := closedBall (0 : Plane) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hRpos : 0 < R := hr.trans hR
  have h0 : (0 : Plane) ∈ K := mem_closedBall_self hRpos.le
  let C := e '' K
  have hC : IsCompact C := hK.image_of_continuousOn (e.continuousOn.mono hsub)
  have hCt : C ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hsub hx)
  obtain ⟨a, ha⟩ := hK.exists_bound_of_continuousOn
    (((B.contDiff : ContDiff ℝ ∞ (B : Plane → ℝ)).continuous_fderiv (by simp)).continuousOn :
      ContinuousOn (fderiv ℝ (B : Plane → ℝ)) K)
  obtain ⟨b, hb⟩ := hC.exists_bound_of_continuousOn
    ((hi.continuousOn_fderiv_of_isOpen e.open_target (by simp)).mono hCt)
  let A := max a 0
  let D := max b 1
  let ε := (1 / 2 : ℝ) / ((1 + A * R) * D)
  have hA : 0 ≤ A := le_max_right _ _
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  have hden : 0 < (1 + A * R) * D := by positivity
  refine ⟨ε, div_pos (by norm_num) hden, ?_⟩
  intro f hf hz hclose
  let v (x : Plane) := f x - e x
  have hv (x : Plane) (hx : x ∈ K) : ContDiffAt ℝ ∞ v x :=
    (hf x hx).sub ((he x (hsub hx)).contDiffAt (e.open_source.mem_nhds (hsub hx)))
  have hd (x : Plane) (hx : x ∈ K) : ‖fderiv ℝ v x‖ ≤ ε := by
    rw [show fderiv ℝ v x = fderiv ℝ f x - fderiv ℝ e x from
      fderiv_sub ((hf x hx).differentiableAt (by simp))
        (((he x (hsub hx)).contDiffAt (e.open_source.mem_nhds (hsub hx))).differentiableAt
          (by simp))]
    exact hclose x hx
  have hvbound (x : Plane) (hx : x ∈ K) : ‖v x‖ ≤ ε * R := by
    have h := (convex_closedBall (0 : Plane) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hv z hz).differentiableAt (by simp)) hd h0 hx
    have hnorm : ‖x‖ ≤ R := by simpa using mem_closedBall_iff_norm.mp hx
    have hz' : v 0 = 0 := sub_eq_zero.mpr hz
    rw [hz', sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hnorm (div_pos (by norm_num) hden).le)
  let w (x : Plane) := B x • v x
  have hw (x : Plane) (hx : x ∈ K) : ContDiffAt ℝ ∞ w x := B.contDiffAt.smul (hv x hx)
  let u (y : Plane) := if y ∈ e.target then w (e.symm y) else 0
  have hue (y : Plane) (hy : y ∈ e.target) : u =ᶠ[𝓝 y] w ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    simp [u, hz]
  have huz (y : Plane) (hy : y ∉ C) : u =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hy] with z hz
    by_cases hzt : z ∈ e.target
    · have hx : e.symm z ∉ K := fun hx => hz ⟨_, hx, e.right_inv hzt⟩
      have hbz : B (e.symm z) = 0 := B.zero_of_le_dist (le_of_lt (not_le.mp hx))
      simp [u, hzt, w, hbz]
    · simp [u, hzt]
  have hun : ContDiff ℝ ∞ u := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ C
    · have ht := hCt hy
      have hx : e.symm y ∈ K := by
        obtain ⟨x, hx, rfl⟩ := hy
        rwa [e.left_inv (hsub hx)]
      exact ((hw _ hx).comp y
        ((hi y ht).contDiffAt (e.open_target.mem_nhds ht))).congr_of_eventuallyEq (hue y ht)
    · exact contDiffAt_const.congr_of_eventuallyEq (huz y hy)
  have hub (y : Plane) : ‖fderiv ℝ u y‖ ≤ (1 / 2 : ℝ) := by
    by_cases hy : y ∈ C
    · have ht := hCt hy
      have hx : e.symm y ∈ K := by
        obtain ⟨x, hx, rfl⟩ := hy
        rwa [e.left_inv (hsub hx)]
      let x := e.symm y
      have hwd : HasFDerivAt w (B x • fderiv ℝ v x +
          (fderiv ℝ (B : Plane → ℝ) x).smulRight (v x)) x :=
        (((B.contDiff : ContDiff ℝ ∞ (B : Plane → ℝ)).differentiable
          (by simp) x).hasFDerivAt).smul
          ((hv x hx).differentiableAt (by simp)).hasFDerivAt
      have hid := (((hi y ht).contDiffAt
        (e.open_target.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
      rw [((hwd.comp y hid).congr_of_eventuallyEq (hue y ht)).fderiv]
      have hA' := (ha x hx).trans (le_max_left a 0)
      have hD' := (hb y hy).trans (le_max_left b 1)
      have hbn : ‖B x‖ ≤ 1 := by rw [Real.norm_of_nonneg B.nonneg]; exact B.le_one
      calc
        _ ≤ (‖B x‖ * ‖fderiv ℝ v x‖ +
            ‖fderiv ℝ (B : Plane → ℝ) x‖ * ‖v x‖) * ‖fderiv ℝ e.symm y‖ := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          exact (norm_add_le _ _).trans (by
            rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply])
        _ ≤ (1 * ε + A * (ε * R)) * D := by
          apply mul_le_mul _ hD' (norm_nonneg _) (by positivity)
          exact add_le_add (mul_le_mul hbn (hd x hx) (norm_nonneg _) zero_le_one)
            (mul_le_mul hA' (hvbound x hx) (norm_nonneg _) hA)
        _ = (1 / 2 : ℝ) := by
          dsimp [ε]
          field_simp [hden.ne']
    · rw [((hasFDerivAt_const (0 : Plane) y).congr_of_eventuallyEq (huz y hy)).fderiv]
      simp
  obtain ⟨d, hed⟩ := smallDisplacement u hun hub
  refine ⟨d, fun x hx => ?_⟩
  have hxK := closedBall_subset_closedBall hR.le hx
  have hxs := hsub hxK
  rw [hed]
  change e x + (if e x ∈ e.target then w (e.symm (e x)) else 0) = f x
  rw [if_pos (e.map_source hxs), e.left_inv hxs]
  have hB : B x = 1 := B.one_of_mem_closedBall hx
  simp [w, v, hB]

private structure SmoothChart where
  map : OpenPartialHomeomorph Plane Plane
  smooth : ContDiffOn ℝ ∞ map map.source
  smooth_inv : ContDiffOn ℝ ∞ map.symm map.target

private def SmoothChart.trans (e b : SmoothChart) : SmoothChart :=
  ⟨e.map.trans b.map,
    b.smooth.comp (e.smooth.mono fun _ hx => hx.1) fun _ hx => hx.2,
    e.smooth_inv.comp (b.smooth_inv.mono fun _ hx => hx.1) fun _ hx => hx.2⟩

private def SmoothChart.ofDiffeo (e : SmoothEquiv) : SmoothChart :=
  ⟨e.toHomeomorph.toOpenPartialHomeomorph,
    e.contMDiff.contDiff.contDiffOn, e.symm.contMDiff.contDiff.contDiffOn⟩

private def translate (a : Plane) : SmoothEquiv :=
  ⟨(Homeomorph.addRight a).toEquiv,
    (contDiff_id.add contDiff_const).contMDiff,
    (contDiff_id.sub contDiff_const).contMDiff⟩

private def scale (t : ℝ) (ht : t ≠ 0) : SmoothEquiv :=
  (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := Plane) (Units.mk0 t ht)).toDiffeomorph

private theorem scale_apply (t : ℝ) (ht : t ≠ 0) (x : Plane) :
    scale t ht x = t • x := rfl

private theorem chartDerivative (e : SmoothChart) {x : Plane} (hx : x ∈ e.map.source) :
    ∃ L : Plane ≃L[ℝ] Plane, (L : Plane →L[ℝ] Plane) = fderiv ℝ e.map x := by
  have hd := ((e.smooth x hx).contDiffAt (e.map.open_source.mem_nhds hx)).differentiableAt
    (by simp)
  have ht := e.map.map_source hx
  have hi := ((e.smooth_inv _ ht).contDiffAt
    (e.map.open_target.mem_nhds ht)).differentiableAt (by simp)
  have he : e.map.symm ∘ e.map =ᶠ[𝓝 x] (id : Plane → Plane) := by
    filter_upwards [e.map.open_source.mem_nhds hx] with y hy
    exact e.map.left_inv hy
  have hcomp : (fderiv ℝ e.map.symm (e.map x)).comp (fderiv ℝ e.map x) =
      ContinuousLinearMap.id ℝ Plane :=
    ((hi.hasFDerivAt.comp x hd.hasFDerivAt).congr_of_eventuallyEq he.symm).unique
      (hasFDerivAt_id x)
  have hj : Injective (fderiv ℝ e.map x) :=
    (show LeftInverse (fderiv ℝ e.map.symm (e.map x)) (fderiv ℝ e.map x)
      from fun y => DFunLike.congr_fun hcomp y).injective
  exact ⟨ContinuousLinearEquiv.ofBijective _
    (LinearMap.ker_eq_bot.mpr hj) (LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp hj)), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

private theorem scale_mem_disk {R t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {x : Plane} (hx : x ∈ closedBall (0 : Plane) R) : t • x ∈ closedBall (0 : Plane) R := by
  rw [mem_closedBall_iff_norm, sub_zero, norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans
    (by simpa using mem_closedBall_iff_norm.mp hx)

private def rescaled (e : SmoothChart) (t : ℝ) (ht : t ≠ 0) : SmoothChart :=
  ((SmoothChart.ofDiffeo (scale t ht)).trans e).trans
    ((SmoothChart.ofDiffeo (translate (-e.map 0))).trans
      (SmoothChart.ofDiffeo (scale t⁻¹ (inv_ne_zero ht))))

private theorem rescaled_apply (e : SmoothChart) (t : ℝ) (ht : t ≠ 0) (x : Plane) :
    (rescaled e t ht).map x = t⁻¹ • (e.map (t • x) - e.map 0) := by
  change scale t⁻¹ (inv_ne_zero ht) (e.map (scale t ht x) + -e.map 0) = _
  rw [scale_apply, scale_apply, sub_eq_add_neg]

private theorem rescaled_source (e : SmoothChart) (t : ℝ) (ht : t ≠ 0) {x : Plane}
    (hx : t • x ∈ e.map.source) : x ∈ (rescaled e t ht).map.source :=
  ⟨⟨trivial, hx⟩, ⟨trivial, trivial⟩⟩

private theorem rescaled_deriv (e : SmoothChart) (t : ℝ) (ht : t ≠ 0) {x : Plane}
    (hx : t • x ∈ e.map.source) :
    fderiv ℝ (rescaled e t ht).map x = fderiv ℝ e.map (t • x) := by
  have he := ((e.smooth _ hx).contDiffAt
    (e.map.open_source.mem_nhds hx)).differentiableAt (by simp)
  have H : HasFDerivAt (fun y : Plane => t • y) (t • ContinuousLinearMap.id ℝ Plane) x :=
    (hasFDerivAt_id x).const_smul t
  have h := (((he.hasFDerivAt.comp x H).sub_const (e.map 0)).const_smul t⁻¹)
  have hLinear : t⁻¹ • ((fderiv ℝ e.map (t • x)).comp (t • ContinuousLinearMap.id ℝ Plane)) =
      fderiv ℝ e.map (t • x) := by
    ext y
    simp [smul_smul, ht]
  rw [hLinear] at h
  have hEq : (rescaled e t ht).map = fun y : Plane => t⁻¹ • (e.map (t • y) - e.map 0) :=
    funext (rescaled_apply e t ht)
  rw [hEq]
  exact h.fderiv

private theorem extendDisk (e : SmoothChart) (r : ℝ) (hr : 0 < r)
    (hsub : closedBall 0 r ⊆ e.map.source) :
    ∃ d : SmoothEquiv, EqOn d e.map (closedBall 0 r) := by
  classical
  obtain ⟨ρ, hρ, hρsub⟩ := (isCompact_closedBall (0 : Plane) r)
    |>.exists_thickening_subset_open e.map.open_source hsub
  rw [thickening_closedBall hρ hr.le] at hρsub
  let R := r + ρ / 2
  have hrR : r < R := by dsimp [R]; linarith
  let K := closedBall (0 : Plane) R
  have hKR : K ⊆ e.map.source :=
    (closedBall_subset_ball (show R < ρ + r by dsimp [R]; linarith)).trans hρsub
  have h0 : (0 : Plane) ∈ K := mem_closedBall_self (hr.trans hrR).le
  obtain ⟨L, hL⟩ := chartDerivative e (hKR h0)
  let q (t : unitInterval) : SmoothChart :=
    if ht : (t : ℝ) = 0 then SmoothChart.ofDiffeo L.toDiffeomorph
    else rescaled e t ht
  have hsrc (t : unitInterval) : K ⊆ (q t).map.source := by
    intro x hx
    by_cases ht : (t : ℝ) = 0
    · rw [show q t = SmoothChart.ofDiffeo L.toDiffeomorph from dif_pos ht]
      trivial
    · rw [show q t = rescaled e t ht from dif_neg ht]
      exact rescaled_source e t ht (hKR (scale_mem_disk t.property hx))
  have hvalue (t : unitInterval) : (q t).map 0 = 0 := by
    by_cases ht : (t : ℝ) = 0
    · rw [show q t = SmoothChart.ofDiffeo L.toDiffeomorph from dif_pos ht]
      exact L.map_zero
    · rw [show q t = rescaled e t ht from dif_neg ht, rescaled_apply]
      simp
  have hder (t : unitInterval) (x : Plane) (hx : x ∈ K) :
      fderiv ℝ (q t).map x = fderiv ℝ e.map ((t : ℝ) • x) := by
    by_cases ht : (t : ℝ) = 0
    · rw [show q t = SmoothChart.ofDiffeo L.toDiffeomorph from dif_pos ht, ht, zero_smul]
      exact (L.hasFDerivAt (x := x)).fderiv.trans hL
    · rw [show q t = rescaled e t ht from dif_neg ht]
      exact rescaled_deriv e t ht (hKR (scale_mem_disk t.property hx))
  let df (p : unitInterval × Plane) := fderiv ℝ e.map ((p.1 : ℝ) • p.2)
  have hdf : UniformContinuousOn df (univ ×ˢ K) := by
    apply (isCompact_univ.prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous
    apply (e.smooth.continuousOn_fderiv_of_isOpen e.map.open_source (by simp)).comp
    · fun_prop
    · intro p hp
      exact hKR (scale_mem_disk p.1.property hp.2)
  let U : Set unitInterval := {t | ∃ d : SmoothEquiv, EqOn d (q t).map (closedBall 0 r)}
  have hlocal (t : unitInterval) : ∃ δ > 0, ∀ s : unitInterval,
      dist s t < δ → (s ∈ U ↔ t ∈ U) := by
    obtain ⟨ε, hε, hp⟩ := diskStep (q t).map r R hr hrR (hsrc t) (q t).smooth (q t).smooth_inv
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hdf ε hε
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have hdiff (x : Plane) (hx : x ∈ K) :
        ‖fderiv ℝ (q s).map x - fderiv ℝ (q t).map x‖ ≤ ε := by
      rw [hder s x hx, hder t x hx, ← dist_eq_norm]
      exact (hclose (s, x) ⟨trivial, hx⟩ (t, x) ⟨trivial, hx⟩
        (by simpa [Prod.dist_eq, max_lt_iff, hδ] using hs)).le
    obtain ⟨d, hd⟩ := hp (q s).map (fun x hx =>
      ((q s).smooth x (hsrc s hx)).contDiffAt ((q s).map.open_source.mem_nhds (hsrc s hx)))
      ((hvalue s).trans (hvalue t).symm) hdiff
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a.trans d.symm, fun x hx => by
        change d.symm (a x) = (q t).map x
        rw [ha hx, ← hd x hx, d.symm_apply_apply]⟩
    · rintro ⟨a, ha⟩
      exact ⟨a.trans d, fun x hx => by
        change d (a x) = (q s).map x
        rw [ha hx, hd x hx]⟩
  have hU : IsClopen U := by
    constructor
    · apply isOpen_compl_iff.mp
      rw [Metric.isOpen_iff]
      intro t ht
      obtain ⟨δ, hδ, h⟩ := hlocal t
      exact ⟨δ, hδ, fun s hs hU => ht ((h s hs).mp hU)⟩
    · rw [Metric.isOpen_iff]
      intro t ht
      obtain ⟨δ, hδ, h⟩ := hlocal t
      exact ⟨δ, hδ, fun s hs => (h s hs).mpr ht⟩
  let t₀ : unitInterval := ⟨0, by simp⟩
  let t₁ : unitInterval := ⟨1, by simp⟩
  have ht₀ : t₀ ∈ U := by
    refine ⟨L.toDiffeomorph, fun x _ => ?_⟩
    rw [show q t₀ = SmoothChart.ofDiffeo L.toDiffeomorph from dif_pos rfl]
    rfl
  have ht₁ : t₁ ∈ U := (hU.eq_univ ⟨t₀, ht₀⟩).symm ▸ mem_univ t₁
  obtain ⟨a, ha⟩ := ht₁
  refine ⟨a.trans (translate (e.map 0)), fun x hx => ?_⟩
  change a x + e.map 0 = e.map x
  rw [ha hx, show q t₁ = rescaled e 1 one_ne_zero from dif_neg one_ne_zero, rescaled_apply]
  simp

end
end OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro e r hr hsub he hi
  exact OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2.extendDisk ⟨e, he.contDiffOn, hi.contDiffOn⟩ r hr hsub
