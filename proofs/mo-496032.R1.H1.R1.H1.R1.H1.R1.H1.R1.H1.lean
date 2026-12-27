import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped ContDiff Manifold Topology
open Filter Metric OMA.S_mo_496032 Set
open OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

private def affineSegment {S : Type} (f g : S → E3) (t : ℝ) (x : S) : E3 :=
  f x + t • (g x - f x)

private noncomputable def reject (A : E2 →L[ℝ] E3) (v : E3) : E3 :=
  v - A.toLinearMap.range.starProjection v

private theorem reject_chart (A : E2 →L[ℝ] E3) (hA : Function.Injective A) (v : E3) :
    reject A v = v - A (Ring.inverse (A.adjoint.comp A) (A.adjoint v)) := by
  let G := A.adjoint.comp A
  have hG : IsUnit G := ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨A.adjoint_comp_self_injective_iff.mpr hA,
      (LinearMap.injective_iff_surjective (f := G.toLinearMap)).mp
        (A.adjoint_comp_self_injective_iff.mpr hA)⟩
  let x := Ring.inverse G (A.adjoint v)
  have hx : G x = A.adjoint v := by
    have hmul := Ring.mul_inverse_cancel G hG
    exact congrArg (fun B : E2 →L[ℝ] E2 => B (A.adjoint v)) hmul
  have hp : A.toLinearMap.range.starProjection v = A x := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨x, rfl⟩ ?_
    rintro y ⟨z, rfl⟩
    rw [inner_sub_left]
    change inner ℝ v (A z) - inner ℝ (A x) (A z) = 0
    rw [← A.adjoint_inner_left z v, ← A.adjoint_inner_left z (A x)]
    change inner ℝ (A.adjoint v) z - inner ℝ (G x) z = 0
    rw [hx, sub_self]
  simp only [reject, hp, x, G]

private theorem continuousAt_reject {p : (E2 →L[ℝ] E3) × E3}
    (hp : Function.Injective p.1) : ContinuousAt (fun q : (E2 →L[ℝ] E3) × E3 =>
      reject q.1 q.2) p := by
  let A (q : (E2 →L[ℝ] E3) × E3) := q.1
  let v (q : (E2 →L[ℝ] E3) × E3) := q.2
  let G (q : (E2 →L[ℝ] E3) × E3) := (A q).adjoint.comp (A q)
  have hadj : Continuous (fun q => (A q).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp continuous_fst
  have hG : Continuous G := hadj.clm_comp continuous_fst
  have hu : IsUnit (G p) := ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨(A p).adjoint_comp_self_injective_iff.mpr hp,
      (LinearMap.injective_iff_surjective (f := (G p).toLinearMap)).mp
        ((A p).adjoint_comp_self_injective_iff.mpr hp)⟩
  obtain ⟨unit, hunit⟩ := hu
  have hi : ContinuousAt (fun q => Ring.inverse (G q)) p := by
    have h := NormedRing.inverse_continuousAt unit
    rw [hunit] at h
    exact h.comp hG.continuousAt
  have hc : ContinuousAt
      (fun q => v q - A q (Ring.inverse (G q) ((A q).adjoint (v q)))) p :=
    continuous_snd.continuousAt.sub (continuous_fst.continuousAt.clm_apply
      (hi.clm_apply (hadj.continuousAt.clm_apply continuous_snd.continuousAt)))
  apply hc.congr_of_eventuallyEq
  have hnear := continuous_fst.continuousAt.tendsto
    (ContinuousLinearMap.isOpen_injective.mem_nhds hp)
  exact Filter.Eventually.mono hnear fun q hq => reject_chart q.1 hq q.2

private theorem chart_fderiv_range {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓘(ℝ, E2)) ∞ S] {f : S → E3}
    (hf : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ f)
    {x y : S} (hy : y ∈ (chartAt E2 x).source) :
    let c := chartAt E2 x
    (fderiv ℝ (fun w => f (c.symm w)) (c y)).toLinearMap.range =
      (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f y).toLinearMap.range ∧
    (Function.Injective (fderiv ℝ (fun w => f (c.symm w)) (c y)) ↔
      Function.Injective (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f y)) := by
  dsimp only
  let c := chartAt E2 x
  let I := 𝓘(ℝ, E2)
  let J := 𝓘(ℝ, E3)
  have hs : ContMDiffOn I I ∞ c.symm c.target := contMDiffOn_chart_symm
  have hc : ContMDiffOn I I ∞ c c.source := contMDiffOn_chart
  have hs' := (hs.contMDiffAt (c.open_target.mem_nhds (c.map_source hy))).mdifferentiableAt (by simp)
  have hc' := (hc.contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  let P := mfderiv I I c y
  let Q := mfderiv I I c.symm (c y)
  have hleft : Q.comp P = ContinuousLinearMap.id ℝ E2 := by
    have hcomp := mfderiv_comp y hs' hc'
    have hid : (c.symm : E2 → S) ∘ c =ᶠ[𝓝 y] id :=
      Filter.Eventually.mono (c.open_source.mem_nhds hy) fun _ hw => c.left_inv hw
    rw [hid.mfderiv_eq, mfderiv_id] at hcomp
    exact hcomp.symm
  have hright : P.comp Q = ContinuousLinearMap.id ℝ E2 := by
    have hc'' : MDifferentiableAt I I c (c.symm (c y)) := by
      rw [c.left_inv hy]
      exact hc'
    have hcomp := mfderiv_comp (c y) hc'' hs'
    have hid : (c : S → E2) ∘ c.symm =ᶠ[𝓝 (c y)] id :=
      Filter.Eventually.mono (c.open_target.mem_nhds (c.map_source hy)) fun _ hw => c.right_inv hw
    rw [hid.mfderiv_eq, mfderiv_id, c.left_inv hy] at hcomp
    exact hcomp.symm
  have hQinj : Function.Injective Q := by
    intro a b hab
    have ha := congrArg (fun R : E2 →L[ℝ] E2 => R a) hright
    have hb := congrArg (fun R : E2 →L[ℝ] E2 => R b) hright
    change P (Q a) = a at ha
    change P (Q b) = b at hb
    rw [hab] at ha
    exact ha.symm.trans hb
  have hQsurj : Function.Surjective Q := fun b =>
    ⟨P b, congrArg (fun R : E2 →L[ℝ] E2 => R b) hleft⟩
  have hf' : MDifferentiableAt I J f (c.symm (c y)) :=
    hf.contMDiffAt.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (c y) hf' hs'
  rw [mfderiv_eq_fderiv, c.left_inv hy] at hcomp
  change fderiv ℝ (fun w => f (c.symm w)) (c y) =
    (mfderiv I J f y).comp Q at hcomp
  change (fderiv ℝ (fun w => f (c.symm w)) (c y)).toLinearMap.range =
    (mfderiv I J f y).toLinearMap.range ∧ _
  rw [hcomp]
  constructor
  · ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨Q z, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨a, rfl⟩ := hQsurj z
      exact ⟨a, rfl⟩
  · constructor
    · intro hinj a b hab
      obtain ⟨a', rfl⟩ := hQsurj a
      obtain ⟨b', rfl⟩ := hQsurj b
      exact congrArg Q (hinj hab)
    · exact fun hinj => hinj.comp hQinj

set_option maxHeartbeats 2400000 in
private theorem local_inj {T : Type*} [TopologicalSpace T] (K : T → E2 → E3)
    (a : T) (z : E2) (U : Set E2) (hU : IsOpen U) (hz : z ∈ U)
    (hd : ∀ u y, y ∈ U → DifferentiableAt ℝ (K u) y)
    (hc : ContinuousAt (fun p : T × E2 => fderiv ℝ (K p.1) p.2) (a, z))
    (hinj : Function.Injective (fderiv ℝ (K a) z)) :
    ∃ V ∈ 𝓝 a, ∃ r > 0, ball z r ⊆ U ∧
      ∀ u ∈ V, InjOn (K u) (ball z r) := by
  let A := fderiv ℝ (K a) z
  have hinj' : Function.Injective A.toLinearMap := hinj
  obtain ⟨C, hC, hanti⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hinj'
  have hC' : 0 < (C : ℝ) := by exact_mod_cast hC
  let m := (C : ℝ)⁻¹
  have hm : 0 < m := inv_pos.mpr hC'
  have hlow (v w : E2) : m * ‖v - w‖ ≤ ‖A v - A w‖ := by
    have h := hanti.le_mul_dist v w
    change dist v w ≤ (C : ℝ) * dist (A v) (A w) at h
    rw [dist_eq_norm, dist_eq_norm] at h
    have h' := (div_le_iff₀ hC').2 (by simpa only [mul_comm (C : ℝ)] using h)
    simpa only [m, div_eq_inv_mul] using h'
  have hnear : ∀ᶠ p : T × E2 in 𝓝 (a,z),
      p.2 ∈ U ∧ ‖fderiv ℝ (K p.1) p.2 - A‖ ≤ m / 2 := by
    have hcn := (hc.sub (continuousAt_const (y := A))).norm
    have hev := hcn.eventually_lt continuousAt_const
      (show ‖fderiv ℝ (K a) z - A‖ < m / 2 by simpa [A] using half_pos hm)
    filter_upwards [prod_mem_nhds (univ_mem : (univ : Set T) ∈ 𝓝 a) (hU.mem_nhds hz), hev]
      with p hp he
    exact ⟨hp.2, he.le⟩
  obtain ⟨V, hV, W, hW, hnear⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
  have hsubset : ball z r ⊆ U := by
    intro y hy
    have hy' : (a,y) ∈ V ×ˢ W := ⟨mem_of_mem_nhds hV, hrW hy⟩
    exact (hnear hy').1
  refine ⟨V, hV, r, hr, hsubset, ?_⟩
  intro u hu v hv w hw heq
  have hmean := (convex_ball z r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (𝕜 := ℝ) (f := fun y => K u y - A y) (f' := fun y => fderiv ℝ (K u) y - A)
    (fun y hy => by
      have hmem : (u,y) ∈ V ×ˢ W := ⟨hu, hrW hy⟩
      have hdy := (hd u y (hnear hmem).1).hasFDerivAt
      exact (hdy.sub A.hasFDerivAt).hasFDerivWithinAt)
    (fun y hy => (hnear (show (u,y) ∈ V ×ˢ W from ⟨hu, hrW hy⟩)).2) hw hv
  have hdiff : (K u v - A v) - (K u w - A w) = A w - A v := by rw [heq]; abel
  rw [hdiff, norm_sub_rev (A w) (A v)] at hmean
  by_contra hne
  have hp : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (not_lt_of_ge ((hlow v w).trans hmean)) (mul_lt_mul_of_pos_right (half_lt_self hm) hp)

set_option maxHeartbeats 4500000 in
theorem nearby_safe : H1 := by
  intro S _ _ _ _ _ _ _ F safe hc t
  rcases safe with ⟨hs, himm, ν, hν, horth, hsafe⟩
  let T := unitInterval × unitInterval
  let W (p : T) : S → E3 := affineSegment (F t) (F p.1) p.2
  let V (x : S) := ν t x
  have smoothW (p : T) : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ (W p) := by
    have ht : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, ℝ)) ∞ (fun _ : S => (p.2 : ℝ)) :=
      contMDiff_const
    exact (himm t t.property).1.add
      (ht.smul ((himm p.1 p.1.property).1.sub (himm t t.property).1))
  have hV : Continuous V := by
    rw [← continuousOn_univ]
    exact hν.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨t.property, hx⟩)
  have hF : Continuous (fun p : unitInterval × S => F p.1 p.2) := by
    rw [← continuousOn_univ]
    exact hs.continuousOn.comp
      (continuous_subtype_val.prodMap continuous_id).continuousOn
      (fun p _ => ⟨p.1.property, mem_univ _⟩)
  have hW : Continuous (fun p : T × S => W p.1 p.2) := by
    let F₀ (p : T × S) := F t p.2
    let F₁ (p : T × S) := F p.1.1 p.2
    have h₀ : Continuous F₀ := (himm t t.property).1.continuous.comp continuous_snd
    have h₁ : Continuous F₁ := hF.comp (continuous_fst.fst.prodMk continuous_snd)
    exact h₀.add ((continuous_subtype_val.comp continuous_fst.snd).smul (h₁.sub h₀))
  have hWbase (s : unitInterval) : W (t,s) = F t := by
    funext x
    simp [W, affineSegment]
  let M (p : T × S) : E2 →L[ℝ] E3 := mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (W p.1) p.2
  have baseM (s : unitInterval) (x : S) :
      M ((t,s),x) = mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F t) x := by
    let D (f : S → E3) : E2 →L[ℝ] E3 := mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x
    exact congrArg D (hWbase s)
  let R (p : T × S) := reject (M p) (V p.2)
  let N (p : T × S) := ‖R p‖⁻¹ • R p
  have hRbase (s : unitInterval) (x : S) : R ((t,s),x) = V x := by
    have he : (M ((t,s),x)).toLinearMap.range.starProjection (V x) = 0 := by
      apply (Submodule.starProjection_apply_eq_zero_iff _).mpr
      rw [Submodule.mem_orthogonal']
      rintro _ ⟨w, rfl⟩
      change inner ℝ (V x) (M ((t,s),x) w) = 0
      rw [baseM]
      exact (horth t t.property x).2 w
    simp only [R, reject, he, sub_zero]
  have hNbase (s : unitInterval) (x : S) : N ((t,s),x) = V x := by
    simp [N, hRbase, V, (horth t t.property x).1]
  have chartJet (x : S) :
      let c := chartAt E2 x
      ContinuousOn (fun p : T × E2 => fderiv ℝ (fun y => W p.1 (c.symm y)) p.2)
        (univ ×ˢ c.target) := by
    let c := chartAt E2 x
    let B (u : ℝ) (y : E2) := F u (c.symm y)
    have hB := hc x
    change ContinuousOn (fun p : ℝ × E2 => fderiv ℝ (B p.1) p.2) (Icc 0 1 ×ˢ c.target) at hB
    have h₀ : ContinuousOn (fun p : T × E2 => fderiv ℝ (B t) p.2) (univ ×ˢ c.target) :=
      hB.comp (continuous_const.prodMk continuous_snd).continuousOn
        (fun _ h => ⟨t.property, h.2⟩)
    have h₁ : ContinuousOn (fun p : T × E2 => fderiv ℝ (B p.1.1) p.2) (univ ×ˢ c.target) :=
      hB.comp ((continuous_subtype_val.comp continuous_fst.fst).prodMk continuous_snd).continuousOn
        (fun p h => ⟨p.1.1.property, h.2⟩)
    have hd (u : unitInterval) (y : E2) (hy : y ∈ c.target) :
        DifferentiableAt ℝ (B u) y := by
      have hc' : ContMDiffOn (𝓘(ℝ, E2)) (𝓘(ℝ, E2)) ∞ c.symm c.target :=
        contMDiffOn_chart_symm
      have hs' := (himm u u.property).1.contMDiffAt.comp y
        (hc'.contMDiffAt (c.open_target.mem_nhds hy))
      exact hs'.contDiffAt.differentiableAt (by simp)
    apply (h₀.add ((continuous_subtype_val.comp continuous_fst.snd).continuousOn.smul
      (h₁.sub h₀))).congr
    intro p hp
    change fderiv ℝ (fun y => B t y + (p.1.2 : ℝ) • (B p.1.1 y - B t y)) p.2 = _
    have ht := (hd t _ hp.2).hasFDerivAt
    have hu := (hd p.1.1 _ hp.2).hasFDerivAt
    exact (ht.add ((hu.sub ht).const_smul (p.1.2 : ℝ))).fderiv
  have chartPoint (x : S) :
      let c := chartAt E2 x
      ContinuousOn (fun p : T × S => fderiv ℝ (fun y => W p.1 (c.symm y)) (c p.2))
        (univ ×ˢ c.source) := by
    let c := chartAt E2 x
    have hmap : ContinuousOn (fun p : T × S => (p.1, c p.2)) (univ ×ˢ c.source) :=
      continuous_fst.continuousOn.prodMk (c.continuousOn.comp continuous_snd.continuousOn
        (fun _ h => h.2))
    exact (chartJet x).comp hmap (fun p hp => ⟨mem_univ _, c.map_source hp.2⟩)
  have rankNear (p : T × S) (hp : Function.Injective (M p)) :
      ∀ᶠ q in 𝓝 p, Function.Injective (M q) := by
    let c := chartAt E2 p.2
    have ho : (univ : Set T) ×ˢ c.source ∈ 𝓝 p :=
      (isOpen_univ.prod c.open_source).mem_nhds ⟨mem_univ _, mem_chart_source E2 p.2⟩
    have hcont := (chartPoint p.2).continuousAt ho
    have hb := (chart_fderiv_range (smoothW p.1) (mem_chart_source E2 p.2)).2.mpr hp
    filter_upwards [ho, hcont.tendsto (ContinuousLinearMap.isOpen_injective.mem_nhds hb)] with q hq hqi
    exact (chart_fderiv_range (smoothW q.1) hq.2).2.mp hqi
  have continuousR (p : T × S) (hp : Function.Injective (M p)) : ContinuousAt R p := by
    let c := chartAt E2 p.2
    have ho : (univ : Set T) ×ˢ c.source ∈ 𝓝 p :=
      (isOpen_univ.prod c.open_source).mem_nhds ⟨mem_univ _, mem_chart_source E2 p.2⟩
    have hj := (chartPoint p.2).continuousAt ho
    have hi := (chart_fderiv_range (smoothW p.1) (mem_chart_source E2 p.2)).2.mpr hp
    refine ((continuousAt_reject hi).comp (hj.prodMk (hV.comp continuous_snd).continuousAt)).congr_of_eventuallyEq ?_
    filter_upwards [ho] with q hq
    have he := (chart_fderiv_range (smoothW q.1) hq.2).1
    change _ - (M q).toLinearMap.range.starProjection (V q.2) =
      _ - (fderiv ℝ (fun y => W q.1 (c.symm y)) (c q.2)).toLinearMap.range.starProjection (V q.2)
    exact congrArg (fun U : Submodule ℝ E3 => V q.2 - U.starProjection (V q.2)) he.symm
  have continuousN (p : T × S) (hp : Function.Injective (M p)) (hne : R p ≠ 0) :
      ContinuousAt N p :=
    (((continuousR p hp).norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul (continuousR p hp))
  have baseRank (s : unitInterval) (x : S) : Function.Injective (M ((t,s),x)) := by
    rw [baseM]
    exact (himm t t.property).2 x
  have baseR (s : unitInterval) (x : S) : R ((t,s),x) ≠ 0 := by
    rw [hRbase]
    exact norm_ne_zero_iff.mp (by simp [V, (horth t t.property x).1])
  let P := unitInterval × (unitInterval × S)
  let regroup (p : P) : T × S := ((p.1,p.2.1),p.2.2)
  have hregroup : Continuous regroup :=
    (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have hnear : ∀ᶠ u : unitInterval in 𝓝 t, ∀ p ∈ (univ : Set (unitInterval × S)),
      Function.Injective (M ((u,p.1),p.2)) ∧ R ((u,p.1),p.2) ≠ 0 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    rintro ⟨s,x⟩ _
    have hr : ContinuousAt regroup (t,(s,x)) := hregroup.continuousAt
    have hrank := hr.tendsto.eventually (rankNear ((t,s),x) (baseRank s x))
    have hnon := ((continuousR ((t,s),x) (baseRank s x)).comp (f := regroup) (x := (t,(s,x))) hr).eventually_ne (baseR s x)
    exact hrank.and hnon
  have nearDiag (s : unitInterval) (x : S) :
      ∀ᶠ p : T × (S × S) in 𝓝 ((t,s),x,x),
      W p.1 p.2.1 = W p.1 p.2.2 → p.2.1 = p.2.2 := by
    let c := chartAt E2 x
    have hx : x ∈ c.source := mem_chart_source E2 x
    have hz : c x ∈ c.target := c.map_source hx
    let K (p : T) (y : E2) := W p (c.symm y)
    have hd (u y) (hy : y ∈ c.target) : DifferentiableAt ℝ (K u) y := by
      have hcs : ContMDiffOn (𝓘(ℝ,E2)) (𝓘(ℝ,E2)) ∞ c.symm c.target :=
        contMDiffOn_chart_symm
      exact ((smoothW u).contMDiffAt.comp y
        (hcs.contMDiffAt (c.open_target.mem_nhds hy))).contDiffAt.differentiableAt (by simp)
    have hc' := (chartJet x).continuousAt
      ((isOpen_univ.prod c.open_target).mem_nhds (show ((t,s),c x) ∈
        (univ : Set T) ×ˢ c.target from ⟨mem_univ _, hz⟩))
    have hi := (chart_fderiv_range (smoothW (t,s)) hx).2.mpr (baseRank s x)
    obtain ⟨U,hU,r,hr,_,h⟩ := local_inj K (t,s) (c x) c.target c.open_target hz hd hc' hi
    let B := c.source ∩ c ⁻¹' ball (c x) r
    have hB : B ∈ 𝓝 x :=
      (c.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hx, mem_ball_self hr⟩
    filter_upwards [prod_mem_nhds hU (prod_mem_nhds hB hB)] with p hp heq
    have harg : K p.1 (c p.2.1) = K p.1 (c p.2.2) := by
      simpa only [K, c.left_inv hp.2.1.1, c.left_inv hp.2.2.1] using heq
    exact c.injOn hp.2.1.1 hp.2.2.1 (h p.1 hp.1 hp.2.1.2 hp.2.2.2 harg)
  let L := unitInterval × (unitInterval × (S × S))
  let lhs (p : L) : T × S := ((p.1,p.2.1),p.2.2.1)
  let rhs (p : L) : T × S := ((p.1,p.2.1),p.2.2.2)
  have hlhs : Continuous lhs := (continuous_fst.prodMk continuous_snd.fst).prodMk
    continuous_snd.snd.fst
  have hrhs : Continuous rhs := (continuous_fst.prodMk continuous_snd.fst).prodMk
    continuous_snd.snd.snd
  have hinj : ∀ᶠ u : unitInterval in 𝓝 t, ∀ p ∈ (univ : Set (unitInterval × (S × S))),
      W (u,p.1) p.2.1 = W (u,p.1) p.2.2 → N ((u,p.1),p.2.1) = N ((u,p.1),p.2.2) →
        p.2.1 = p.2.2 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    rintro ⟨s,x,y⟩ _
    by_cases hxy : x = y
    · subst y
      have hp : Continuous (fun p : L => ((p.1,p.2.1),p.2.2)) :=
        (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
      exact (hp.continuousAt.tendsto.eventually (nearDiag s x)).mono
        (fun p h hf _ => h hf)
    · let img (q : T × S) := (W q.1 q.2, N q)
      have hsep : img ((t,s),x) ≠ img ((t,s),y) := by
        intro he
        exact hsafe t t.property x y hxy
          (by simpa only [img, hWbase] using congrArg Prod.fst he)
          (by simpa only [img, hNbase, V] using congrArg Prod.snd he)
      have hx : ContinuousAt img ((t,s),x) :=
        hW.continuousAt.prodMk (continuousN _ (baseRank s x) (baseR s x))
      have hy : ContinuousAt img ((t,s),y) :=
        hW.continuousAt.prodMk (continuousN _ (baseRank s y) (baseR s y))
      exact (((hx.comp (f := lhs) (x := (t,s,x,y)) hlhs.continuousAt).ne_iff_eventually_ne (hy.comp (f := rhs) (x := (t,s,x,y)) hrhs.continuousAt)).mp hsep).mono
        (fun p h he hne => False.elim (h (Prod.ext he hne)))
  filter_upwards [hnear, hinj] with u hu hno
  have hsmooth : SmoothFamily (affineSegment (F t) (F u)) := by
    have hh : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞
        (fun p : ℝ × S => affineSegment (F t) (F u) p.1 p.2) :=
      ((himm t t.property).1.comp contMDiff_snd).add (contMDiff_fst.smul
        (((himm u u.property).1.sub (himm t t.property).1).comp contMDiff_snd))
    exact hh.contMDiffOn
  have hNcont : Continuous (fun p : unitInterval × S => N ((u,p.1),p.2)) := by
    rw [continuous_iff_continuousAt]
    intro p
    have hp := hu p (mem_univ _)
    let frame (q : unitInterval × S) : T × S := ((u,q.1),q.2)
    have hframe : Continuous frame := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    exact (continuousN (frame p) hp.1 hp.2).comp (f := frame) (x := p) hframe.continuousAt
  let μ (s : ℝ) (x : S) := if hs : s ∈ Icc (0 : ℝ) 1 then N ((u,⟨s,hs⟩),x) else 0
  refine ⟨hsmooth, ?_, μ, ?_, ?_, ?_⟩
  · intro s hs
    exact ⟨smoothW (u,⟨s,hs⟩), fun x => (hu (⟨s,hs⟩,x) (mem_univ _)).1⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let lift (p : (Icc (0 : ℝ) 1 ×ˢ (univ : Set S))) : unitInterval × S :=
      (⟨p.val.1,p.property.1⟩,p.val.2)
    have hlift : Continuous lift :=
      (continuous_fst.comp continuous_subtype_val |>.subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    convert hNcont.comp hlift using 1
    funext p
    simp only [Set.domRestrict, Function.comp_def, μ, lift, dif_pos p.property.1]
  · intro s hs x
    let q : T × S := ((u,⟨s,hs⟩),x)
    have hq := hu (⟨s,hs⟩,x) (mem_univ _)
    have hn : ‖R q‖ ≠ 0 := norm_ne_zero_iff.mpr hq.2
    have ho (v : E2) : inner ℝ (R q) (M q v) = 0 :=
      Submodule.starProjection_inner_eq_zero _ _ ⟨v,rfl⟩
    constructor
    · rw [show μ s x = N q by simp only [μ, dif_pos hs, q]]
      change ‖‖R q‖⁻¹ • R q‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hn]
    · intro v
      change E2 at v
      rw [show μ s x = N q by simp only [μ, dif_pos hs, q]]
      change inner ℝ (‖R q‖⁻¹ • R q) (M q v) = 0
      rw [real_inner_smul_left]
      exact mul_eq_zero_of_right _ (ho v)
  · intro s hs x y hxy he hn
    apply hxy
    apply hno (⟨s,hs⟩,x,y) (mem_univ _) he
    simpa only [μ, dif_pos hs] using hn
end OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.nearby_safe
