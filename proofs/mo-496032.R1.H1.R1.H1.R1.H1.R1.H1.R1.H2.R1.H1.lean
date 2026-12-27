import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped ContDiff Manifold Topology
open Filter Metric OMA.S_mo_496032 Set

namespace OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1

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

set_option maxHeartbeats 800000 in
private theorem spatial_derivative : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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

section Generic

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
  {T : Type} [TopologicalSpace T]

private def Jet (W : T → S → E3) : Prop := ∀ x : S,
  let c := chartAt E2 x
  ContinuousOn (fun p : T × E2 => fderiv ℝ (fun y => W p.1 (c.symm y)) p.2) (univ ×ˢ c.target)

private theorem near_diag (W : T → S → E3)
    (smoothW : ∀ p, ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ (W p)) (chartJet : Jet W)
    (a : T) (x : S) (hr : Function.Injective (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (W a) x)) :
    ∀ᶠ p : T × (S × S) in 𝓝 (a,x,x), W p.1 p.2.1 = W p.1 p.2.2 → p.2.1 = p.2.2 := by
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
    ((isOpen_univ.prod c.open_target).mem_nhds (show (a,c x) ∈
      (univ : Set T) ×ˢ c.target from ⟨mem_univ _, hz⟩))
  have hi := (chart_fderiv_range (smoothW a) hx).2.mpr hr
  obtain ⟨U,hU,r,hr,_,h⟩ := local_inj K a (c x) c.target c.open_target hz hd hc' hi
  let B := c.source ∩ c ⁻¹' ball (c x) r
  have hB : B ∈ 𝓝 x :=
    (c.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hx, mem_ball_self hr⟩
  filter_upwards [prod_mem_nhds hU (prod_mem_nhds hB hB)] with p hp heq
  have harg : K p.1 (c p.2.1) = K p.1 (c p.2.2) := by
    simpa only [K, c.left_inv hp.2.1.1, c.left_inv hp.2.2.1] using heq
  exact c.injOn hp.2.1.1 hp.2.2.1 (h p.1 hp.1 hp.2.1.2 hp.2.2.2 harg)

end Generic

set_option maxHeartbeats 4500000 in
private theorem safe_param {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓘(ℝ, E2)) ∞ S] [CompactSpace S] {Q : Type} [TopologicalSpace Q]
    (W : Q × unitInterval → S → E3)
    (smoothW : ∀ p, ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ (W p))
    (hW : Continuous (fun p : (Q × unitInterval) × S => W p.1 p.2)) (chartJet : Jet W)
    (t : Q) (f : S → E3) (hWbase : ∀ s, W (t,s) = f) (himm : IsImmersion f)
    (V : S → E3) (hV : Continuous V)
    (horth : ∀ x, ‖V x‖ = 1 ∧ ∀ v : TangentSpace (𝓘(ℝ, E2)) x,
      inner ℝ (V x) (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v) = 0)
    (hsafe : ∀ x y, x ≠ y → f x = f y → V x ≠ V y) :
    ∃ A ∈ 𝓝 t, ∀ γ : ℝ → Q × unitInterval, ContinuousOn γ (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, (γ s).1 ∈ A) → SmoothFamily (fun s => W (γ s)) →
      SafeFamily (fun s => W (γ s)) := by
  let T := Q × unitInterval
  let M (p : T × S) : E2 →L[ℝ] E3 := mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (W p.1) p.2
  have baseM (s : unitInterval) (x : S) :
      M ((t,s),x) = mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x := by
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
      exact (horth x).2 w
    simp only [R, reject, he, sub_zero]
  have hNbase (s : unitInterval) (x : S) : N ((t,s),x) = V x := by
    simp [N, hRbase, (horth x).1]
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
    exact himm.2 x
  have baseR (s : unitInterval) (x : S) : R ((t,s),x) ≠ 0 := by
    rw [hRbase]
    exact norm_ne_zero_iff.mp (by simp [(horth x).1])
  let P := Q × (unitInterval × S)
  let regroup (p : P) : T × S := ((p.1,p.2.1),p.2.2)
  have hregroup : Continuous regroup :=
    (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have hnear : ∀ᶠ u : Q in 𝓝 t, ∀ p ∈ (univ : Set (unitInterval × S)),
      Function.Injective (M ((u,p.1),p.2)) ∧ R ((u,p.1),p.2) ≠ 0 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    rintro ⟨s,x⟩ _
    have hr : ContinuousAt regroup (t,(s,x)) := hregroup.continuousAt
    have hrank := hr.tendsto.eventually (rankNear ((t,s),x) (baseRank s x))
    have hnon := ((continuousR ((t,s),x) (baseRank s x)).comp (f := regroup) (x := (t,(s,x))) hr).eventually_ne (baseR s x)
    exact hrank.and hnon
  let L := Q × (unitInterval × (S × S))
  let lhs (p : L) : T × S := ((p.1,p.2.1),p.2.2.1)
  let rhs (p : L) : T × S := ((p.1,p.2.1),p.2.2.2)
  have hlhs : Continuous lhs := (continuous_fst.prodMk continuous_snd.fst).prodMk
    continuous_snd.snd.fst
  have hrhs : Continuous rhs := (continuous_fst.prodMk continuous_snd.fst).prodMk
    continuous_snd.snd.snd
  have hinj : ∀ᶠ u : Q in 𝓝 t, ∀ p ∈ (univ : Set (unitInterval × (S × S))),
      W (u,p.1) p.2.1 = W (u,p.1) p.2.2 → N ((u,p.1),p.2.1) = N ((u,p.1),p.2.2) →
        p.2.1 = p.2.2 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    rintro ⟨s,x,y⟩ _
    by_cases hxy : x = y
    · subst y
      have hp : Continuous (fun p : L => ((p.1,p.2.1),p.2.2)) :=
        (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
      exact (hp.continuousAt.tendsto.eventually
        (near_diag W smoothW chartJet (t,s) x (baseRank s x))).mono (fun p h hf _ => h hf)
    · let img (q : T × S) := (W q.1 q.2, N q)
      have hsep : img ((t,s),x) ≠ img ((t,s),y) := by
        intro he
        exact hsafe x y hxy
          (by simpa only [img, hWbase] using congrArg Prod.fst he)
          (by simpa only [img, hNbase] using congrArg Prod.snd he)
      have hx : ContinuousAt img ((t,s),x) :=
        hW.continuousAt.prodMk (continuousN _ (baseRank s x) (baseR s x))
      have hy : ContinuousAt img ((t,s),y) :=
        hW.continuousAt.prodMk (continuousN _ (baseRank s y) (baseR s y))
      exact (((hx.comp (f := lhs) (x := (t,s,x,y)) hlhs.continuousAt).ne_iff_eventually_ne (hy.comp (f := rhs) (x := (t,s,x,y)) hrhs.continuousAt)).mp hsep).mono
        (fun p h he hne => False.elim (h (Prod.ext he hne)))
  refine ⟨_, hnear.and hinj, ?_⟩
  intro γ hγ hmem hsm
  have hu (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : S) :
      Function.Injective (M (γ s, x)) ∧ R (γ s, x) ≠ 0 :=
    (hmem s hs).1 ((γ s).2, x) (mem_univ _)
  refine ⟨hsm, fun s hs => ⟨smoothW (γ s), fun x => (hu s hs x).1⟩,
    fun s x => N (γ s, x), ?_, ?_, ?_⟩
  · rintro ⟨s, x⟩ ⟨hs, _⟩
    have hp := hu s hs x
    have h1 : ContinuousWithinAt (fun p : ℝ × S => (γ p.1, p.2))
        (Icc 0 1 ×ˢ univ) (s, x) :=
      ((hγ s hs).comp continuousWithinAt_fst (fun p hp => hp.1)).prodMk continuousWithinAt_snd
    exact ContinuousAt.comp_continuousWithinAt (f := fun p : ℝ × S => (γ p.1, p.2))
      (g := N) (x := (s, x)) (continuousN (γ s, x) hp.1 hp.2) h1
  · intro s hs x
    let q : T × S := (γ s, x)
    have hq := hu s hs x
    have hn : ‖R q‖ ≠ 0 := norm_ne_zero_iff.mpr hq.2
    have ho (v : E2) : inner ℝ (R q) (M q v) = 0 :=
      Submodule.starProjection_inner_eq_zero _ _ ⟨v,rfl⟩
    constructor
    · change ‖‖R q‖⁻¹ • R q‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hn]
    · intro v
      change E2 at v
      change inner ℝ (‖R q‖⁻¹ • R q) (M q v) = 0
      rw [real_inner_smul_left]
      exact mul_eq_zero_of_right _ (ho v)
  · intro s hs x y hxy he hn
    exact hxy ((hmem s hs).2 ((γ s).2, x, y) (mem_univ _) he hn)

section Concrete

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]

private def push (F : ℝ → S → E3) (t : unitInterval) (β : S → ℝ)
    (p : (unitInterval × E3) × unitInterval) (x : S) : E3 :=
  F t x + (p.2 : ℝ) • (F p.1.1 x - F t x) + β x • p.1.2

private theorem family_cont {F : ℝ → S → E3} (hs : SmoothFamily F) :
    Continuous (fun p : unitInterval × S => F p.1 p.2) := by
  rw [← continuousOn_univ]
  exact hs.continuousOn.comp
    (continuous_subtype_val.prodMap continuous_id).continuousOn
    (fun p _ => ⟨p.1.property, mem_univ _⟩)

private theorem push_smooth {F : ℝ → S → E3} (himm : ∀ t ∈ Icc (0 : ℝ) 1, IsImmersion (F t))
    (t : unitInterval) {β : S → ℝ} (hβ : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, ℝ)) ∞ β) (p) :
    ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ (push F t β p) := by
  have h1 : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, ℝ)) ∞ (fun _ : S => (p.2 : ℝ)) := contMDiff_const
  have h2 : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ (fun _ : S => p.1.2) := contMDiff_const
  exact ((himm t t.property).1.add
    (h1.smul ((himm p.1.1 p.1.1.property).1.sub (himm t t.property).1))).add (hβ.smul h2)

private theorem push_cont {F : ℝ → S → E3} (hs : SmoothFamily F)
    (t : unitInterval) {β : S → ℝ} (hβ : Continuous β) :
    Continuous (fun p : ((unitInterval × E3) × unitInterval) × S => push F t β p.1 p.2) := by
  have hF := family_cont hs
  have h0 : Continuous (fun p : ((unitInterval × E3) × unitInterval) × S => F t p.2) :=
    hF.comp (continuous_const.prodMk continuous_snd)
  have h1 : Continuous (fun p : ((unitInterval × E3) × unitInterval) × S => F p.1.1.1 p.2) :=
    hF.comp (continuous_fst.fst.fst.prodMk continuous_snd)
  exact (h0.add ((continuous_subtype_val.comp continuous_fst.snd).smul (h1.sub h0))).add
    ((hβ.comp continuous_snd).smul continuous_fst.fst.snd)

set_option maxHeartbeats 1000000 in
private theorem push_jet {F : ℝ → S → E3} (hs : SmoothFamily F)
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, IsImmersion (F t))
    (t : unitInterval) {β : S → ℝ} (hβ : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, ℝ)) ∞ β) :
    Jet (push F t β) := by
  intro x
  let T := (unitInterval × E3) × unitInterval
  let c := chartAt E2 x
  let B (u : ℝ) (y : E2) := F u (c.symm y)
  let b (y : E2) := β (c.symm y)
  have hc' : ContMDiffOn (𝓘(ℝ, E2)) (𝓘(ℝ, E2)) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hB := spatial_derivative S F hs x
  change ContinuousOn (fun p : ℝ × E2 => fderiv ℝ (B p.1) p.2) (Icc 0 1 ×ˢ c.target) at hB
  have h₀ : ContinuousOn (fun p : T × E2 => fderiv ℝ (B t) p.2) (univ ×ˢ c.target) :=
    hB.comp (continuous_const.prodMk continuous_snd).continuousOn
      (fun _ h => ⟨t.property, h.2⟩)
  have h₁ : ContinuousOn (fun p : T × E2 => fderiv ℝ (B p.1.1.1) p.2) (univ ×ˢ c.target) :=
    hB.comp ((continuous_subtype_val.comp continuous_fst.fst.fst).prodMk continuous_snd).continuousOn
      (fun p h => ⟨p.1.1.1.property, h.2⟩)
  have hbs : ContDiffOn ℝ ∞ b c.target := (hβ.comp_contMDiffOn hc').contDiffOn
  have hb1 : ContinuousOn (fun y => fderiv ℝ b y) c.target :=
    hbs.continuousOn_fderiv_of_isOpen c.open_target (by simp)
  have hb2 : ContinuousOn (fun p : T × E2 => fderiv ℝ b p.2) (univ ×ˢ c.target) :=
    hb1.comp continuous_snd.continuousOn (fun p h => h.2)
  have hb3 : ContinuousOn (fun p : T × E2 => (fderiv ℝ b p.2).smulRight p.1.1.2)
      (univ ×ˢ c.target) :=
    ((ContinuousLinearMap.smulRightL ℝ E2 E3).continuous.comp_continuousOn hb2).clm_apply
      continuous_fst.fst.snd.continuousOn
  have hd (u : unitInterval) (y : E2) (hy : y ∈ c.target) :
      DifferentiableAt ℝ (B u) y := by
    have hs' := (himm u u.property).1.contMDiffAt.comp y
      (hc'.contMDiffAt (c.open_target.mem_nhds hy))
    exact hs'.contDiffAt.differentiableAt (by simp)
  apply ((h₀.add ((continuous_subtype_val.comp continuous_fst.snd).continuousOn.smul
    (h₁.sub h₀))).add hb3).congr
  intro p hp
  change fderiv ℝ (fun y => B t y + (p.1.2 : ℝ) • (B p.1.1.1 y - B t y) + b y • p.1.1.2) p.2 = _
  have ht := (hd t _ hp.2).hasFDerivAt
  have hu := (hd p.1.1.1 _ hp.2).hasFDerivAt
  have hb := ((hbs.contDiffAt (c.open_target.mem_nhds hp.2)).differentiableAt (by simp)).hasFDerivAt
  exact ((ht.add ((hu.sub ht).const_smul (p.1.2 : ℝ))).add (hb.smul_const p.1.1.2)).fderiv

private def BadJoin (f g : S → E3) : Prop :=
  ∃ H : ℝ → S → E3, SafeFamily H ∧ H 0 = f ∧ H 1 = g ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ¬ Function.Injective (H s)

private def seg (F : ℝ → S → E3) (t u : unitInterval) (s : ℝ) (x : S) : E3 :=
  F t x + s • (F u x - F t x)

private theorem chart_path (p : S) (N : Set S) (hN : N ∈ 𝓝 p) :
    ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∃ γ : ℝ → S, γ 0 = p ∧ γ 1 = x ∧
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E2)) ∞ γ (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ N := by
  let c := chartAt E2 p
  have hp : p ∈ c.source := mem_chart_source E2 p
  have hN' : c.target ∩ c.symm ⁻¹' N ∈ 𝓝 (c p) := by
    refine inter_mem (c.open_target.mem_nhds (c.map_source hp)) ?_
    have h := c.continuousAt_symm (c.map_source hp)
    exact h (by rw [c.left_inv hp]; exact hN)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN'
  refine ⟨c.source ∩ c ⁻¹' ball (c p) r,
    (c.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hp, mem_ball_self hr⟩, ?_⟩
  intro x hx
  let l (s : ℝ) : E2 := c p + s • (c x - c p)
  have hl : ∀ s ∈ Icc (0 : ℝ) 1, l s ∈ ball (c p) r := fun s hs =>
    (convex_ball (c p) r).add_smul_sub_mem (mem_ball_self hr) hx.2 hs
  have hls : ContDiff ℝ ∞ l := contDiff_const.add (contDiff_id.smul contDiff_const)
  refine ⟨fun s => c.symm (l s), ?_, ?_, ?_, fun s hs => (hball (hl s hs)).2⟩
  · simp [l, c.left_inv hp]
  · simp [l, c.left_inv hx.1]
  · have hc' : ContMDiffOn (𝓘(ℝ, E2)) (𝓘(ℝ, E2)) ∞ c.symm c.target := contMDiffOn_chart_symm
    exact hc'.comp hls.contMDiff.contMDiffOn (fun s hs => (hball (hl s hs)).1)

private theorem bump [T2Space S] {p q : S} (hpq : p ≠ q) : ∃ β : S → ℝ,
    ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, ℝ)) ∞ β ∧ (∀ᶠ x in 𝓝 p, β x = 0) ∧ ∀ᶠ x in 𝓝 q, β x = 1 := by
  have h : ({p}ᶜ : Set S) ∈ 𝓝 q := isOpen_compl_singleton.mem_nhds (by simpa using hpq.symm)
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E2)) q).mem_iff.mp h
  refine ⟨b, b.contMDiff, ?_, b.eventuallyEq_one⟩
  have hp : p ∉ tsupport b := fun hp => hb hp rfl
  filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hp] with x hx
  exact image_eq_zero_of_notMem_tsupport hx

set_option maxHeartbeats 2000000 in
private theorem bad_path [T2Space S] [CompactSpace S] {F : ℝ → S → E3} (safe : SafeFamily F)
    (t : unitInterval) {p q : S} (hpq : p ≠ q) (heq : F t p = F t q) :
    ∀ᶠ z : unitInterval × (S × S) in 𝓝 (t, p, q), ∀ σ : unitInterval,
      seg F t z.1 σ z.2.1 = seg F t z.1 σ z.2.2 → BadJoin (F t) (seg F t z.1 σ) := by
  obtain ⟨hs, himm, ν, hν, horth, hsafe⟩ := safe
  obtain ⟨β, hβ, hβp, hβq⟩ := bump hpq
  have hF := family_cont hs
  have hV : Continuous (ν t) := by
    rw [← continuousOn_univ]
    exact hν.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨t.property, hx⟩)
  obtain ⟨A, hA, hpath⟩ := safe_param (push F t β) (push_smooth himm t hβ)
    (push_cont hs t hβ.continuous) (push_jet hs himm t hβ) (t, 0) (F t)
    (fun s => by funext x; simp [push]) (himm t t.property) (ν t) hV
    (horth t t.property) (hsafe t t.property)
  obtain ⟨U, hU, Z, hZ, hUZ⟩ := mem_nhds_prod_iff.mp hA
  obtain ⟨ε, hε, hεZ⟩ := Metric.mem_nhds_iff.mp hZ
  have hdiff : Continuous (fun z : unitInterval × (S × S) => F z.1 z.2.1 - F z.1 z.2.2) :=
    (hF.comp (continuous_fst.prodMk continuous_snd.fst)).sub
      (hF.comp (continuous_fst.prodMk continuous_snd.snd))
  have hsmall : ∀ᶠ z : unitInterval × (S × S) in 𝓝 (t, p, q),
      F z.1 z.2.1 - F z.1 z.2.2 ∈ ball (0 : E3) ε := by
    apply hdiff.continuousAt.eventually_mem
    simpa [heq] using ball_mem_nhds (0 : E3) hε
  obtain ⟨U', hU', Y, hY, hUY⟩ := mem_nhds_prod_iff.mp hsmall
  obtain ⟨Np, hNp, Nq, hNq, hYY⟩ := mem_nhds_prod_iff.mp hY
  have key (w : unitInterval) (hw : w ∈ U') (x : S) (hx : x ∈ Np) (y : S) (hy : y ∈ Nq) :
      F w x - F w y ∈ ball (0 : E3) ε := by
    have hz : (w, (x, y)) ∈ U' ×ˢ Y := mk_mem_prod hw (hYY (mk_mem_prod hx hy))
    have hz' := hUY hz
    rw [mem_setOf_eq] at hz'
    exact hz'
  obtain ⟨Bp, hBp, hγp⟩ := chart_path p _ (inter_mem hNp hβp)
  obtain ⟨Bq, hBq, hγq⟩ := chart_path q _ (inter_mem hNq hβq)
  filter_upwards [prod_mem_nhds (inter_mem hU hU') (prod_mem_nhds hBp hBq)]
  rintro ⟨u, x', y'⟩ ⟨⟨huU, huU'⟩, hx', hy'⟩ σ hmeet
  obtain ⟨a, a0, a1, asm, aN⟩ := hγp x' hx'
  obtain ⟨b, b0, b1, bsm, bN⟩ := hγq y' hy'
  have hsig (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : s * σ ∈ Icc (0 : ℝ) 1 :=
    unitInterval.mul_mem hs σ.property
  let v (s : ℝ) : E3 := seg F t u (s * σ) (a s) - seg F t u (s * σ) (b s)
  have hv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : v s ∈ ball (0 : E3) ε := by
    have h1 := key t (mem_of_mem_nhds hU') (a s) (aN s hs).1 (b s) (bN s hs).1
    have h2 := key u huU' (a s) (aN s hs).1 (b s) (bN s hs).1
    have h3 := (convex_ball (0 : E3) ε).add_smul_sub_mem h1 h2 (hsig s hs)
    convert h3 using 1
    simp only [v, seg]
    module
  have hvs : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E3)) ∞ v (Icc 0 1) := by
    have hc : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ (fun s : ℝ => s * (σ : ℝ)) (Icc 0 1) :=
      (contDiff_id.mul contDiff_const).contMDiff.contMDiffOn
    have h (w : unitInterval) (d : ℝ → S)
        (hd : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E2)) ∞ d (Icc 0 1)) :
        ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E3)) ∞ (fun s => F w (d s)) (Icc 0 1) :=
      (himm w w.property).1.comp_contMDiffOn hd
    have k (d : ℝ → S) (hd : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E2)) ∞ d (Icc 0 1)) :
        ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, E3)) ∞ (fun s => seg F t u (s * σ) (d s)) (Icc 0 1) :=
      (h t d hd).add (hc.smul ((h u d hd).sub (h t d hd)))
    exact (k a asm).sub (k b bsm)
  let γ (s : ℝ) : (unitInterval × E3) × unitInterval :=
    ((u, v s), projIcc 0 1 zero_le_one (s * σ))
  have hpush (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : S) :
      push F t β (γ s) x = seg F t u (s * σ) x + β x • v s := by
    simp only [push, γ, seg, projIcc_of_mem zero_le_one (hsig s hs)]
  have hH : SafeFamily (fun s => push F t β (γ s)) := by
    apply hpath γ
    · exact (continuousOn_const.prodMk hvs.continuousOn).prodMk
        (continuous_projIcc.comp (continuous_id.mul continuous_const)).continuousOn
    · intro s hs
      exact hUZ ⟨huU, hεZ (hv s hs)⟩
    · have h0 : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞
          (fun p : ℝ × S => seg F t u (p.1 * σ) p.2 + β p.2 • v p.1) (Icc 0 1 ×ˢ univ) := by
        have e1 : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, ℝ)) ∞
            (fun p : ℝ × S => p.1 * (σ : ℝ)) :=
          (contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst
        have e2 : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞
            (fun p : ℝ × S => seg F t u (p.1 * σ) p.2) :=
          ((himm t t.property).1.comp contMDiff_snd).add (e1.smul
            (((himm u u.property).1.sub (himm t t.property).1).comp contMDiff_snd))
        exact e2.contMDiffOn.add ((hβ.comp contMDiff_snd).contMDiffOn.smul
          (hvs.comp contMDiffOn_fst (fun p hp => hp.1)))
      exact h0.congr (fun p hp => hpush p.1 hp.1 p.2)
  refine ⟨_, hH, ?_, ?_, ?_⟩
  · funext x
    rw [hpush 0 (by simp)]
    simp [v, seg, a0, b0, heq]
  · funext x
    rw [hpush 1 (by simp)]
    have : v 1 = 0 := by
      simp only [v, a1, b1, one_mul]
      exact sub_eq_zero.mpr hmeet
    rw [this]
    simp
  · intro s hs hinj
    have ha : β (a s) = 0 := (aN s hs).2
    have hb : β (b s) = 1 := (bN s hs).2
    have : a s = b s := hinj (by
      change push F t β (γ s) (a s) = push F t β (γ s) (b s)
      rw [hpush s hs, hpush s hs, ha, hb]
      simp only [v]
      module)
    rw [this, hb] at ha
    exact one_ne_zero ha

set_option maxHeartbeats 1000000 in
private theorem local_bad [T2Space S] [CompactSpace S] {F : ℝ → S → E3} (safe : SafeFamily F)
    (t : unitInterval) : ∀ᶠ u : unitInterval in 𝓝 t, SafeFamily (seg F t u) ∧
      ∀ σ : unitInterval, ¬ Function.Injective (seg F t u σ) → BadJoin (F t) (seg F t u σ) := by
  have safe' := safe
  obtain ⟨hs, himm, ν, hν, horth, hsafe⟩ := safe
  have hV : Continuous (ν t) := by
    rw [← continuousOn_univ]
    exact hν.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨t.property, hx⟩)
  have hβ : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, ℝ)) ∞ (fun _ : S => (0 : ℝ)) := contMDiff_const
  have hbase (s : unitInterval) : push F t (fun _ => 0) ((t, 0), s) = F t := by
    funext x; simp [push]
  have hseg (u s : unitInterval) : push F t (fun _ => 0) ((u, 0), s) = seg F t u s := by
    funext x; simp [push, seg]
  have hsm := push_smooth himm t hβ
  have hct := push_cont hs t hβ.continuous
  have hjet := push_jet hs himm t hβ
  obtain ⟨A, hA, hpath⟩ := safe_param (push F t (fun _ => 0)) hsm hct hjet (t, 0) (F t)
    hbase (himm t t.property) (ν t) hV (horth t t.property) (hsafe t t.property)
  have hi : Continuous (fun u : unitInterval => (u, (0 : E3))) :=
    continuous_id.prodMk continuous_const
  have h1 : ∀ᶠ u : unitInterval in 𝓝 t, (u, (0 : E3)) ∈ A := hi.continuousAt.eventually_mem hA
  have h2 : ∀ᶠ u : unitInterval in 𝓝 t, ∀ z ∈ (univ : Set (unitInterval × (S × S))),
      z.2.1 ≠ z.2.2 → seg F t u z.1 z.2.1 = seg F t u z.1 z.2.2 →
        BadJoin (F t) (seg F t u z.1) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    rintro ⟨s, x, y⟩ _
    have hc : Continuous (fun p : unitInterval × (unitInterval × (S × S)) =>
        (((p.1, (0 : E3)), p.2.1), p.2.2)) := by fun_prop
    by_cases hxy : x = y
    · subst y
      have hr : Function.Injective (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3))
          (push F t (fun _ => 0) ((t, 0), s)) x) := by
        rw [hbase]
        exact (himm t t.property).2 x
      have h := near_diag _ hsm hjet ((t, 0), s) x hr
      have hz := hc.continuousAt (x := (t, s, x, x)) |>.eventually h
      filter_upwards [hz] with p hp hne he
      refine (hne (hp ?_)).elim
      simpa only [hseg] using he
    · by_cases he : F t x = F t y
      · have h := bad_path safe' t hxy he
        have hc2 : Continuous (fun p : unitInterval × (unitInterval × (S × S)) =>
          (p.1, p.2.2)) := by fun_prop
        have hz := hc2.continuousAt (x := (t, s, x, y)) |>.eventually h
        filter_upwards [hz] with p hp _ hm
        exact hp p.2.1 hm
      · have hl : Continuous (fun p : unitInterval × (unitInterval × (S × S)) =>
            push F t (fun _ => 0) ((p.1, 0), p.2.1) p.2.2.1) :=
          hct.comp (f := fun p : unitInterval × (unitInterval × (S × S)) =>
            (((p.1, (0 : E3)), p.2.1), p.2.2.1)) (by fun_prop)
        have hr : Continuous (fun p : unitInterval × (unitInterval × (S × S)) =>
            push F t (fun _ => 0) ((p.1, 0), p.2.1) p.2.2.2) :=
          hct.comp (f := fun p : unitInterval × (unitInterval × (S × S)) =>
            (((p.1, (0 : E3)), p.2.1), p.2.2.2)) (by fun_prop)
        have hz := (isOpen_ne_fun hl hr).mem_nhds (x := (t, s, x, y))
          (by simpa [push] using he)
        filter_upwards [hz] with p hp _ hm
        refine (hp ?_).elim
        simpa only [hseg] using hm
  filter_upwards [h1, h2] with u hu hb
  refine ⟨?_, ?_⟩
  · have hsf : SmoothFamily (seg F t u) := by
      have e2 : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞
          (fun p : ℝ × S => seg F t u p.1 p.2) :=
        ((himm t t.property).1.comp contMDiff_snd).add (contMDiff_fst.smul
          (((himm u u.property).1.sub (himm t t.property).1).comp contMDiff_snd))
      exact e2.contMDiffOn
    let γ (s : ℝ) : (unitInterval × E3) × unitInterval := ((u, 0), projIcc 0 1 zero_le_one s)
    have hg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : push F t (fun _ => 0) (γ s) = seg F t u s := by
      simp only [γ, projIcc_of_mem zero_le_one hs, hseg]
    have h := hpath γ (continuous_const.prodMk continuous_projIcc).continuousOn
      (fun _ _ => hu) (hsf.congr (fun p hp => congrFun (hg p.1 hp.1) p.2))
    obtain ⟨-, i1, n, n1, n2, n3⟩ := h
    refine ⟨hsf, fun s hs => by rw [← hg s hs]; exact i1 s hs, n, n1, fun s hs => ?_, fun s hs => ?_⟩
    · rw [← hg s hs]; exact n2 s hs
    · rw [← hg s hs]; exact n3 s hs
  · intro σ hσ
    simp only [Function.Injective, not_forall] at hσ
    obtain ⟨x, y, hxy, hne⟩ := hσ
    exact hb (σ, x, y) (mem_univ _) hne hxy

end Concrete

private def TameSet (B : Set ℝ) : Prop :=
  ∃ C : Set (Set ℝ), C.Finite ∧ (∀ c ∈ C, IsCompact c ∧ OrdConnected c) ∧ B = ⋃₀ C

private theorem TameSet.congr {A B : Set ℝ} (h : TameSet A) (e : A = B) : TameSet B := e ▸ h

private theorem tame_union {A B : Set ℝ} (hA : TameSet A) (hB : TameSet B) :
    TameSet (A ∪ B) := by
  obtain ⟨C, hC, h1, rfl⟩ := hA
  obtain ⟨D, hD, h2, rfl⟩ := hB
  exact ⟨C ∪ D, hC.union hD, fun c hc => hc.elim (h1 c) (h2 c), (sUnion_union C D).symm⟩

private theorem tame_pre {B : Set ℝ} (hB : TameSet B) (a : ℝ → ℝ)
    (ha : ∀ c : Set ℝ, OrdConnected c → OrdConnected (a ⁻¹' c)) (hc : Continuous a) (x y : ℝ) :
    TameSet (a ⁻¹' B ∩ Icc x y) := by
  obtain ⟨C, hC, h, rfl⟩ := hB
  refine ⟨(fun c => a ⁻¹' c ∩ Icc x y) '' C, hC.image _, ?_, ?_⟩
  · rintro _ ⟨c, hcC, rfl⟩
    exact ⟨isCompact_Icc.inter_left ((h c hcC).1.isClosed.preimage hc),
      (ha c (h c hcC).2).inter ordConnected_Icc⟩
  · rw [preimage_sUnion, sUnion_image, iUnion₂_inter]

private theorem tame_pre_mono {B : Set ℝ} (hB : TameSet B) {a : ℝ → ℝ} (ha : Monotone a)
    (hc : Continuous a) (x y : ℝ) : TameSet (a ⁻¹' B ∩ Icc x y) :=
  tame_pre hB a (fun _ h => h.preimage_mono ha) hc x y

private theorem merge_intervals (n : ℕ) : ∀ I : Finset (ℝ × ℝ), I.card ≤ n →
    (∀ p ∈ I, p.1 ≤ p.2) → ∃ J : Finset (ℝ × ℝ), (∀ p ∈ J, p.1 ≤ p.2) ∧
      (⋃ p ∈ J, Icc p.1 p.2) = (⋃ p ∈ I, Icc p.1 p.2) ∧
      ∀ p ∈ J, ∀ q ∈ J, p ≠ q → p.2 < q.1 ∨ q.2 < p.1 := by
  classical
  induction n with
  | zero =>
    intro I hI h
    have : I = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hI)
    subst this
    exact ⟨∅, by simp, rfl, by simp⟩
  | succ n ih =>
    intro I hI h
    by_cases hd : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → p.2 < q.1 ∨ q.2 < p.1
    · exact ⟨I, h, rfl, hd⟩
    push Not at hd
    obtain ⟨p, hp, q, hq, hpq, h1, h2⟩ := hd
    have hq' : q ∈ I.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
    let K := (I.erase p).erase q
    let m : ℝ × ℝ := (min p.1 q.1, max p.2 q.2)
    have hu : Icc p.1 p.2 ∪ Icc q.1 q.2 = Icc m.1 m.2 := Icc_union_Icc' h1 h2
    have hcard : (insert m K).card ≤ n := by
      have a1 := Finset.card_insert_le m K
      have a2 := Finset.card_erase_of_mem hq'
      have a3 := Finset.card_erase_of_mem hp
      have a4 : 0 < (I.erase p).card := Finset.card_pos.mpr ⟨q, hq'⟩
      change K.card = _ at a2
      omega
    obtain ⟨J, hJ, hJu, hJd⟩ := ih (insert m K) hcard (by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (min_le_left _ _).trans ((h p hp).trans (le_max_left _ _))
      · exact h r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)))
    refine ⟨J, hJ, hJu.trans ?_, hJd⟩
    have e : I = insert p (insert q K) := by
      rw [Finset.insert_erase hq', Finset.insert_erase hp]
    conv_rhs => rw [e]
    rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, Finset.set_biUnion_insert,
      ← hu, union_assoc]

private theorem ordered_list {B : Set ℝ} (hB : TameSet B) (hsub : B ⊆ Ioo 0 1) :
    ∃ (n : ℕ) (lo hi : ℕ → ℝ),
      ((∀ i < n, 0 < lo i ∧ lo i ≤ hi i ∧ hi i < 1) ∧
        (∀ i j, i < j → j < n → hi i < lo j)) ∧ B = ⋃ i : Fin n, Icc (lo i) (hi i) := by
  classical
  obtain ⟨C, hC, hc, rfl⟩ := hB
  let D := hC.toFinset.filter (fun c => c.Nonempty)
  let I : Finset (ℝ × ℝ) := D.image (fun c => (sInf c, sSup c))
  have hD (c) (h : c ∈ D) : c = Icc (sInf c) (sSup c) ∧ c.Nonempty ∧ c ∈ C := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    have h1 := hC.mem_toFinset.mp h1
    exact ⟨eq_Icc_of_connected_compact ⟨h2, (hc c h1).2.isPreconnected⟩ (hc c h1).1, h2, h1⟩
  obtain ⟨J, hJ, hJu, hJd⟩ := merge_intervals I.card I le_rfl (by
    intro p hp
    obtain ⟨c, h, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h1, h2, -⟩ := hD c h
    rw [h1] at h2
    exact nonempty_Icc.mp h2)
  have hU : ⋃₀ C = ⋃ p ∈ J, Icc p.1 p.2 := by
    rw [hJu]
    ext x
    simp only [mem_sUnion, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨c, h, hx⟩
      have hcD : c ∈ D := Finset.mem_filter.mpr ⟨hC.mem_toFinset.mpr h, ⟨x, hx⟩⟩
      refine ⟨_, Finset.mem_image_of_mem _ hcD, ?_⟩
      have := (hD c hcD).1
      rw [this] at hx
      exact hx
    · rintro ⟨p, hp, hx⟩
      obtain ⟨c, h, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨h1, -, h3⟩ := hD c h
      refine ⟨c, h3, ?_⟩
      rw [h1]
      exact hx
  let L := J.image Prod.fst
  have hL (a : ℝ) (ha : a ∈ L) : ∃ b, (a, b) ∈ J := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨p.2, hp⟩
  choose! top htop using hL
  let e := L.orderEmbOfFin rfl
  have he (i) : e i ∈ L := L.orderEmbOfFin_mem rfl i
  let lo (i : ℕ) : ℝ := if h : i < L.card then e ⟨i, h⟩ else 0
  let hi (i : ℕ) : ℝ := if h : i < L.card then top (e ⟨i, h⟩) else 0
  have hlo (i : ℕ) (h : i < L.card) : lo i = e ⟨i, h⟩ := dif_pos h
  have hhi (i : ℕ) (h : i < L.card) : hi i = top (e ⟨i, h⟩) := dif_pos h
  have hle (i : Fin L.card) : e i ≤ top (e i) := hJ _ (htop _ (he i))
  have hin (i : Fin L.card) : Icc (e i) (top (e i)) ⊆ ⋃₀ C := by
    rw [hU]
    exact subset_biUnion_of_mem (u := fun p : ℝ × ℝ => Icc p.1 p.2) (htop _ (he i))
  refine ⟨L.card, lo, hi, ⟨?_, ?_⟩, ?_⟩
  · intro i h
    rw [hlo i h, hhi i h]
    exact ⟨(hsub (hin _ (left_mem_Icc.mpr (hle _)))).1, hle _,
      (hsub (hin _ (right_mem_Icc.mpr (hle _)))).2⟩
  · intro i j hij hj
    rw [hlo j hj, hhi i (hij.trans hj)]
    have hlt : e ⟨i, hij.trans hj⟩ < e ⟨j, hj⟩ := e.strictMono hij
    rcases hJd _ (htop _ (he ⟨i, hij.trans hj⟩)) _ (htop _ (he ⟨j, hj⟩))
      (fun h => hlt.ne (congrArg Prod.fst h)) with h | h
    · exact h
    · exact absurd (hlt.trans_le (hle ⟨j, hj⟩)) (not_lt.mpr h.le)
  · rw [hU]
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨p, hp, hx⟩
      have hpL : p.1 ∈ L := Finset.mem_image_of_mem _ hp
      have hr : p.1 ∈ range e := by
        rw [show range e = (L : Set ℝ) from L.range_orderEmbOfFin rfl]
        exact hpL
      obtain ⟨i, hi'⟩ := hr
      refine ⟨i, ?_⟩
      rw [hlo i i.2, hhi i i.2, Fin.eta, hi']
      have : p = (p.1, top p.1) := by
        by_contra hne
        have h1 := hJ _ hp
        have h2 := hJ _ (htop _ hpL)
        rcases hJd _ hp _ (htop _ hpL) hne with h | h
        · exact absurd h (not_lt.mpr h1)
        · exact absurd h (not_lt.mpr h2)
      rw [this] at hx
      exact hx
    · rintro ⟨i, hx⟩
      rw [hlo i i.2, hhi i i.2] at hx
      exact ⟨_, htop _ (he i), hx⟩

private def badSet {S : Type} (F : ℝ → S → E3) : Set ℝ :=
  {t | ¬ Function.Injective (F t)} ∩ Icc 0 1

private def Tame {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] (f g : S → E3) : Prop :=
  ∃ F : ℝ → S → E3, SafeFamily F ∧ F 0 = f ∧ F 1 = g ∧ TameSet (badSet F)

private theorem unit_normals_eq_or_neg (D : E2 →L[ℝ] E3) (hD : Function.Injective D)
    {v w : E3} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvD : ∀ z, inner ℝ v (D z) = 0) (hwD : ∀ z, inner ℝ w (D z) = 0) :
    v = w ∨ v = -w := by
  let P := LinearMap.range D.toLinearMap
  have hP : Module.finrank ℝ P = 2 := by
    change Module.finrank ℝ (LinearMap.range D.toLinearMap) = 2
    rw [LinearMap.finrank_range_of_inj (f := D.toLinearMap) hD, finrank_euclideanSpace_fin]
  have hQ : Module.finrank ℝ Pᗮ = 1 := by
    have he := P.finrank_add_finrank_orthogonal
    rw [hP, finrank_euclideanSpace_fin] at he
    omega
  have hvQ : v ∈ Pᗮ := (P.mem_orthogonal' v).2 fun z hz => by
    obtain ⟨x, rfl⟩ := hz
    exact hvD x
  have hwQ : w ∈ Pᗮ := (P.mem_orthogonal' w).2 fun z hz => by
    obtain ⟨x, rfl⟩ := hz
    exact hwD x
  let vw : Pᗮ := ⟨v, hvQ⟩
  let ww : Pᗮ := ⟨w, hwQ⟩
  have hn : ww ≠ 0 := by
    intro he
    have hz : w = 0 := congrArg Subtype.val he
    simp [hz] at hw
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ww hn).1 hQ vw
  have he : c • w = v := congrArg Subtype.val hc
  have habs : |c| = 1 := by
    simpa [norm_smul, hw, Real.norm_eq_abs] using congrArg norm he |>.trans hv
  rcases (abs_eq_abs.mp (habs.trans (abs_of_nonneg zero_le_one).symm)) with hc | hc
  · exact Or.inl (by simpa [hc] using he.symm)
  · exact Or.inr (by simpa [hc] using he.symm)

private theorem continuous_sign {S : Type} [TopologicalSpace S] [ConnectedSpace S]
    {v w : S → E3} (hv : Continuous v) (hw : Continuous w) (hn : ∀ x, ‖w x‖ = 1)
    (hp : ∀ x, v x = w x ∨ v x = -w x) :
    v = w ∨ v = fun x => -w x := by
  let P : Set S := {x | v x = w x}
  have hclosed : IsClosed P := isClosed_eq hv hw
  have hcomp : Pᶜ = {x | v x = -w x} := by
    ext x
    change (v x ≠ w x) ↔ (v x = -w x)
    refine ⟨fun h => (hp x).resolve_left h, fun h e => ?_⟩
    have hz : w x = 0 := by
      have he : w x = -w x := e.symm.trans h
      have hm : (2 : ℝ) • w x = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp he
      exact (smul_eq_zero.mp hm).resolve_left (by norm_num)
    have hxn := hn x
    simp [hz] at hxn
  have hclopen : IsClopen P := ⟨hclosed, isClosed_compl_iff.mp (by rw [hcomp]; exact isClosed_eq hv hw.neg)⟩
  rcases isClopen_iff.mp hclopen with h | h
  · right
    funext x
    have hx : x ∈ Pᶜ := by simp [h]
    rw [hcomp] at hx
    exact hx
  · left
    funext x
    have hx : x ∈ P := by simp [h]
    exact hx

private theorem reverse_normal {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {F : ℝ → S → E3} {ν : ℝ → S → E3}
    (hc : ContinuousOn (fun p : ℝ × S => ν p.1 p.2) (Icc 0 1 ×ˢ univ))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : S, ‖ν t x‖ = 1 ∧
      ∀ v : TangentSpace (𝓘(ℝ, E2)) x,
        inner ℝ (ν t x) (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F t) x v) = 0)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : S, x ≠ y → F t x = F t y → ν t x ≠ ν t y) :
    ContinuousOn (fun p : ℝ × S => -ν p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : S, ‖-ν t x‖ = 1 ∧
      ∀ v : TangentSpace (𝓘(ℝ, E2)) x,
        inner ℝ (-ν t x) (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F t) x v) = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : S, x ≠ y → F t x = F t y → -ν t x ≠ -ν t y) := by
  refine ⟨hc.neg, ?_, ?_⟩
  · intro t ht x
    refine ⟨by simpa only [norm_neg] using (hn t ht x).1, ?_⟩
    intro v
    let D : E2 →L[ℝ] E3 := mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F t) x
    change E2 at v
    change inner ℝ (-ν t x) (D v) = 0
    have ho : inner ℝ (ν t x) (D v) = 0 := (hn t ht x).2 v
    rw [inner_neg_left, ho, neg_zero]
  · intro t ht x y hxy he h
    exact hs t ht x y hxy he (neg_injective h)

set_option maxHeartbeats 1000000 in
private theorem tame_trans {S : Type} [TopologicalSpace S] [ConnectedSpace S] [ChartedSpace E2 S]
    {f g h : S → E3} (hfg : Tame f g) (hgh : Tame g h) : Tame f h := by
  obtain ⟨A, ⟨sa, ia, ν, cn, nn, dn⟩, rfl, hag, tA⟩ := hfg
  obtain ⟨B, ⟨sb, ib, μ, cm, nm, dm⟩, hbg, rfl, tB⟩ := hgh
  have ha1 : (1 : ℝ) ∈ Icc 0 1 := by simp
  have hb0 : (0 : ℝ) ∈ Icc 0 1 := by simp
  have hsame : B 0 = A 1 := hbg.trans hag.symm
  have nc : Continuous (ν 1) := cn.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ha1, mem_univ _⟩)
  have mc : Continuous (μ 0) := cm.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨hb0, mem_univ _⟩)
  have hp (x : S) : ν 1 x = μ 0 x ∨ ν 1 x = -μ 0 x := by
    have hb := (nm 0 hb0 x).2
    rw [hsame] at hb
    exact unit_normals_eq_or_neg _ ((ia 1 ha1).2 x) (nn 1 ha1 x).1 (nm 0 hb0 x).1
      (nn 1 ha1 x).2 hb
  obtain ⟨μ, cm, nm, dm, hjoint⟩ : ∃ μ : ℝ → S → E3,
      ContinuousOn (fun p : ℝ × S => μ p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : S, ‖μ t x‖ = 1 ∧
        ∀ v : TangentSpace (𝓘(ℝ, E2)) x,
          inner ℝ (μ t x) (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (B t) x v) = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : S, x ≠ y → B t x = B t y → μ t x ≠ μ t y) ∧
      μ 0 = ν 1 := by
    rcases continuous_sign nc mc (fun x => (nm 0 hb0 x).1) hp with he | he
    · exact ⟨μ, cm, nm, dm, he.symm⟩
    · obtain ⟨cm', nm', dm'⟩ := reverse_normal (F := B) cm nm dm
      exact ⟨fun t x => -μ t x, cm', nm', dm', he.symm⟩
  let a (t : ℝ) := Real.smoothTransition (3 * t)
  let b (t : ℝ) := Real.smoothTransition (3 * t - 2)
  have ha (t : ℝ) : a t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hb (t : ℝ) : b t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have sa' : ContDiff ℝ (⊤ : ℕ∞) a :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have sb' : ContDiff ℝ (⊤ : ℕ∞) b :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have smoothTime (c : ℝ → ℝ) (sc : ContDiff ℝ (⊤ : ℕ∞) c) :
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) ∞
        (fun p : ℝ × S => (c p.1, p.2)) :=
    (sc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have sA : SmoothFamily (fun t => A (a t)) :=
    (sa.comp_contMDiff (smoothTime a sa') fun p => ⟨ha p.1, mem_univ _⟩).contMDiffOn
  have sB : SmoothFamily (fun t => B (b t)) :=
    (sb.comp_contMDiff (smoothTime b sb') fun p => ⟨hb p.1, mem_univ _⟩).contMDiffOn
  have sg : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞
      (fun p : ℝ × S => g p.2) := by
    rw [← hag]
    exact (ia 1 ha1).1.comp contMDiff_snd
  have glue_left (t : ℝ) (ht : t ≤ 2 / 3) : b t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have glue_right (t : ℝ) (ht : 1 / 3 ≤ t) : a t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  let L (t : ℝ) (x : S) := A (a t) x + B (b t) x - g x
  let N (t : ℝ) (x : S) := ν (a t) x + μ (b t) x - ν 1 x
  have left (t : ℝ) (ht : t ≤ 2 / 3) : L t = A (a t) ∧ N t = ν (a t) := by
    constructor <;> funext x <;> simp [L, N, glue_left t ht, hbg, hjoint]
  have right (t : ℝ) (ht : 1 / 3 ≤ t) : L t = B (b t) ∧ N t = μ (b t) := by
    constructor <;> funext x <;> simp [L, N, glue_right t ht, hag]
  have hN : ContinuousOn (fun p : ℝ × S => N p.1 p.2) (Icc 0 1 ×ˢ univ) :=
    ((cn.comp (smoothTime a sa').continuous.continuousOn (fun p _ => ⟨ha p.1, mem_univ _⟩)).add
      (cm.comp (smoothTime b sb').continuous.continuousOn (fun p _ => ⟨hb p.1, mem_univ _⟩))).sub
      (nc.comp continuous_snd).continuousOn
  refine ⟨L, ⟨(sA.add sB).sub sg.contMDiffOn, ?_, N, hN, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t _
    by_cases ht : t ≤ 2 / 3
    · rw [(left t ht).1]
      exact ia _ (ha t)
    · rw [(right t (by linarith)).1]
      exact ib _ (hb t)
  · intro t _
    by_cases ht : t ≤ 2 / 3
    · rw [(left t ht).1, (left t ht).2]
      exact nn _ (ha t)
    · obtain ⟨he, hν⟩ := right t (by linarith)
      rw [he, hν]
      exact nm _ (hb t)
  · intro t _
    by_cases ht : t ≤ 2 / 3
    · rw [(left t ht).1, (left t ht).2]
      exact dn _ (ha t)
    · obtain ⟨he, hν⟩ := right t (by linarith)
      rw [he, hν]
      exact dm _ (hb t)
  · rw [(left 0 (by norm_num)).1]
    simp [a]
  · rw [(right 1 (by norm_num)).1]
    norm_num [b]
  · have ma : Monotone a := fun x y hxy => Real.smoothTransition.monotone (by linarith)
    have mb : Monotone b := fun x y hxy => Real.smoothTransition.monotone (by linarith)
    have h1 := tame_pre_mono tA ma sa'.continuous 0 (1 / 2)
    have h2 := tame_pre_mono tB mb sb'.continuous (1 / 2) 1
    refine (tame_union h1 h2).congr ?_
    ext t
    simp only [mem_union, mem_inter_iff, mem_preimage, mem_setOf_eq, badSet]
    constructor
    · rintro (⟨h, h0, h1⟩ | ⟨h, h0, h1⟩)
      · refine ⟨?_, h0, by linarith⟩
        rw [(left t (by linarith)).1]
        exact h.1
      · refine ⟨?_, by linarith, h1⟩
        rw [(right t (by linarith)).1]
        exact h.1
    · rintro ⟨h, h0, h1⟩
      rcases le_total t (1 / 2) with ht | ht
      · rw [(left t (by linarith)).1] at h
        exact Or.inl ⟨⟨h, ha t⟩, h0, ht⟩
      · rw [(right t (by linarith)).1] at h
        exact Or.inr ⟨⟨h, hb t⟩, ht, h1⟩

section Final

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]

private theorem reparametrize {F : ℝ → S → E3} (hF : SafeFamily F)
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (hmem : MapsTo c (Icc 0 1) (Icc 0 1)) :
    SafeFamily (fun t => F (c t)) := by
  let C (p : ℝ × S) : ℝ × S := (c p.1, p.2)
  have hC : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2)))
      ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) ∞ C :=
    (hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hm : MapsTo C (Icc 0 1 ×ˢ (univ : Set S)) (Icc 0 1 ×ˢ (univ : Set S)) :=
    fun _ hp => ⟨hmem hp.1, hp.2⟩
  obtain ⟨hs, hi, ν, hv, hnorm, hsep⟩ := hF
  exact ⟨hs.comp hC.contMDiffOn hm, fun t ht => hi _ (hmem ht),
    fun t => ν (c t), hv.comp hC.continuous.continuousOn hm,
    fun t ht => hnorm _ (hmem ht), fun t ht => hsep _ (hmem ht)⟩

private theorem tame_Icc : TameSet (Icc (0 : ℝ) 1) :=
  ⟨{Icc 0 1}, finite_singleton _, by
    rintro _ rfl; exact ⟨isCompact_Icc, ordConnected_Icc⟩, by simp⟩

private theorem tame_empty : TameSet ∅ := ⟨∅, finite_empty, by simp, by simp⟩

private theorem BadJoin.tame {f g : S → E3} (h : BadJoin f g) : Tame f g := by
  obtain ⟨H, hs, h0, h1, hb⟩ := h
  exact ⟨H, hs, h0, h1, tame_Icc.congr (by
    ext s; exact ⟨fun h => ⟨hb s h, h⟩, fun h => h.2⟩)⟩

private theorem Tame.symm {f g : S → E3} (h : Tame f g) : Tame g f := by
  obtain ⟨F, hs, h0, h1, hb⟩ := h
  have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t => F (1 - t), reparametrize hs (fun t => 1 - t)
    (contDiff_const.sub contDiff_id) hm, by simpa using h1, by simpa using h0, ?_⟩
  have h := tame_pre hb (fun t : ℝ => 1 - t)
    (fun c h => h.preimage_anti (fun x y hxy => by change 1 - y ≤ 1 - x; linarith))
    (continuous_const.sub continuous_id) 0 1
  refine h.congr ?_
  ext t
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hm h.2⟩, h.2⟩⟩

variable [T2Space S] [CompactSpace S] [ConnectedSpace S] [IsManifold (𝓘(ℝ, E2)) ∞ S]

private theorem good_open {F : ℝ → S → E3} (safe : SafeFamily F) :
    IsOpen {t : unitInterval | Function.Injective (F t)} := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  filter_upwards [local_bad safe t] with u hu
  by_contra hb
  have he : seg F t u ((1 : unitInterval) : ℝ) = F u := by funext x; simp [seg]
  obtain ⟨H, -, h0, -, hbad⟩ := hu.2 1 (by rw [he]; exact hb)
  exact hbad 0 (by simp) (by rw [h0]; exact ht)

private theorem local_tame {F : ℝ → S → E3} (safe : SafeFamily F) (t : unitInterval) :
    ∀ᶠ u : unitInterval in 𝓝 t, Tame (F t) (F u) := by
  filter_upwards [local_bad safe t] with u ⟨hs, hb⟩
  have e0 : seg F t u 0 = F t := by funext x; simp [seg]
  have e1 : seg F t u 1 = F u := by funext x; simp [seg]
  let Z := {σ : unitInterval | ¬ Function.Injective (seg F t u σ)}
  have hZ : IsClosed Z := isOpen_compl_iff.mp (by
    convert good_open hs using 1
    ext σ
    simp [Z])
  rcases Z.eq_empty_or_nonempty with hZ0 | hZ0
  · refine ⟨_, hs, e0, e1, tame_empty.congr ?_⟩
    symm
    rw [eq_empty_iff_forall_notMem]
    rintro s ⟨h, hs'⟩
    have : (⟨s, hs'⟩ : unitInterval) ∈ Z := h
    rw [hZ0] at this
    exact this
  · obtain ⟨σ, hσ, hmax⟩ := hZ.isCompact.exists_isGreatest hZ0
    have h1 : Tame (F t) (seg F t u σ) := (hb σ hσ).tame
    refine tame_trans h1 ?_
    let c (s : ℝ) : ℝ := σ + s * (1 - σ)
    have hσ0 := σ.property.1
    have hσ1 := σ.property.2
    have hc : ∀ s ∈ Icc (0 : ℝ) 1, (σ : ℝ) ≤ c s ∧ c s ∈ Icc (0 : ℝ) 1 := by
      intro s hs
      have a1 := mul_nonneg hs.1 (sub_nonneg.mpr hσ1)
      have a2 := mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.mpr hσ1)
      simp only [c]
      exact ⟨by linarith, by linarith, by linarith⟩
    refine ⟨fun s => seg F t u (c s), reparametrize hs c
      (contDiff_const.add (contDiff_id.mul contDiff_const)) (fun s hs => (hc s hs).2),
      by simp [c], by simpa [c] using e1, ?_⟩
    have hmono : Monotone c := fun x y hxy => by
      have := mul_le_mul_of_nonneg_right hxy (sub_nonneg.mpr hσ1)
      simp only [c]
      linarith
    have hone : TameSet {(σ : ℝ)} := ⟨{{(σ : ℝ)}}, finite_singleton _, by
      rintro _ rfl; exact ⟨isCompact_singleton, ordConnected_singleton⟩, by simp⟩
    refine (tame_pre_mono hone hmono
      (continuous_const.add (continuous_id.mul continuous_const)) 0 1).congr ?_
    ext s
    constructor
    · rintro ⟨h, hs'⟩
      have h : c s = σ := h
      refine ⟨?_, hs'⟩
      change ¬ Function.Injective (seg F t u (c s))
      rw [h]
      exact hσ
    · rintro ⟨h, hs'⟩
      refine ⟨?_, hs'⟩
      have h3 : (⟨c s, (hc s hs').2⟩ : unitInterval) ≤ σ := hmax h
      exact le_antisymm h3 (hc s hs').1

private theorem connected_reach {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {p : T → Prop} {a : T} (ha : p a) (h : ∀ t, ∀ᶠ u in 𝓝 t, p t ↔ p u) :
    ∀ t, p t := by
  let A : Set T := {t | p t}
  have ho : IsOpen A := isOpen_iff_mem_nhds.mpr fun t ht =>
    (h t).mono fun _ hu => hu.mp ht
  have hc : IsOpen Aᶜ := isOpen_iff_mem_nhds.mpr fun t ht =>
    (h t).mono fun _ hu hb => ht (hu.mpr hb)
  have hA : A = univ := (show IsClopen A from
    ⟨by simpa only [compl_compl] using hc.isClosed_compl, ho⟩).eq_univ ⟨a, ha⟩
  intro t
  have ht : t ∈ A := by rw [hA]; exact mem_univ t
  exact ht

end Final

theorem finite_times : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro S _ _ _ _ _ _ _ F safe hzero hone
  have hall : ∀ t : unitInterval, Tame (F 0) (F t) := by
    refine connected_reach (a := (0 : unitInterval)) ?_ ?_
    · have h := (local_tame safe 0).self_of_nhds
      simpa using h
    · intro t
      filter_upwards [local_tame safe t] with u hu
      exact ⟨fun h => tame_trans h hu, fun h => tame_trans h hu.symm⟩
  obtain ⟨G, hG, g0, g1, hb⟩ := hall 1
  have g1 : G 1 = F 1 := by simpa using g1
  obtain ⟨n, lo, hi, h1, h2⟩ := ordered_list hb (by
    rintro s ⟨h, hs⟩
    refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
    · rintro rfl
      exact h (by rw [g0]; exact hzero)
    · rintro rfl
      exact h (by rw [g1]; exact hone))
  exact ⟨G, n, lo, hi, hG, g0, g1, h1, h2⟩

end OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1.finite_times
