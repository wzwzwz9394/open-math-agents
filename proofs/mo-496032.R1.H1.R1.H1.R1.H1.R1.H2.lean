import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Metric OMA.S_mo_496032 OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1

namespace OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H2

private def RetractsNear {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    (f : S → E3) : Prop :=
  ∃ (U : Set E3) (p : E3 → S), IsOpen U ∧ range f ⊆ U ∧ Function.LeftInverse p f ∧
    ContMDiffOn (𝓘(ℝ, E3)) (𝓘(ℝ, E2)) ∞ p U


private theorem nearestChoice {S : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    {f : S → E3} (hf : Continuous f) (hi : Function.Injective f) :
    ∃ p : E3 → S, Function.LeftInverse p f ∧
      (∀ y x, dist y (f (p y)) ≤ dist y (f x)) ∧
      ∀ x, Tendsto p (𝓝 (f x)) (𝓝 x) := by
  classical
  have hex (y : E3) : ∃ q : S, ∀ x, dist y (f q) ≤ dist y (f x) := by
    obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set S).Nonempty)
      ((continuous_const.dist hf).continuousOn (s := univ) :
        ContinuousOn (fun q : S => dist y (f q)) univ)
    exact ⟨q, fun x => hq (mem_univ x)⟩
  choose p hp using hex
  refine ⟨p, fun x => hi ?_, hp, fun x => ?_⟩
  · have h := hp (f x) x
    rw [dist_self] at h
    exact (dist_le_zero.mp h).symm
  · have hEmb : Topology.IsEmbedding f := (hf.isClosedEmbedding hi).isEmbedding
    apply hEmb.tendsto_nhds_iff.mpr
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hcont : ContinuousAt (fun y : E3 => 2 * dist y (f x)) (f x) := by fun_prop
    have hzero : Tendsto (fun y : E3 => 2 * dist y (f x)) (𝓝 (f x)) (𝓝 0) := by
      simpa [ContinuousAt] using hcont
    refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) hzero
    change dist (f (p y)) (f x) ≤ 2 * dist y (f x)
    have hy := dist_triangle (f (p y)) y (f x)
    rw [dist_comm (f (p y)) y] at hy
    linarith [hp y x]

private theorem chartRank {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓘(ℝ, E2)) ∞ S] {f : S → E3} (hf : IsImmersion f) (x : S) :
    let c := chartAt E2 x
    ContDiffOn ℝ ∞ (f ∘ c.symm) c.target ∧
      Function.Injective (fderiv ℝ (f ∘ c.symm) (c x)) := by
  dsimp only
  let c := chartAt E2 x
  change ContDiffOn ℝ ∞ (f ∘ c.symm) c.target ∧
    Function.Injective (fderiv ℝ (f ∘ c.symm) (c x))
  have hx : x ∈ c.source := mem_chart_source E2 x
  have hcx := c.map_source hx
  have hcs : ContMDiffOn (𝓘(ℝ, E2)) (𝓘(ℝ, E2)) ∞ c.symm c.target :=
    contMDiffOn_chart_symm
  have hca := hcs.contMDiffAt (c.open_target.mem_nhds hcx)
  have hcc : MDifferentiableAt (𝓘(ℝ, E2)) (𝓘(ℝ, E2)) c (c.symm (c x)) :=
    (mdifferentiable_chart x).mdifferentiableAt (c.map_target hcx)
  have hlin : Function.Injective (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E2)) c.symm (c x)) := by
    have hcomp := (hcc.hasMFDerivAt.comp (c x)
      (hca.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have hid : c ∘ c.symm =ᶠ[𝓝 (c x)] id :=
      by
        have he : ∀ᶠ y in 𝓝 (c x), y ∈ c.target := c.open_target.mem_nhds hcx
        exact he.mono (fun y hy => c.right_inv hy)
    rw [hid.mfderiv_eq, mfderiv_id] at hcomp
    intro a b hab
    have ha := congrArg (fun A : E2 →L[ℝ] E2 => A a) hcomp
    have hb := congrArg (fun A : E2 →L[ℝ] E2 => A b) hcomp
    change a = _ at ha
    change b = _ at hb
    exact ha.trans ((congrArg (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E2)) c (c.symm (c x))) hab).trans hb.symm)
  refine ⟨((hf.1.contMDiffOn (s := univ)).comp hcs (subset_univ _)).contDiffOn, ?_⟩
  have hfd := (hf.1.contMDiffAt (x := c.symm (c x))).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv, mfderiv_comp (c x) hfd (hca.mdifferentiableAt (by simp))]
  exact (hf.2 _).comp hlin

private theorem nearestStationary {a : E2 → E3} {z : E2} {u : E3}
    (ha : DifferentiableAt ℝ a z) (hm : IsLocalMin (fun v => ‖a v - u‖ ^ 2) z) :
    (fderiv ℝ a z).adjoint (a z - u) = 0 := by
  let A := fderiv ℝ a z
  have hd := (ha.hasFDerivAt.sub_const u).norm_sq
  have hz := hm.fderiv_eq_zero
  rw [hd.fderiv] at hz
  apply ext_inner_left ℝ
  intro v
  have eq := congrArg (fun B : E2 →L[ℝ] ℝ => B v) hz
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    zero_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply] at eq
  change inner ℝ v (A.adjoint (a z - u)) = inner ℝ v (0 : E2)
  rw [A.adjoint_inner_right, inner_zero_right, real_inner_comm]
  dsimp [A]
  linarith

private theorem inversePatch {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {g : P → P} {U : Set P} {x : P}
    (hU : IsOpen U) (hx : x ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (hlin : IsUnit (fderiv ℝ g x)) :
    ∃ (Q : OpenPartialHomeomorph P P) (V : Set P),
      (Q : P → P) = g ∧ x ∈ Q.source ∧ IsOpen V ∧ g x ∈ V ∧
      V ⊆ Q.target ∧ ContDiffOn ℝ ∞ Q.symm V := by
  let D := ContinuousLinearEquiv.ofUnit hlin.unit
  have hD : (D : P →L[ℝ] P) = fderiv ℝ g x := hlin.unit_spec
  have hgc := hg.contDiffAt (hU.mem_nhds hx)
  have hfd : HasFDerivAt g (D : P →L[ℝ] P) x := by
    rw [hD]
    exact (hgc.differentiableAt (by simp)).hasFDerivAt
  let Q := hgc.toOpenPartialHomeomorph g hfd (by simp)
  have hxe : x ∈ Q.source := hgc.mem_toOpenPartialHomeomorph_source hfd (by simp)
  let W := (U ∩ (fderiv ℝ g) ⁻¹' {a | IsUnit a}) ∩ Q.source
  have hW : IsOpen W :=
    ((hg.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU Units.isOpen).inter
      Q.open_source
  let V := Q '' W
  have hV : IsOpen V := Q.isOpen_image_of_subset_source hW inter_subset_right
  have hQV : V ⊆ Q.target := by
    rintro _ ⟨a, ha, rfl⟩
    exact Q.map_source ha.2
  refine ⟨Q, V, rfl, hxe, hV, ⟨x, ⟨⟨hx, hlin⟩, hxe⟩, rfl⟩, hQV, ?_⟩
  intro y hy
  have hy' : Q.symm y ∈ W := by
    obtain ⟨a, ha, rfl⟩ := hy
    simpa only [Q.left_inv ha.2] using ha
  have hgd := hg.contDiffAt (hU.mem_nhds hy'.1.1)
  let D' := ContinuousLinearEquiv.ofUnit (show IsUnit (fderiv ℝ g (Q.symm y)) from hy'.1.2).unit
  have hD' : (D' : P →L[ℝ] P) = fderiv ℝ g (Q.symm y) :=
    (show IsUnit (fderiv ℝ g (Q.symm y)) from hy'.1.2).unit_spec
  have hfd' : HasFDerivAt Q (D' : P →L[ℝ] P) (Q.symm y) := by
    rw [hD']
    exact (hgd.differentiableAt (by simp)).hasFDerivAt
  exact (Q.contDiffAt_symm (hQV hy) hfd' hgd).contDiffWithinAt

private theorem normStationaryInverse {a : E2 → E3} {O : Set E2} {z : E2}
    (hO : IsOpen O) (hz : z ∈ O) (ha : ContDiffOn ℝ ∞ a O)
    (hi : Function.Injective (fderiv ℝ a z)) :
    ∃ (Q : OpenPartialHomeomorph (E3 × E2) (E3 × E2)) (V : Set (E3 × E2)),
      (Q : (E3 × E2) → E3 × E2) =
        (fun p => (p.1, (fderiv ℝ a p.2).adjoint (a p.2 - p.1))) ∧
      (a z, z) ∈ Q.source ∧ IsOpen V ∧ (a z, 0) ∈ V ∧
      V ⊆ Q.target ∧ ContDiffOn ℝ ∞ Q.symm V := by
  let A := fderiv ℝ a z
  let D : (E3 × E2) →L[ℝ] E3 := A.comp (ContinuousLinearMap.snd ℝ E3 E2)
    - ContinuousLinearMap.fst ℝ E3 E2
  let J : (E3 × E2) →L[ℝ] (E3 × E2) :=
    (ContinuousLinearMap.fst ℝ E3 E2).prod (A.adjoint.comp D)
  let g : (E3 × E2) → (E3 × E2) :=
    fun p => (p.1, (fderiv ℝ a p.2).adjoint (a p.2 - p.1))
  let U : Set (E3 × E2) := Prod.snd ⁻¹' O
  have hU : IsOpen U := hO.preimage continuous_snd
  have hA : ContDiffOn ℝ ∞ (fderiv ℝ a) O := by
    have h := ha.fderivWithin hO.uniqueDiffOn (m := ∞) (by simp)
    exact h.congr (fun y hy => (fderivWithin_of_isOpen hO hy).symm)
  let adj : (E2 →L[ℝ] E3) →L[ℝ] (E3 →L[ℝ] E2) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E2) (F := E3)).toLinearIsometry.toContinuousLinearMap
  have hq : ContDiffOn ℝ ∞ (fun p : E3 × E2 => (fderiv ℝ a p.2).adjoint) U :=
    adj.contDiff.comp_contDiffOn (hA.comp contDiff_snd.contDiffOn (fun _ h => h))
  have hbase : ContDiffOn ℝ ∞ (fun p : E3 × E2 => a p.2 - p.1) U :=
    (ha.comp contDiff_snd.contDiffOn (fun _ h => h)).sub contDiff_fst.contDiffOn
  have hg : ContDiffOn ℝ ∞ g U := contDiff_fst.contDiffOn.prodMk (hq.clm_apply hbase)
  have hgd : HasFDerivAt g J (a z, z) := by
    have hda := ((ha.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hD : HasFDerivAt (fun p : E3 × E2 => a p.2 - p.1) D (a z, z) :=
      (hda.comp (a z, z) (hasFDerivAt_snd (p := (a z, z)))).sub (hasFDerivAt_fst (p := (a z, z)))
    have hq' := ((hq.contDiffAt (hU.mem_nhds (show (a z, z) ∈ U from hz))).differentiableAt (by simp)).hasFDerivAt
    simpa [g, J, A] using (hasFDerivAt_fst (p := (a z, z))).prodMk (hq'.clm_apply hD)
  have hJi : Function.Injective J := by
    intro p q h
    have hp' := congrArg (Prod.fst : E3 × E2 → E3) h
    have hp : p.1 = q.1 := hp'
    have hq' : A.adjoint (A p.2 - p.1) = A.adjoint (A q.2 - q.1) := congrArg (Prod.snd : E3 × E2 → E2) h
    rw [hp, map_sub, map_sub] at hq'
    have hab : A.adjoint (A p.2) = A.adjoint (A q.2) := by
      simpa using congrArg (fun v : E2 => v + A.adjoint q.1) hq'
    have hpart := (ContinuousLinearMap.adjoint_comp_self_injective_iff A).2 hi hab
    exact Prod.ext hp hpart
  have hunit : IsUnit (fderiv ℝ g (a z, z)) := by
    rw [hgd.fderiv, ContinuousLinearMap.isUnit_iff_bijective]
    exact ⟨hJi, (LinearMap.injective_iff_surjective (f := J.toLinearMap)).mp hJi⟩
  simpa [g] using inversePatch hU hz hg hunit

private theorem retractNearOfGood {S : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S] {f : S → E3}
    (hf : IsImmersion f ∧ Function.Injective f) : RetractsNear f := by
  obtain ⟨p, hp, hmin, hlim⟩ := nearestChoice hf.1.1.continuous hf.2
  have around (x : S) : ∃ W : Set E3, IsOpen W ∧ f x ∈ W ∧
      ContMDiffOn (𝓘(ℝ, E3)) (𝓘(ℝ, E2)) ∞ p W := by
    let c := chartAt E2 x
    let a := f ∘ c.symm
    have hx : x ∈ c.source := mem_chart_source E2 x
    have hz : c x ∈ c.target := c.map_source hx
    obtain ⟨ha, hi⟩ := chartRank hf.1 x
    have hax : a (c x) = f x := congrArg f (c.left_inv hx)
    obtain ⟨Q, V, hQ, hQs, hV, hVx, hVt, hVd⟩ :=
      normStationaryInverse c.open_target hz ha hi
    change (a (c x), c x) ∈ Q.source at hQs
    change (a (c x), 0) ∈ V at hVx
    rw [hax] at hQs hVx
    have hstat (u : E3) (hu : p u ∈ c.source) :
        (fderiv ℝ a (c (p u))).adjoint (a (c (p u)) - u) = 0 := by
      have hcu : c (p u) ∈ c.target := c.map_source hu
      apply nearestStationary
        ((ha.contDiffAt (c.open_target.mem_nhds hcu)).differentiableAt (by simp))
      have hne : ∀ᶠ v in 𝓝 (c (p u)), v ∈ c.target := c.open_target.mem_nhds hcu
      apply hne.mono
      intro v _
      change ‖a (c (p u)) - u‖ ^ 2 ≤ ‖a v - u‖ ^ 2
      have hn := hmin u (c.symm v)
      rw [dist_comm u, dist_comm u, dist_eq_norm, dist_eq_norm] at hn
      have heu : a (c (p u)) = f (p u) := congrArg f (c.left_inv hu)
      rw [heu]
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hps : ∀ᶠ y in 𝓝 (f x), p y ∈ c.source :=
      hlim x (c.open_source.mem_nhds hx)
    have hchart : Tendsto (fun y : E3 => c (p y)) (𝓝 (f x)) (𝓝 (c x)) :=
      (c.continuousOn.continuousAt (c.open_source.mem_nhds hx)).tendsto.comp (hlim x)
    have hpair : Tendsto (fun y : E3 => (y, c (p y))) (𝓝 (f x)) (𝓝 (f x, c x)) :=
      tendsto_id.prodMk_nhds hchart
    have hsource : ∀ᶠ y in 𝓝 (f x), (y, c (p y)) ∈ Q.source :=
      hpair (Q.open_source.mem_nhds hQs)
    have hzero : Continuous (fun y : E3 => (y, (0 : E2))) := by fun_prop
    have htar : ∀ᶠ y in 𝓝 (f x), (y, (0 : E2)) ∈ V :=
      hzero.continuousAt.tendsto (hV.mem_nhds hVx)
    let q : E3 → E2 := fun y => (Q.symm (y, 0)).2
    have he : ∀ᶠ y in 𝓝 (f x), p y ∈ c.source ∧ (y, (0 : E2)) ∈ V ∧ q y = c (p y) := by
      filter_upwards [hps, hsource, htar] with y hys hyo hyv
      refine ⟨hys, hyv, ?_⟩
      have hEq : Q (y, c (p y)) = (y, 0) := by
        rw [hQ]
        exact Prod.ext rfl (hstat y hys)
      rw [show q y = (Q.symm (y, 0)).2 from rfl, ← hEq, Q.left_inv hyo]
    let W := interior {y | p y ∈ c.source ∧ (y, (0 : E2)) ∈ V ∧ q y = c (p y)}
    refine ⟨W, isOpen_interior, mem_interior_iff_mem_nhds.2 he, ?_⟩
    have hlift : MapsTo (fun y : E3 => (y, (0 : E2))) W V :=
      fun y hy => (interior_subset hy).2.1
    have hq : ContDiffOn ℝ ∞ q W := by
      have h : ContDiff ℝ ∞ (fun y : E3 => (y, (0 : E2))) := by fun_prop
      exact contDiff_snd.comp_contDiffOn (hVd.comp h.contDiffOn hlift)
    have htarget : MapsTo q W c.target := by
      intro y hy
      have h := interior_subset hy
      change p y ∈ c.source ∧ (y, (0 : E2)) ∈ V ∧ q y = c (p y) at h
      rw [h.2.2]
      exact c.map_source h.1
    have hcs : ContMDiffOn (𝓘(ℝ, E2)) (𝓘(ℝ, E2)) ∞ c.symm c.target :=
      contMDiffOn_chart_symm
    refine (hcs.comp hq.contMDiffOn htarget).congr (fun y hy => ?_)
    have heq := interior_subset hy
    change p y ∈ c.source ∧ (y, (0 : E2)) ∈ V ∧ q y = c (p y) at heq
    exact ((congrArg c.symm heq.2.2).trans (c.left_inv heq.1)).symm
  choose W hW hx hpd using around
  refine ⟨⋃ x, W x, p, isOpen_iUnion hW, ?_, hp,
    (contMDiffOn_iUnion_iff_of_isOpen hW).2 hpd⟩
  rintro _ ⟨x, rfl⟩
  exact mem_iUnion.mpr ⟨x, hx x⟩

end OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H2

open OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro S _ _ _ _ _ _ _ f hi hf
  exact retractNearOfGood ⟨hi, hf⟩
