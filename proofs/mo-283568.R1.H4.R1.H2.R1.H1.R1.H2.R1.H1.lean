import OMAReductions.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! The solid extension of a spherical Laplacian eigenfunction is harmonic off the origin. -/

namespace OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1

open OMA.S_mo_283568 InnerProductSpace Filter Set Metric
open scoped ContDiff Topology RealInnerProductSpace

private lemma punctured_nhds {x : E3} (hx : x ≠ 0) :
    ({0}ᶜ : Set E3) ∈ 𝓝 x :=
  isOpen_compl_singleton.mem_nhds hx

private lemma sphere_norm (x : S2) : ‖(x : E3)‖ = 1 := by
  simpa using x.property

private lemma sphere_ne_zero (x : S2) : (x : E3) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [sphere_norm]; exact one_ne_zero)

private lemma eval_smooth {s : Set E3} {v : Fin 3 → E3 → ℝ}
    (hv : ∀ k, ContDiffOn ℝ 2 (v k) s) (P : MvPolynomial (Fin 3) ℝ) :
    ContDiffOn ℝ 2 (fun y => MvPolynomial.eval (fun k => v k y) P) s := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiffOn_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p n hp => simpa using hp.mul (hv n)

private lemma radial_smooth (P : MvPolynomial (Fin 3) ℝ) :
    ContDiffOn ℝ 2 (radialExtend (fun x : S2 => MvPolynomial.eval (fun k => (x : E3) k) P))
      ({0}ᶜ : Set E3) := by
  have h : ContDiffOn ℝ 2 (fun y : E3 =>
      MvPolynomial.eval (fun k => ‖y‖⁻¹ * y k) P) {0}ᶜ := by
    refine eval_smooth (fun k => ?_) P
    refine ContDiffOn.mul (ContDiffOn.inv ?_ ?_)
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn
    · exact fun y hy => (contDiffAt_norm ℝ hy).contDiffWithinAt
    · exact fun y hy => norm_ne_zero_iff.mpr hy
  refine h.congr fun y hy => ?_
  unfold radialExtend
  rw [dif_neg (show ¬ y = 0 from hy)]
  simp

private lemma radial_homogeneous (u : S2 → ℝ) {c : ℝ} (hc : 0 < c) (y : E3) :
    radialExtend u (c • y) = radialExtend u y := by
  by_cases hy : y = 0
  · rw [hy, smul_zero]
  unfold radialExtend
  rw [dif_neg (smul_ne_zero hc.ne' hy), dif_neg hy]
  congr 1
  apply Subtype.ext
  change ‖c • y‖⁻¹ • (c • y) = ‖y‖⁻¹ • y
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1
  have := norm_ne_zero_iff.mpr hy
  field_simp

private lemma radial_value (u : S2 → ℝ) (x : S2) : radialExtend u x = u x := by
  unfold radialExtend
  rw [dif_neg (sphere_ne_zero x)]
  congr 1
  apply Subtype.ext
  simp [sphere_norm]

private noncomputable def dir (f : E3 → ℝ) (v x : E3) : ℝ := fderiv ℝ f x v

private lemma dir_mul {f g : E3 → ℝ} {x v : E3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir (fun y => f y * g y) v x = dir f v x * g x + f x * dir g v x := by
  change (fderiv ℝ (f * g) x) v = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [dir, mul_comm, add_comm]

private lemma dir_diff {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x) (v : E3) :
    DifferentiableAt ℝ (dir f v) x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact hd.clm_apply (differentiableAt_const v)

private lemma dir_dir_mul {f g : E3 → ℝ} {x v : E3}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    dir (dir (fun y => f y * g y) v) v x =
      dir (dir f v) v x * g x + 2 * dir f v x * dir g v x + f x * dir (dir g v) v x := by
  have hn : dir (fun y => f y * g y) v =ᶠ[𝓝 x]
      fun y => dir f v y * g y + f y * dir g v y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hy hz
    exact dir_mul (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  have hf' := hf.differentiableAt (by norm_num)
  have hg' := hg.differentiableAt (by norm_num)
  have hdf := dir_diff hf v
  have hdg := dir_diff hg v
  have hadd : dir (fun y => dir f v y * g y + f y * dir g v y) v x =
      dir (fun y => dir f v y * g y) v x + dir (fun y => f y * dir g v y) v x := by
    let a : E3 → ℝ := fun y => dir f v y * g y
    let b : E3 → ℝ := fun y => f y * dir g v y
    change (fderiv ℝ (a + b) x) v = (fderiv ℝ a x) v + (fderiv ℝ b x) v
    rw [fderiv_add (show DifferentiableAt ℝ a x from hdf.mul hg')
      (show DifferentiableAt ℝ b x from hf'.mul hdg)]
    rfl
  change fderiv ℝ (dir (fun y => f y * g y) v) x v = _
  rw [hn.fderiv_eq]
  change dir (fun y => dir f v y * g y + f y * dir g v y) v x = _
  rw [hadd, dir_mul hdf hg', dir_mul hf' hdg]
  ring

private lemma dir_radial (u : S2 → ℝ) {x : E3}
    (hx : DifferentiableAt ℝ (radialExtend u) x) : dir (radialExtend u) x x = 0 := by
  have ha : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hc := hx.hasFDerivAt.comp_hasDerivAt_of_eq 1 ha (one_smul ℝ x).symm
  have hn : (fun t : ℝ => radialExtend u (t • x)) =ᶠ[𝓝 (1 : ℝ)] fun _ => radialExtend u x := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact radial_homogeneous u ht x
  have he := hc.deriv
  change deriv (fun t : ℝ => radialExtend u (t • x)) 1 = _ at he
  rw [hn.deriv_eq, deriv_const] at he
  simpa [dir] using he.symm

private noncomputable def radPow (p : ℝ) (x : E3) : ℝ := (‖x‖ ^ 2) ^ p

private lemma radPow_nat (l : ℕ) (x : E3) :
    radPow ((l : ℝ) / 2) x = ‖x‖ ^ l := by
  unfold radPow
  calc
    _ = ‖x‖ ^ ((2 : ℝ) * ((l : ℝ) / 2)) := by
      rw [Real.rpow_mul (norm_nonneg x), Real.rpow_two]
    _ = _ := by rw [show (2 : ℝ) * ((l : ℝ) / 2) = (l : ℝ) by ring, Real.rpow_natCast]

private lemma radPow_smooth (l : ℕ) {x : E3} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (radPow ((l : ℝ) / 2)) x := by
  rw [show radPow ((l : ℝ) / 2) = (fun z : E3 => ‖z‖ ^ l) from funext (radPow_nat l)]
  exact (contDiffAt_norm ℝ hx).pow l

private lemma dir_radPow (p : ℝ) {x : E3} (hx : x ≠ 0) (v : E3) :
    dir (radPow p) v x = (2 * p) * radPow (p - 1) x * ⟪x, v⟫ := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := p) (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))
  unfold dir radPow
  rw [h.fderiv]
  simp
  ring

private lemma dir_dir_radPow (p : ℝ) {x : E3} (hx : ‖x‖ = 1) (v : E3) :
    dir (dir (radPow p) v) v x = (2 * p) * (2 * p - 2) * ⟪x, v⟫ ^ 2 +
      (2 * p) * ‖v‖ ^ 2 := by
  have hx' : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have he : dir (radPow p) v =ᶠ[𝓝 x]
      fun y => (2 * p) * (radPow (p - 1) y * ⟪y, v⟫) := by
    filter_upwards [punctured_nhds hx'] with y hy
    rw [dir_radPow p (show y ≠ 0 from hy)]
    ring
  have hr := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := p - 1) (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx')))
  have hi : HasFDerivAt (fun y : E3 => ⟪y, v⟫) (innerSL ℝ v) x := by
    convert (innerSL ℝ v).hasFDerivAt using 1
    funext y
    exact real_inner_comm v y
  have hd : HasFDerivAt (fun y => (2 * p) * (radPow (p - 1) y * ⟪y, v⟫)) _ x :=
    (hr.mul hi).const_mul (2 * p)
  change fderiv ℝ (dir (radPow p) v) x v = _
  rw [he.fderiv_eq, hd.fderiv]
  simp [hx]
  ring

private lemma dir_dir_eq {f : E3 → ℝ} {x v : E3} (hf : ContDiffAt ℝ 2 f x) :
    dir (dir f v) v x = iteratedFDeriv ℝ 2 f x ![v, v] := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  rw [iteratedFDeriv_two_apply]
  unfold dir
  simpa using congrArg (fun L : E3 →L[ℝ] ℝ => L v) h.fderiv

private noncomputable def e : OrthonormalBasis (Fin 3) ℝ E3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ

private lemma lap_dir {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x) :
    Laplacian.laplacian f x = ∑ i, dir (dir f (e i)) (e i) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  simp_rw [dir_dir_eq hf]

private lemma lap_radial (u : S2 → ℝ) (x : S2)
    (hf : ContDiffAt ℝ 2 (radialExtend u) (x : E3)) :
    Laplacian.laplacian (radialExtend u) x = sphereLaplacian u x := by
  rw [lap_dir hf]
  unfold sphereLaplacian
  simp [e, EuclideanSpace.basisFun_apply, basisVec3, dir, partialDeriv3] <;> rfl

private noncomputable def solid (l : ℕ) (u : S2 → ℝ) (x : E3) : ℝ :=
  ‖x‖ ^ l * radialExtend u x

private lemma solid_smooth {l : ℕ} {u : S2 → ℝ} {x : E3} (hx : x ≠ 0)
    (hf : ContDiffAt ℝ 2 (radialExtend u) x) : ContDiffAt ℝ 2 (solid l u) x :=
  ((contDiffAt_norm ℝ hx).pow l).mul hf

private lemma solid_lap_unit (l : ℕ) (u : S2 → ℝ) (x : S2)
    (hg : ContDiffAt ℝ 2 (radialExtend u) (x : E3))
    (heig : sphereLaplacian u x = -((l : ℝ) * ((l : ℝ) + 1)) * u x) :
    Laplacian.laplacian (solid l u) x = 0 := by
  let y : E3 := x
  let g := radialExtend u
  let p : ℝ := (l : ℝ) / 2
  have hn : ‖y‖ = 1 := sphere_norm x
  have hne : y ≠ 0 := sphere_ne_zero x
  have hpow : solid l u = fun z => radPow p z * g z := by
    funext z
    rw [solid, show radPow p z = ‖z‖ ^ l from radPow_nat l z]
  have hr : ContDiffAt ℝ 2 (radPow p) y := radPow_smooth l hne
  have hval : radPow p y = 1 := by simp [radPow, hn]
  have hfirst (v : E3) : dir (radPow p) v y = (l : ℝ) * ⟪y, v⟫ := by
    rw [dir_radPow p hne]
    simp only [radPow, hn, one_pow, Real.one_rpow, mul_one, p]
    ring
  have hsecond (v : E3) :
      dir (dir (radPow p) v) v y =
        (l : ℝ) * ((l : ℝ) - 2) * ⟪y, v⟫ ^ 2 + (l : ℝ) * ‖v‖ ^ 2 := by
    rw [dir_dir_radPow p hn]
    dsimp [p]
    ring
  have hcross : (∑ i, ⟪y, e i⟫ * dir g (e i) y) = 0 := by
    have hh := congrArg (fun z => fderiv ℝ g y z) (e.sum_repr' y)
    change fderiv ℝ g y (∑ i, ⟪e i, y⟫ • e i) = _ at hh
    simp only [map_sum, map_smul, smul_eq_mul] at hh
    have hc (i : Fin 3) : ⟪y, e i⟫ = ⟪e i, y⟫ := real_inner_comm (e i) y
    simp_rw [hc, dir]
    exact hh.trans (dir_radial u (hg.differentiableAt (by norm_num)))
  have hsum : (∑ i, ⟪y, e i⟫ ^ 2) = 1 := by
    rw [e.sum_sq_inner_left, hn, one_pow]
  have hb (i : Fin 3) : ‖e i‖ = 1 := e.orthonormal.norm_eq_one i
  have hs (i : Fin 3) :
      dir (dir (solid l u) (e i)) (e i) y =
        ((l : ℝ) * ((l : ℝ) - 2) * g y) * ⟪y, e i⟫ ^ 2 + (l : ℝ) * g y +
          (2 * (l : ℝ)) * (⟪y, e i⟫ * dir g (e i) y) +
          dir (dir g (e i)) (e i) y := by
    rw [hpow, dir_dir_mul hr hg, hfirst, hsecond, hval, hb]
    ring
  rw [lap_dir (solid_smooth hne hg)]
  change (∑ i, dir (dir (solid l u) (e i)) (e i) y) = 0
  simp_rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hcross]
  rw [← lap_dir hg, lap_radial u x hg, heig]
  have hu : g y = u x := radial_value u x
  simp [hu]
  ring

private lemma solid_scale (l : ℕ) (u : S2 → ℝ) {c : ℝ} (hc : 0 < c) :
    (fun z => solid l u (c • z)) = c ^ l • solid l u := by
  funext z
  simp [solid, norm_smul, Real.norm_of_nonneg hc.le, radial_homogeneous u hc,
    mul_pow, mul_assoc]

private lemma dir_comp_smul (f : E3 → ℝ) (c : ℝ) (v : E3) :
    dir (fun z => f (c • z)) v = fun z => c * dir f v (c • z) := by
  funext z
  unfold dir
  rw [fderiv_comp_smul]
  rfl

private lemma dir_const_smul (f : E3 → ℝ) (c : ℝ) (v : E3) :
    dir (c • f) v = c • dir f v := by
  funext z
  unfold dir
  rw [fderiv_const_smul_field (𝕜 := ℝ)]
  rfl

private lemma dir_dir_comp_smul (f : E3 → ℝ) (c : ℝ) (v x : E3) :
    dir (dir (fun z => f (c • z)) v) v x = c ^ 2 * dir (dir f v) v (c • x) := by
  rw [dir_comp_smul]
  change dir (c • (fun z => dir f v (c • z))) v x = _
  rw [dir_const_smul, dir_comp_smul]
  simp [pow_two, mul_assoc]

private lemma solid_lap (l : ℕ) (u : S2 → ℝ)
    (hg : ContDiffOn ℝ 2 (radialExtend u) ({0}ᶜ : Set E3))
    (heig : ∀ x : S2, sphereLaplacian u x = -((l : ℝ) * ((l : ℝ) + 1)) * u x)
    {y : E3} (hy : y ≠ 0) : Laplacian.laplacian (solid l u) y = 0 := by
  let c := ‖y‖
  have hc : 0 < c := norm_pos_iff.mpr hy
  let x : S2 := ⟨c⁻¹ • y, by
    rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hc.ne'⟩
  have hxy : c • (x : E3) = y := by
    change c • (c⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hxg := hg.contDiffAt (punctured_nhds (sphere_ne_zero x))
  have hyg := hg.contDiffAt (punctured_nhds hy)
  have hunit := solid_lap_unit l u x hxg (heig x)
  have h := calc
    c ^ 2 * Laplacian.laplacian (solid l u) y =
        ∑ i, dir (dir (fun z => solid l u (c • z)) (e i)) (e i) x := by
      rw [lap_dir (solid_smooth hy hyg), Finset.mul_sum]
      simp_rw [dir_dir_comp_smul, hxy]
    _ = c ^ l * Laplacian.laplacian (solid l u) x := by
      rw [solid_scale l u hc, lap_dir (solid_smooth (sphere_ne_zero x) hxg)]
      simp_rw [dir_const_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [hunit, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hc.ne')

open OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1 in
theorem solution_aux : H1 := by
  intro l u hu heig
  obtain ⟨P, rfl⟩ := hu
  intro y hy
  have hg := radial_smooth P
  refine ⟨solid_smooth hy (hg.contDiffAt (punctured_nhds hy)), ?_⟩
  filter_upwards [punctured_nhds hy] with z hz
  exact solid_lap l _ hg heig hz

end OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 :=
  OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1.solution_aux
