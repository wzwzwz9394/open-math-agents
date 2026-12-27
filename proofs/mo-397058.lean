import OMAStatements.S_mo_397058
import Mathlib

-- Problem: Are solutions to this elliptic PDE uniformly bounded in $\mathbb{R}^n$?
-- Upstream: formal-conjectures statements/mo-397058.lean:0 (declaration OMA.S_mo_397058.main)

open OMA.S_mo_397058 MeasureTheory InnerProductSpace Set Filter
open scoped Topology ENNReal

namespace OMA

noncomputable def ob (n : ℕ) : OrthonormalBasis (Fin n) ℝ (Space n) := EuclideanSpace.basisFun (Fin n) ℝ
noncomputable def trlap {n : ℕ} (φ : Space n → ℝ) (x : Space n) : ℝ :=
  ∑ i, fderiv ℝ (fun y => fderiv ℝ φ y (ob n i)) x (ob n i)

theorem integrable_test {n : ℕ} {f g : Space n → ℝ} (hf : LocallyIntegrable f volume)
    (hg : Continuous g) (hc : HasCompactSupport g) : Integrable (fun y => f y * g y) volume := by
  simpa [mul_comm, smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport hg hc

theorem weak_lap {n : ℕ} {u ρ : Space n → ℝ} {du : Space n → Space n} {lam : ℝ}
    {φ : Space n → ℝ} (hφ : IsTest φ) (hu : LocallyIntegrable u volume) (hd : LocallyIntegrable du volume)
    (hg : HasWeakGradient u du)
    (he : (∫ x, inner ℝ (du x) (gradient φ x)) = lam * ∫ x, ρ x * u x * φ x) :
    (∫ x, u x * trlap φ x) = -(lam * ∫ x, ρ x * u x * φ x) := by
  classical
  obtain ⟨hs,hc⟩ := hφ
  let b := ob n
  let ψ := fun i (x : Space n) => fderiv ℝ φ x (b i)
  have hcs (g : Space n → ℝ) (h : HasCompactSupport g) (v : Space n) :
      HasCompactSupport (fun x => fderiv ℝ g x v) := by
    apply (h.fderiv ℝ).mono
    intro x hx hz
    exact hx (by change fderiv ℝ g x v = 0; rw [hz]; rfl)
  have hψ : ∀ i, IsTest (ψ i) := fun i =>
    ⟨hs.fderiv_right (by simp) |>.clm_apply contDiff_const, hcs φ hc (b i)⟩
  have hinner (x : Space n) : inner ℝ (du x) (gradient φ x) =
      ∑ i, inner ℝ (du x) (b i) * ψ i x := by
    conv_lhs => rw [← b.sum_repr (gradient φ x)]
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_smul_right, OrthonormalBasis.repr_apply_apply, mul_comm]
    unfold ψ
    congr 1
    unfold gradient
    rw [real_inner_comm]
    change (toDual ℝ (Space n) ((toDual ℝ (Space n)).symm (fderiv ℝ φ x))) (b i) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [← he, show trlap φ = fun x => ∑ i, fderiv ℝ (ψ i) x (b i) from rfl]
  simp_rw [hinner, Finset.mul_sum]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl (fun i _ => hg (b i) (ψ i) (hψ i))
  · intro i _
    apply integrable_test _ (hψ i).1.continuous (hψ i).2
    have H := (innerSL ℝ (b i)).locallyIntegrableOn_comp (hd.locallyIntegrableOn univ)
    exact (locallyIntegrableOn_univ.mp H).congr (ae_of_all _ (fun x => by
      simp only [Function.comp_apply, innerSL_apply_apply]; exact real_inner_comm (du x) (b i)))
  · intro i _
    have hc' : ContDiff ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ (ψ i)) := (hψ i).1.fderiv_right (by simp)
    exact integrable_test hu (hc'.continuous.clm_apply continuous_const) (hcs _ (hψ i).2 _)

noncomputable def rad {n : ℕ} (x y : Space n) : ℝ := inner ℝ (y - x) (y - x)

theorem rad_eq {n : ℕ} (x y : Space n) : rad x y = dist y x ^ 2 := by
  rw [rad, dist_eq_norm, real_inner_self_eq_norm_sq]

theorem rad_smooth {n : ℕ} (x : Space n) : ContDiff ℝ (↑(⊤ : ℕ∞)) (rad x) :=
  (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)

theorem rad_deriv {n : ℕ} (x y : Space n) :
    HasFDerivAt (rad x) ((2 : ℝ) • innerSL ℝ (y - x)) y := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
  have z : HasFDerivAt (rad x) _ y := h.inner ℝ h
  convert z using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id]
  rw [fderivInnerCLM_apply, real_inner_comm v (y - x), two_mul]

theorem radial_lap {n : ℕ} (χ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ) (x y : Space n) :
    trlap (fun z => χ (rad x z)) y = 2 * n * deriv χ (rad x y) + 4 * rad x y * deriv (deriv χ) (rad x y) := by
  classical
  have hd := hχ.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hd' := hχ.differentiable_deriv_two
  have d₁ (i : Fin n) : (fun z => fderiv ℝ (fun z => χ (rad x z)) z (ob n i)) =
      fun z => deriv χ (rad x z) * (2 * inner ℝ (z - x) (ob n i)) := by
    funext z
    change fderiv ℝ (χ ∘ rad x) z _ = _
    rw [((hd _).hasDerivAt.comp_hasFDerivAt z (rad_deriv x z)).fderiv]
    rfl
  have d₂ (i : Fin n) : fderiv ℝ (fun z => deriv χ (rad x z) * (2 * inner ℝ (z - x) (ob n i))) y (ob n i) =
      deriv (deriv χ) (rad x y) * (4 * (inner ℝ (y - x) (ob n i))^2) + 2 * deriv χ (rad x y) := by
    have hi : HasFDerivAt (fun z : Space n => inner ℝ (z - x) (ob n i)) (innerSL ℝ (ob n i)) y := by
      simpa only [Function.comp_def, id, innerSL_apply_apply, real_inner_comm (ob n i), ContinuousLinearMap.comp_id] using
        (innerSL ℝ (ob n i)).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x)
    have H : HasFDerivAt (fun z => deriv χ (rad x z) * (2 * inner ℝ (z - x) (ob n i))) _ y :=
      ((hd' _).hasDerivAt.comp_hasFDerivAt y (rad_deriv x y)).mul (hi.const_mul 2)
    rw [H.fderiv]
    have hbb : inner ℝ (ob n i) (ob n i) = 1 := by rw [real_inner_self_eq_norm_sq, (ob n).orthonormal.1 i]; norm_num
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp_apply, innerSL_apply_apply, hbb]
    ring
  simp_rw [trlap, d₁, d₂, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hb := (ob n).sum_sq_inner_right (y - x)
  simp_rw [real_inner_comm (y - x) ((ob n) _)] at *
  rw [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, rad, real_inner_self_eq_norm_sq]
  ring

-- Radial averaging kernels, with their scale derivative a spatial Laplacian.
noncomputable def zb (s : ℝ) : ℝ := expNegInvGlue (1 - s)
noncomputable def kb (s : ℝ) : ℝ := -2 * deriv zb s

theorem zb_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) zb := expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

theorem zb_zero {s : ℝ} (hs : 1 ≤ s) : zb s = 0 := expNegInvGlue.zero_of_nonpos (by linarith)

theorem zb_deriv (s : ℝ) (hs : s < 1) : deriv zb s = -(zb s / (1-s)^2) := by
  have h : HasDerivAt (fun t => Real.exp (-(1 - t)⁻¹)) _ s := ((((hasDerivAt_id s).const_sub 1).inv (by linarith : 1 - s ≠ 0)).neg.exp)
  have eq : zb =ᶠ[𝓝 s] fun t => Real.exp (-(1 - t)⁻¹) := by
    filter_upwards [gt_mem_nhds hs] with t ht
    exact if_neg (by linarith : ¬ (1-t ≤ 0))
  rw [Filter.EventuallyEq.deriv_eq eq, h.deriv]
  simp [zb, expNegInvGlue, show ¬ 1-s ≤ 0 by linarith, div_eq_mul_inv]

theorem kb_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) kb :=
  contDiff_const.mul (contDiff_infty_iff_deriv.mp zb_smooth).2

theorem kb_zero {s : ℝ} (hs : 1 ≤ s) : kb s = 0 := by
  have h : HasDerivWithinAt zb 0 (Ici s) s := by
    refine (hasDerivWithinAt_const s (Ici s) (0 : ℝ)).congr ?_ ?_
    · intro t ht
      exact zb_zero (hs.trans ht)
    · exact zb_zero hs
  have h' : HasDerivWithinAt zb (deriv zb s) (Ici s) s :=
    (zb_smooth.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt
  rw [kb, ← h'.derivWithin (uniqueDiffWithinAt_Ici s), h.derivWithin (uniqueDiffWithinAt_Ici s), mul_zero]

theorem kb_pos {s : ℝ} (h : s < 1) : 0 < kb s := by
  rw [kb, zb_deriv s h, show (-2 : ℝ) * -(zb s / (1-s)^2) = 2 * (zb s / (1-s)^2) by ring]
  exact mul_pos (by norm_num) (div_pos (expNegInvGlue.pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith)))

theorem kb_nonneg (s : ℝ) : 0 ≤ kb s := by
  rcases lt_or_ge s 1 with h|h
  · exact (kb_pos h).le
  · rw [kb_zero h]

theorem zb_le (s : ℝ) : zb s ≤ 1 := by
  rcases lt_or_ge s 1 with h|h
  · rw [zb, expNegInvGlue, if_neg (by linarith : ¬ 1 - s ≤ 0)]
    exact (Real.exp_le_exp.mpr (neg_nonpos.mpr (inv_nonneg.mpr (by linarith)))).trans_eq Real.exp_zero
  · rw [zb_zero h]; norm_num

noncomputable def K {n : ℕ} (t : ℝ) (x y : Space n) : ℝ := t ^ (-(n : ℤ)) * kb (rad x y / t^2)
noncomputable def L {n : ℕ} (t : ℝ) (x y : Space n) : ℝ := t * t ^ (-(n : ℤ)) * zb (rad x y / t^2)
noncomputable def Kd {n : ℕ} (t : ℝ) (x y : Space n) : ℝ :=
  -(n : ℝ) * t ^ (-(n : ℤ)) / t * kb (rad x y / t^2) +
  t ^ (-(n : ℤ)) * (-2 * deriv (deriv zb) (rad x y / t^2) * (-(rad x y * (2*t)) / (t^2)^2))

theorem kernel_deriv {n : ℕ} (x y : Space n) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t => K t x y) (Kd t x y) t ∧ Kd t x y = trlap (L t x) y := by
  let a : ℝ := t ^ (-(n : ℤ))
  let q : ℝ := rad x y
  have hs := zb_smooth
  have hsd := hs.differentiable (by simp)
  have hs' := (contDiff_infty_iff_deriv.mp hs).2
  have hsd' := hs'.differentiable (by simp)
  have hz (s : ℝ) : HasDerivAt zb (deriv zb s) s := (hsd s).hasDerivAt
  have hz' (s : ℝ) : HasDerivAt (deriv zb) (deriv (deriv zb) s) s := (hsd' s).hasDerivAt
  have hk (s : ℝ) : HasDerivAt kb (-2 * deriv (deriv zb) s) s := (hz' s).const_mul (-2)
  have hq : HasDerivAt (fun r => q / r^2) (-(q * (2*t)) / (t^2)^2) t := by
    convert (hasDerivAt_const t q).div ((hasDerivAt_id t).pow 2) (pow_ne_zero _ ht.ne') using 1 <;> first | rfl | simp
  have hpow : HasDerivAt (fun r : ℝ => r ^ (-(n : ℤ))) (-(n : ℝ) * a / t) t := by
    have h := hasDerivAt_zpow (-(n : ℤ)) (x := t) (Or.inl ht.ne')
    convert h using 1 <;> first | rfl | simp [a, zpow_sub_one₀ ht.ne', div_eq_mul_inv, mul_assoc]
  have hinner := (hk (q / t^2)).comp t hq
  refine ⟨hpow.mul hinner, ?_⟩
  unfold L
  have hs'' : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun s => t * a * zb (s / t^2)) :=
    contDiff_const.mul (hs.comp (contDiff_id.div_const (t^2)))
  have htwo : (2 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  rw [radial_lap (fun s => t * a * zb (s / t^2)) (hs''.of_le htwo) x y]
  have d (s : ℝ) : HasDerivAt (fun s => t * a * zb (s / t^2)) (t * a * (deriv zb (s/t^2) / t^2)) s := by
    convert ((hz (s/t^2)).comp s ((hasDerivAt_id s).div_const (t^2))).const_mul (t*a) using 1 <;> first | rfl | simp [div_eq_mul_inv]
  have d' : HasDerivAt (fun s => t * a * (deriv zb (s/t^2) / t^2))
      (t * a * ((deriv (deriv zb) (q/t^2) / t^2) / t^2)) q := by
    convert ((((hz' (q/t^2)).comp q ((hasDerivAt_id q).div_const (t^2))).div_const (t^2)).const_mul (t*a)) using 1 <;> first | rfl | simp [div_eq_mul_inv]
  rw [show deriv (fun s => t * a * zb (s / t^2)) = _ from funext (fun s => (d s).deriv), d'.deriv]
  dsimp [Kd, kb, a, q]
  field_simp <;> ring

theorem Kd_cont {n : ℕ} (x : Space n) :
    ContinuousOn (fun p : ℝ × Space n => Kd p.1 x p.2) (Ioi 0 ×ˢ univ) := by
  have hp (p : ℝ × Space n) (h : p ∈ (Ioi (0:ℝ) ×ˢ (univ : Set (Space n)))) : p.1 ≠ 0 := (show 0 < p.1 from h.1).ne'
  have h1 : ContinuousOn (fun p : ℝ × Space n => p.1 ^ (-(n:ℤ))) (Ioi 0 ×ˢ univ) := by
    simp only [zpow_neg, zpow_natCast]
    exact (continuous_fst.pow n).continuousOn.inv₀ (fun p h => pow_ne_zero _ (hp p h))
  have hr : Continuous (fun p : ℝ × Space n => rad x p.2) := (rad_smooth x).continuous.comp continuous_snd
  have hq := hr.continuousOn.div (continuous_fst.pow 2).continuousOn (fun p h => pow_ne_zero _ (hp p h))
  have hs' := (contDiff_infty_iff_deriv.mp zb_smooth).2
  have hdd : Continuous (deriv (deriv zb)) := (contDiff_infty_iff_deriv.mp hs').2.continuous
  exact (((continuousOn_const.mul h1).div continuous_fst.continuousOn hp).mul (kb_smooth.continuous.comp_continuousOn hq)).add
    (h1.mul ((continuousOn_const.mul (hdd.comp_continuousOn hq)).mul
      ((hr.mul (continuous_const.mul continuous_fst)).neg.continuousOn.div ((continuous_fst.pow 2).pow 2).continuousOn
        (fun p h => pow_ne_zero _ (pow_ne_zero _ (hp p h))))))

theorem rad_ge {n : ℕ} {t : ℝ} (ht : 0 < t) {x y : Space n} (h : t ≤ dist y x) : 1 ≤ rad x y / t^2 := by
  rw [rad_eq]
  apply (le_div_iff₀ (sq_pos_of_pos ht)).2
  nlinarith

theorem profile_test {n : ℕ} {p : ℝ → ℝ} (hp : ContDiff ℝ (↑(⊤ : ℕ∞)) p)
    (hz : ∀ s ≥ 1, p s = 0) (a t : ℝ) (ht : 0 < t) (x : Space n) :
    IsTest (fun y => a * p (rad x y / t^2)) := by
  refine ⟨contDiff_const.mul (hp.comp ((rad_smooth x).div_const _)), ?_⟩
  apply HasCompactSupport.intro (isCompact_closedBall x t)
  intro y hy
  rw [hz _ (rad_ge ht (lt_of_not_ge hy).le), mul_zero]

theorem dimS (n : ℕ) : Module.finrank ℝ (Space n) = n := by simp [Space]

noncomputable def bv (n : ℕ) : ℝ := volume.real (Metric.ball (0 : Space n) 1)

theorem ball_real {n : ℕ} (x : Space n) (t : ℝ) (ht : 0 < t) :
    volume.real (Metric.closedBall x t) = t ^ n * bv n := by
  rw [Measure.real, Measure.addHaar_closedBall volume x ht.le, dimS, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem scale_formula {n : ℕ} (p : ℝ → ℝ) (t : ℝ) (ht : 0 < t) (x : Space n) :
    (∫ y, t ^ (-(n : ℤ)) * p (rad x y / t^2)) = ∫ y : Space n, p (rad 0 y) := by
  rw [integral_const_mul, ← integral_add_left_eq_self (fun y => p (rad x y / t^2)) x]
  have hx (y : Space n) : rad x (x+y) / t^2 = rad (0 : Space n) (t⁻¹ • y) := by
    simp [rad, norm_smul, abs_of_pos ht, div_eq_mul_inv, mul_pow, mul_comm]
  simp_rw [hx]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun y : Space n => p (rad 0 y)) ht.le, dimS]
  simp [smul_eq_mul, zpow_neg, zpow_natCast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n ht.ne')]

noncomputable def J {n : ℕ} (u : Space n → ℝ) (t : ℝ) (x : Space n) : ℝ := ∫ y, u y * K t x y
noncomputable def km (n : ℕ) : ℝ := ∫ y : Space n, kb (rad 0 y)

theorem kt {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Space n) : IsTest (K t x) :=
  profile_test kb_smooth (fun _ h => kb_zero h) _ _ ht x

theorem ltst {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Space n) : IsTest (L t x) :=
  profile_test zb_smooth (fun _ h => zb_zero h) _ _ ht x

theorem km_pos (n : ℕ) : 0 < km n := by
  have hc : Continuous (fun y : Space n => kb (rad 0 y)) := kb_smooth.continuous.comp (rad_smooth 0).continuous
  have ht := kt (show (0 : ℝ) < 1 by norm_num) (0 : Space n)
  have eq : K 1 (0 : Space n) = fun y => kb (rad 0 y) := by funext y; simp [K]
  apply hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (0 : Space n))
  · rw [← eq]; exact ht.2
  · exact fun y => kb_nonneg _
  · simpa [rad] using (kb_pos (s := 0) (by norm_num)).ne'

theorem knonneg {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Space n) : 0 ≤ K t x y :=
  mul_nonneg (zpow_nonneg ht.le _) (kb_nonneg _)

theorem kzero {n : ℕ} {t : ℝ} (ht : 0 < t) {x y : Space n} (hy : t ≤ dist y x) : K t x y = 0 := by
  rw [K, kb_zero (rad_ge ht hy), mul_zero]

theorem kbd {n : ℕ} {D t : ℝ} (ht : 0 < t) (hD : 0 ≤ D) (hB : ∀ s ∈ Icc (0:ℝ) 1, kb s ≤ D) (x y : Space n) :
    K t x y ≤ D * t ^ (-(n : ℤ)) := by
  by_cases hy : t ≤ dist y x
  · rw [kzero ht hy]; exact mul_nonneg hD (zpow_nonneg ht.le _)
  · unfold K
    rw [mul_comm D]
    apply mul_le_mul_of_nonneg_left _ (zpow_nonneg ht.le _)
    apply hB
    rw [rad_eq]
    refine ⟨by positivity, (div_le_iff₀ (sq_pos_of_pos ht)).2 ?_⟩
    nlinarith [lt_of_not_ge hy, dist_nonneg (x := y) (y := x)]

theorem locnorm {n : ℕ} {u : Space n → ℝ} (hu : LocallyIntegrable u volume) : LocallyIntegrable (fun y => ‖u y‖) volume :=
  locallyIntegrableOn_univ.mp ((hu.locallyIntegrableOn univ).norm)

theorem approx {n : ℕ} {u : Space n → ℝ} (hu : LocallyIntegrable u volume)
    {D : ℝ} (hD : 0 ≤ D) (hB : ∀ s ∈ Icc (0:ℝ) 1, kb s ≤ D) :
    ∀ᵐ x ∂volume, Tendsto (fun t => J u t x) (𝓝[>] 0) (𝓝 (u x * km n)) := by
  let v := Besicovitch.vitaliFamily (volume : Measure (Space n))
  filter_upwards [v.ae_tendsto_average_norm_sub hu] with x hx
  have htend := hx.comp (Besicovitch.tendsto_filterAt volume x)
  have hF (t : ℝ) (ht : 0 < t) : ‖J u t x - u x * km n‖ ≤
      (D * bv n) * (⨍ y in Metric.closedBall x t, ‖u y-u x‖) := by
    have hk := kt ht x
    have htst {v : Space n → ℝ} (hv : LocallyIntegrable v volume) := integrable_test hv hk.1.continuous hk.2
    have hv : LocallyIntegrable (fun y => u y - u x) volume := hu.sub (locallyIntegrable_const (u x))
    calc
      _ = ‖∫ y, (u y-u x) * K t x y‖ := by
        have hs : (∫ y, K t x y) = km n := scale_formula kb t ht x
        rw [J, ← hs]
        simp_rw [sub_mul, integral_sub (htst hu) (htst (locallyIntegrable_const (u x))), integral_const_mul]
      _ ≤ ∫ y, ‖u y-u x‖ * K t x y := by
        refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun y => ?_))
        change ‖(u y-u x) * K t x y‖ = ‖u y-u x‖ * K t x y
        rw [norm_mul, Real.norm_of_nonneg (knonneg ht x y)]
      _ = ∫ y in Metric.closedBall x t, ‖u y-u x‖ * K t x y := by
        apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
        intro y hy
        rw [kzero ht (lt_of_not_ge hy).le, mul_zero]
      _ ≤ ∫ y in Metric.closedBall x t, ‖u y-u x‖ * (D * t ^ (-(n : ℤ))) := by
        have hvi := (locnorm hv).integrableOn_isCompact (isCompact_closedBall x t)
        refine setIntegral_mono_on (htst (locnorm hv)).integrableOn (hvi.mul_const _) Metric.isClosed_closedBall.measurableSet ?_
        intro y hy
        exact mul_le_mul_of_nonneg_left (kbd ht hD hB x y) (norm_nonneg _)
      _ = _ := by
        rw [integral_mul_const, ← measure_smul_setAverage _ measure_closedBall_lt_top.ne, ball_real x t ht]
        simp only [zpow_neg, zpow_natCast, smul_eq_mul]
        field_simp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hzero : Tendsto (fun t : ℝ => (D * bv n) * (⨍ y in Metric.closedBall x t, ‖u y-u x‖)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := D * bv n)).mul htend
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
  have H : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [H] with t ht using hF t ht

theorem avg_diff {n : ℕ} (u : Space n → ℝ) (hu : LocallyIntegrable u volume)
    (x : Space n) (k d : ℝ → Space n → ℝ) (hk : ∀ r, Continuous (k r))
    (hd : ContinuousOn (fun p : ℝ × Space n => d p.1 p.2) (Ioi 0 ×ˢ univ))
    (hz : ∀ r > 0, ∀ y, r < dist y x → k r y = 0)
    (hder : ∀ r > 0, ∀ y, HasDerivAt (fun s => k s y) (d r y) r) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => ∫ y, u y * k s y) (∫ y, u y * d t y) t := by
  let s := Ioo (t/2) (2*t)
  let b := Metric.closedBall x (2*t)
  let μ := (volume : Measure (Space n)).restrict b
  have hs : s ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hp : ∀ r ∈ s, 0 < r := fun r hr => lt_trans (by positivity : 0 < t/2) hr.1
  have hb : IsCompact b := isCompact_closedBall _ _
  have hbm : MeasurableSet b := hb.measurableSet
  have hu₀ : Integrable u μ := hu.integrableOn_isCompact hb
  have hdc : ContinuousOn (fun p : ℝ × Space n => ‖d p.1 p.2‖) (Icc (t/2) (2*t) ×ˢ b) :=
    hd.norm.mono (fun p hp => ⟨lt_of_lt_of_le (by positivity) hp.1.1, mem_univ _⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hb).bddAbove_image hdc
  have hkc (r : ℝ) : AEStronglyMeasurable (fun y => u y * k r y) μ :=
    hu₀.aestronglyMeasurable.mul ((hk r).aestronglyMeasurable)
  have hi : Integrable (fun y => u y * k t y) μ := by
    obtain ⟨D, hD⟩ := hb.bddAbove_image (hk t).norm.continuousOn
    have H := hu₀.bdd_mul (hk t).aestronglyMeasurable (c := D) (by
      filter_upwards [ae_restrict_mem hbm] with y hy using hD ⟨y, hy, rfl⟩)
    simpa only [mul_comm] using H
  have hdct : Continuous (d t) := by
    apply continuousOn_univ.mp
    exact hd.comp (continuous_const.prodMk continuous_id).continuousOn (fun y _ => ⟨ht, mem_univ _⟩)
  have hbound : ∀ᵐ y ∂μ, ∀ r ∈ s, ‖u y * d r y‖ ≤ ‖u y‖ * C := by
    filter_upwards [ae_restrict_mem hbm] with y hy r hr
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left (hC ⟨(r,y), ⟨⟨hr.1.le,hr.2.le⟩, hy⟩, rfl⟩) (norm_nonneg _)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall hkc) hi (hu₀.aestronglyMeasurable.mul hdct.aestronglyMeasurable)
    hbound (hu₀.norm.mul_const C)
    (Eventually.of_forall (fun y r hr => (hder r (hp r hr) y).const_mul (u y)))).2
  have he : (fun r => ∫ y, u y * k r y ∂μ) =ᶠ[𝓝 t] (fun r => ∫ y, u y * k r y) := by
    filter_upwards [hs] with r hr
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [hz r (hp r hr) y (lt_trans hr.2 (lt_of_not_ge hy)), mul_zero]
  have hed : (∫ y, u y * d t y ∂μ) = ∫ y, u y * d t y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hdist : t < dist y x := by have : 2*t < dist y x := lt_of_not_ge hy; linarith
    have eq : (fun r => k r y) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds ht hdist] with r hr using hz r hr.1 y hr.2
    rw [← (hder t ht y).deriv, eq.deriv_eq, deriv_const, mul_zero]
  rw [← hed]
  exact hmain.congr_of_eventuallyEq he.symm

theorem J_deriv {n : ℕ} {u f : Space n → ℝ} (hu : LocallyIntegrable u volume)
    (h : ∀ φ : Space n → ℝ, IsTest φ → (∫ y, u y * trlap φ y) = -∫ y, f y * φ y)
    (x : Space n) (t : ℝ) (ht : 0 < t) : HasDerivAt (fun r => J u r x) (-∫ y, f y * L t x y) t := by
  have H := avg_diff u hu x (fun r => K r x) (fun r => Kd r x)
    (fun _ => continuous_const.mul (kb_smooth.continuous.comp ((rad_smooth x).continuous.div_const _)))
    (Kd_cont x) (fun r hr y hy => kzero hr hy.le) (fun r hr y => (kernel_deriv x y r hr).1) t ht
  have eq (y : Space n) := (kernel_deriv x y t ht).2
  simp_rw [eq] at H
  rw [h _ (ltst ht x)] at H
  exact H

theorem dyadic_step {n : ℕ} {u f : Space n → ℝ} (hu : LocallyIntegrable u volume)
    (hfm : AEStronglyMeasurable f volume) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ y ∂volume, ‖f y‖ ≤ M * ‖u y‖)
    (h : ∀ φ : Space n → ℝ, IsTest φ → (∫ y, u y * trlap φ y) = -∫ y, f y * φ y)
    (t : ℝ) (ht : 0 < t) (x : Space n) :
    ‖J u (t/2) x - J u t x‖ ≤ (M * 2^n * t^2 / t^n) * ∫ y in Metric.closedBall x t, ‖u y‖ := by
  have hd (r : ℝ) (hr : 0 < r) := J_deriv hu h x r hr
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope (fun r => J u r x) (show t/2 < t by linarith)
    (fun r hr => (hd r (lt_of_lt_of_le (by positivity) hr.1)).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (lt_trans (by positivity) hr.1)).differentiableAt.differentiableWithinAt)
  have hs0 : 0 < s := lt_trans (by positivity) hs.1
  rw [(hd s hs0).deriv] at he
  have hi : (∫ y, f y * L s x y) = ∫ y in Metric.closedBall x t, f y * L s x y := by
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
    intro y hy
    rw [L, zb_zero (rad_ge hs0 (le_trans hs.2.le (lt_of_not_ge hy).le)), mul_zero, mul_zero]
  have hcoef : s ^ (-(n : ℤ)) ≤ ((2:ℝ)^n) / t^n := by
    rw [zpow_neg, zpow_natCast, ← one_div, le_div_iff₀ (pow_pos ht _)]
    have hh : t^n ≤ (2*s)^n := pow_le_pow_left₀ ht.le (by linarith [hs.1]) _
    rw [mul_pow] at hh
    rwa [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hs0 _), one_mul]
  have hL (y : Space n) : ‖L s x y‖ ≤ t * (2:ℝ)^n / t^n := by
    have H : 0 ≤ L s x y := mul_nonneg (mul_nonneg hs0.le (zpow_nonneg hs0.le _)) (expNegInvGlue.nonneg _)
    rw [Real.norm_of_nonneg H, L]
    calc
      _ ≤ s * s ^ (-(n : ℤ)) * 1 := mul_le_mul_of_nonneg_left (zb_le _) (by positivity)
      _ ≤ t * ((2:ℝ)^n / t^n) := by rw [mul_one]; exact mul_le_mul hs.2.le hcoef (zpow_nonneg hs0.le _) ht.le
      _ = _ := by ring
  let μ := (volume : Measure (Space n)).restrict (Metric.closedBall x t)
  let c : ℝ := M * (t * (2:ℝ)^n / t^n)
  have hdom : ∀ᵐ y ∂μ, ‖f y * L s x y‖ ≤ ‖u y‖ * c := by
    filter_upwards [ae_restrict_of_ae hf] with y hy
    rw [norm_mul]
    calc
      _ ≤ (M * ‖u y‖) * (t * (2:ℝ)^n / t^n) := mul_le_mul hy (hL y) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [c]; ring
  have hvi : Integrable (fun y => ‖u y‖ * c) μ :=
    ((locnorm hu).integrableOn_isCompact (isCompact_closedBall x t)).mul_const c
  have hfi := hvi.mono' (hfm.restrict.mul (ltst hs0 x).1.continuous.aestronglyMeasurable) hdom
  have hle : ‖∫ y, f y * L s x y‖ ≤ c * ∫ y in Metric.closedBall x t, ‖u y‖ := by
    rw [hi, mul_comm c, ← integral_mul_const]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hfi.norm hvi hdom)
  have he' := (eq_div_iff (show t - t/2 ≠ 0 by linarith)).mp he
  have heq : J u (t/2) x - J u t x = (∫ y, f y * L s x y) * (t - t/2) := by linarith
  rw [heq, norm_mul, Real.norm_of_nonneg (show 0 ≤ t - t/2 by linarith)]
  refine (mul_le_mul_of_nonneg_right hle (by linarith)).trans ?_
  have hnon : 0 ≤ ∫ y in Metric.closedBall x t, ‖u y‖ := integral_nonneg (fun y => norm_nonneg _)
  rw [mul_assoc, mul_comm _ (t - t/2), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hnon
  dsimp [c]
  have hh : 0 ≤ M * (2:ℝ)^n * t^2 / t^n := by positivity
  linarith [show M * (t * (2:ℝ)^n / t^n) * (t - t/2) = (M * (2:ℝ)^n * t^2 / t^n) / 2 by ring]

noncomputable def ballL {n : ℕ} (t : ℝ) (F : Space n → ℝ≥0∞) (x : Space n) : ℝ≥0∞ :=
  ∫⁻ y in Metric.closedBall x t, F y

theorem ballL_props {n : ℕ} (t : ℝ) (ht : 0 < t) {F : Space n → ℝ≥0∞} (hF : Measurable F) :
    Measurable (ballL t F) ∧ (∫⁻ x, ballL t F x) = ENNReal.ofReal (t^n * bv n) * ∫⁻ y, F y := by
  let g (x y : Space n) := if dist x y ≤ t then F y else 0
  have hg : Measurable (Function.uncurry g) := by
    apply hF.comp measurable_snd |>.ite _ measurable_const
    exact measurableSet_le (continuous_fst.dist continuous_snd).measurable measurable_const
  have hx (x : Space n) : ballL t F x = ∫⁻ y, g x y := by
    rw [ballL, ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    congr 1
    funext y
    simp [g, indicator, Metric.mem_closedBall, dist_comm x y]
  rw [funext hx]
  refine ⟨hg.lintegral_prod_right, ?_⟩
  rw [lintegral_lintegral_swap hg.aemeasurable]
  have h (y : Space n) : (∫⁻ x, g x y) = ENNReal.ofReal (t^n * bv n) * F y := by
    change (∫⁻ x, (Metric.closedBall y t).indicator (fun _ => F y) x) = _
    rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, lintegral_const, Measure.restrict_apply_univ, mul_comm]
    rw [Measure.addHaar_closedBall volume y ht.le, dimS, ENNReal.ofReal_mul (by positivity), bv, Measure.real,
      ENNReal.ofReal_toReal (measure_ball_lt_top.ne)]
  simp_rw [h]
  rw [lintegral_const_mul _ hF]

theorem tail_int {n : ℕ} {u : Space n → ℝ} (hm : Measurable u) {p : ℝ} (hp : 1 ≤ p)
    (hi : Integrable (fun x => ‖u x‖ ^ p) volume) (A : ℝ) (hA : 1 ≤ A) :
    Integrable (fun x => max (‖u x‖ - A) 0) volume := by
  refine hi.mono' ((hm.norm.sub_const A).max measurable_const).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  apply max_le
  · by_cases hd : 1 ≤ ‖u x‖
    · exact (sub_le_self _ (by linarith)).trans (by simpa using Real.rpow_le_rpow_of_exponent_le hd hp)
    · exact (show ‖u x‖ - A ≤ 0 by linarith).trans (Real.rpow_nonneg (norm_nonneg _) _)
  · exact Real.rpow_nonneg (norm_nonneg _) _

-- Telescope the scale estimate and apply Fatou to the integrable upper tail.
set_option maxHeartbeats 2000000 in
theorem dyadic_contraction {n : ℕ} {u : Space n → ℝ} (hu : Measurable u)
    (hl : LocallyIntegrable u volume) (V : ℝ → Space n → ℝ) (hVm : ∀ t > 0, Measurable (V t))
    {m C R B : ℝ} (hm : 0 < m) (hC : 0 ≤ C) (hR : 0 < R) (hB : ∀ x, ‖V R x‖ ≤ B)
    (hsmall : 2 * C * bv n * R^2 ≤ m / 2)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun t => V t x) (𝓝[>] 0) (𝓝 (u x * m)))
    (hd : ∀ t > 0, ∀ x, ‖V (t/2) x - V t x‖ ≤ (C * t^2 / t^n) * ∫ y in Metric.closedBall x t, ‖u y‖)
    (hTail : ∀ A : ℝ, 1 ≤ A → Integrable (fun x => max (‖u x‖ - A) 0) volume) : MemLp u ⊤ volume := by
  classical
  let A : ℝ := max 1 (2*B/m)
  have hA : 1 ≤ A := le_max_left ..
  have hBA : B ≤ m*A/2 := by
    have h := (div_le_iff₀ hm).mp (show 2*B/m ≤ A from le_max_right ..)
    nlinarith only [h]
  let f := fun x : Space n => max (‖u x‖ - A) 0
  have hfi : Integrable f volume := hTail A hA
  have hf0 (x : Space n) : 0 ≤ f x := le_max_right ..
  let F := fun x => ENNReal.ofReal (f x)
  have hFm : Measurable F := ENNReal.continuous_ofReal.measurable.comp ((hu.norm.sub_const A).max measurable_const)
  let r := fun (i : ℕ) => R * (1/2)^i
  have hr (i : ℕ) : 0 < r i := by dsimp [r]; positivity
  have hr0 : r 0 = R := by simp [r]
  have hrS (i : ℕ) : r (i+1) = r i / 2 := by simp [r, pow_succ] <;> ring
  have hrL : Tendsto r atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall hr⟩
    simpa [r] using (tendsto_const_nhds (x := R)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1))
  let c := fun i => C * (r i)^2 / (r i)^n
  have hc0 (i : ℕ) : 0 ≤ c i := div_nonneg (mul_nonneg hC (sq_nonneg _)) (pow_nonneg (hr i).le _)
  have hCmass (i : ℕ) : c i * ((r i)^n * bv n) = C * bv n * (r i)^2 := by
    dsimp [c]; field_simp [ne_of_gt (hr i)] <;> ring
  have hsum0 (j : ℕ) : (∑ i ∈ Finset.range j, (r i)^2) + 2*(r j)^2 ≤ 2*R^2 := by
    induction j with
    | zero => simp [hr0]
    | succ j hj =>
      rw [Finset.sum_range_succ, hrS]
      nlinarith [sq_nonneg (r j)]
  have hmass (j : ℕ) : (∑ i ∈ Finset.range j, c i * ((r i)^n * bv n)) ≤ m/2 := by
    simp_rw [hCmass, ← Finset.mul_sum]
    have hnon : 0 ≤ C * bv n := mul_nonneg hC ENNReal.toReal_nonneg
    have hle : (∑ i ∈ Finset.range j, (r i)^2) ≤ 2*R^2 := by linarith [hsum0 j, sq_nonneg (r j)]
    nlinarith [mul_le_mul_of_nonneg_left hle hnon]
  let g := fun i (x : Space n) => c i * ∫ y in Metric.closedBall x (r i), f y
  have hg0 (i : ℕ) (x : Space n) : 0 ≤ g i x := mul_nonneg (hc0 i) (integral_nonneg hf0)
  have hinc (x : Space n) (i : ℕ) : ‖V (r (i+1)) x‖ ≤ ‖V (r i) x‖ + c i * ((r i)^n * bv n) * A + g i x := by
    have hx : ∫ y in Metric.closedBall x (r i), ‖u y‖ ≤ ((r i)^n * bv n) * A + ∫ y in Metric.closedBall x (r i), f y := by
      have hconst : IntegrableOn (fun _ : Space n => A) (Metric.closedBall x (r i)) volume :=
        integrableOn_const (C := A) (measure_closedBall_lt_top.ne)
      have hh := integral_mono ((locnorm hl).integrableOn_isCompact (isCompact_closedBall x (r i)))
        (hconst.add hfi.integrableOn)
        (fun y => show ‖u y‖ ≤ A + f y from
          (sub_le_iff_le_add.mp (le_max_left (‖u y‖ - A) 0)).trans_eq (add_comm _ _))
      change (∫ y in Metric.closedBall x (r i), ‖u y‖) ≤ ∫ y in Metric.closedBall x (r i), A + f y at hh
      rw [integral_add hconst hfi.integrableOn, setIntegral_const, ball_real x _ (hr i), smul_eq_mul] at hh
      exact hh
    have h1 : ‖V (r (i+1)) x - V (r i) x‖ ≤ c i * ∫ y in Metric.closedBall x (r i), ‖u y‖ := by
      rw [hrS]; exact hd (r i) (hr i) x
    have h2 := norm_add_le (V (r (i+1)) x - V (r i) x) (V (r i) x)
    rw [sub_add_cancel] at h2
    have h3 := mul_le_mul_of_nonneg_left hx (hc0 i)
    refine h2.trans ((add_le_add_left (h1.trans h3) _).trans_eq ?_)
    dsimp only [g]
    ring
  have hsum (x : Space n) (j : ℕ) : ‖V (r j) x‖ ≤ B + (∑ i ∈ Finset.range j, c i * ((r i)^n * bv n)) * A + ∑ i ∈ Finset.range j, g i x := by
    induction j with
    | zero => simpa [hr0] using hB x
    | succ j hj => simp only [Finset.sum_range_succ]; nlinarith [hinc x j]
  let H := fun j (x : Space n) => ENNReal.ofReal (‖V (r j) x‖ - m*A)
  have hHmm (j : ℕ) : Measurable (H j) := ENNReal.continuous_ofReal.measurable.comp ((hVm _ (hr j)).norm.sub_const _)
  have hLe (x : Space n) (j : ℕ) : H j x ≤ ∑ i ∈ Finset.range j, ENNReal.ofReal (c i) * ballL (r i) F x := by
    have he (i : ℕ) : ENNReal.ofReal (g i x) = ENNReal.ofReal (c i) * ballL (r i) F x := by
      change ENNReal.ofReal (c i * ∫ y in Metric.closedBall x (r i), f y) = _
      rw [ENNReal.ofReal_mul (hc0 i), ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (ae_of_all _ hf0)]
      rfl
    simp_rw [← he, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hg0 i x)]
    apply ENNReal.ofReal_le_ofReal
    linarith [hsum x j, mul_le_mul_of_nonneg_right (hmass j) (show 0 ≤ A by linarith)]
  have hLint (j : ℕ) : (∫⁻ x, H j x) ≤ ENNReal.ofReal (m/2) * ∫⁻ x, F x := by
    refine (lintegral_mono (fun x => hLe x j)).trans ?_
    have hPm (i : ℕ) := (ballL_props (r i) (hr i) hFm).1
    rw [lintegral_finsetSum (μ := volume) (f := fun i x => ENNReal.ofReal (c i) * ballL (r i) F x) _
      (fun i _ => measurable_const.mul (hPm i))]
    have he (i : ℕ) : (∫⁻ x, ENNReal.ofReal (c i) * ballL (r i) F x) =
        ENNReal.ofReal (c i * ((r i)^n * bv n)) * ∫⁻ x, F x := by
      rw [lintegral_const_mul _ (hPm i), (ballL_props _ (hr i) hFm).2, ← mul_assoc, ENNReal.ofReal_mul (hc0 i)]
    simp_rw [he, ← Finset.sum_mul]
    rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.range j) (f := fun i => c i * ((r i)^n * bv n))
      (fun i _ => mul_nonneg (hc0 i) (mul_nonneg (pow_nonneg (hr i).le _) ENNReal.toReal_nonneg))]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hmass j)) bot_le
  have hHlim : ∀ᵐ x ∂volume, liminf (fun j => H j x) atTop = ENNReal.ofReal m * F x := by
    filter_upwards [hlim] with x hx
    have heq := ((ENNReal.continuous_ofReal.tendsto _).comp (((hx.comp hrL).norm).sub_const (m*A))).liminf_eq
    change liminf (fun j => H j x) atTop = _ at heq
    rw [heq, norm_mul, Real.norm_of_nonneg hm.le, mul_comm ‖u x‖ m, ← mul_sub, ENNReal.ofReal_mul hm.le]
    simp [F, f, ENNReal.ofReal_max]
  have hineq : ENNReal.ofReal m * (∫⁻ x, F x) ≤ ENNReal.ofReal (m/2) * (∫⁻ x, F x) := by
    rw [← lintegral_const_mul _ hFm, ← lintegral_congr_ae hHlim]
    refine (lintegral_liminf_le hHmm).trans ?_
    simpa only [liminf_const] using (liminf_le_liminf (Eventually.of_forall hLint) (f := atTop))
  have hfin : (∫⁻ x, F x) ≠ ∞ := by rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0)]; simp
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hm.le, ENNReal.toReal_ofReal (by positivity : 0 ≤ m/2)] at hreal
  have hz : (∫⁻ x, F x) = 0 := by
    have hh : (∫⁻ x, F x).toReal = 0 := by nlinarith [ENNReal.toReal_nonneg (a := ∫⁻ x, F x)]
    rw [← ENNReal.ofReal_toReal hfin, hh, ENNReal.ofReal_zero]
  refine memLp_top_of_bound hu.aestronglyMeasurable A ?_
  filter_upwards [(lintegral_eq_zero_iff hFm).mp hz] with x hx
  have hh : f x ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
  have h := le_max_left (‖u x‖ - A) 0
  change max (‖u x‖ - A) 0 ≤ 0 at hh
  linarith

theorem pde_bounded {n : ℕ} {u f : Space n → ℝ} (hu : Measurable u)
    (hl : LocallyIntegrable u volume) (hfm : AEStronglyMeasurable f volume)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ᵐ y ∂volume, ‖f y‖ ≤ M * ‖u y‖)
    (h : ∀ φ : Space n → ℝ, IsTest φ → (∫ y, u y * trlap φ y) = -∫ y, f y * φ y)
    (hTail : ∀ A : ℝ, 1 ≤ A → Integrable (fun x => max (‖u x‖ - A) 0) volume) : MemLp u ⊤ volume := by
  let C : ℝ := M * 2^n
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hm := km_pos n
  have hc : Continuous (fun R : ℝ => 2 * C * bv n * R^2) := by fun_prop
  have hs : ∀ᶠ R : ℝ in 𝓝[>] 0, 2 * C * bv n * R^2 < km n / 2 := by
    have hT : Tendsto (fun R : ℝ => 2 * C * bv n * R^2) (𝓝[>] 0) (𝓝 (2 * C * bv n * (0:ℝ)^2)) :=
      hc.continuousAt.continuousWithinAt
    have hs' : ∀ᶠ r : ℝ in 𝓝 (2 * C * bv n * (0:ℝ)^2), r < km n/2 := by
      change Iio (km n / 2) ∈ 𝓝 (2 * C * bv n * (0:ℝ)^2)
      simpa using Iio_mem_nhds (show (0:ℝ) < km n / 2 by positivity)
    exact hT.eventually hs'
  have hpos : ∀ᶠ R : ℝ in 𝓝[>] (0:ℝ), 0 < R := self_mem_nhdsWithin
  obtain ⟨R, hR, hsmall⟩ := (hpos.and hs).exists
  obtain ⟨D₀,hD₀⟩ := isCompact_Icc.bddAbove_image (kb_smooth.continuous.continuousOn (s := Icc (0:ℝ) 1))
  let D := max D₀ 0
  have hD : 0 ≤ D := le_max_right ..
  have hbd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : kb s ≤ D := (hD₀ ⟨s, hs, rfl⟩).trans (le_max_left ..)
  let B := km n + (D * R ^ (-(n : ℤ))) * ∫ y, max (‖u y‖ - 1) 0
  have hB (x : Space n) : ‖J u R x‖ ≤ B := by
    let g := fun y : Space n => max (‖u y‖ - 1) 0
    have hgi : Integrable g volume := hTail 1 le_rfl
    have hKt := kt hR x
    have hI := integrable_test (locnorm hl) hKt.1.continuous hKt.2
    have hK := hKt.1.continuous.integrable_of_hasCompactSupport hKt.2 (μ := volume)
    have hIg := integrable_test hgi.locallyIntegrable hKt.1.continuous hKt.2
    calc
      _ ≤ ∫ y, ‖u y‖ * K R x y := by
        refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun y => ?_))
        change ‖u y * K R x y‖ = ‖u y‖ * K R x y
        rw [norm_mul, Real.norm_of_nonneg (knonneg hR x y)]
      _ ≤ ∫ y, K R x y + g y * K R x y := integral_mono hI (hK.add hIg) (fun y => by
        have H : ‖u y‖ ≤ 1 + g y :=
          (sub_le_iff_le_add.mp (le_max_left (‖u y‖ - 1) 0)).trans_eq (add_comm _ _)
        simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right H (knonneg hR x y))
      _ ≤ B := by
        rw [integral_add hK hIg, show (∫ y, K R x y) = km n from scale_formula kb R hR x]
        apply add_le_add_right
        change _ ≤ (D * R ^ (-(n : ℤ))) * ∫ y, g y
        rw [← integral_const_mul]
        exact integral_mono hIg (hgi.const_mul _) (fun y => by
          change g y * K R x y ≤ (D * R ^ (-(n : ℤ))) * g y
          rw [mul_comm (D * R ^ (-(n : ℤ)))]
          exact mul_le_mul_of_nonneg_left (kbd hR hD hbd x y) (le_max_right _ _))
  have hVm (t : ℝ) (ht : 0 < t) : Measurable (J u t) := by
    have hcK : Continuous (fun p : Space n × Space n => K t p.1 p.2) := by
      unfold K rad
      have hrad : Continuous (fun p : Space n × Space n => inner ℝ (p.2 - p.1) (p.2 - p.1)) := by fun_prop
      exact continuous_const.mul (kb_smooth.continuous.comp (hrad.div_const _))
    exact (hu.comp measurable_snd |>.mul hcK.measurable).stronglyMeasurable.integral_prod_right'.measurable
  exact dyadic_contraction hu hl (J u) hVm hm hC hR hB hsmall.le (approx hl hD hbd)
    (fun t ht x => dyadic_step hl hfm hM hf h t ht x) hTail

end OMA

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_397058.main := by
  intro n hn u ρ du lam hlam hr hr' hu hd hg he
  let p : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 2)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 ≤ p := by
    change 1 ≤ 2 * (n : ℝ) / ((n : ℝ) - 2)
    apply (le_div_iff₀ (by linarith : 0 < (n : ℝ) - 2)).2
    linarith
  have hp0 : 0 < p := by linarith
  have hl := hu.locallyIntegrable (show 1 ≤ ENNReal.ofReal p by simpa using ENNReal.ofReal_le_ofReal hp)
  have hdloc := hd.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hi : Integrable (fun x => ‖u x‖ ^ p) volume := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using MemLp.integrable_norm_rpow (p := ENNReal.ofReal p) hu
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  let v := hu.aestronglyMeasurable.mk u
  have hv : Measurable v := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have huv : u =ᵐ[volume] v := hu.aestronglyMeasurable.ae_eq_mk
  have hvloc : LocallyIntegrable v volume := hl.congr huv
  let f := fun x => lam * (ρ x * v x)
  have hfm : AEStronglyMeasurable f volume := (hr'.aestronglyMeasurable.mul hv.aestronglyMeasurable).const_mul lam
  let mρ := eLpNormEssSup ρ volume
  have htρ : mρ ≠ ⊤ := by simpa only [mρ, eLpNorm_exponent_top, lt_top_iff_ne_top] using hr'.eLpNorm_lt_top
  have hbρ : ∀ᵐ y ∂volume, ‖ρ y‖ ≤ mρ.toReal := by
    filter_upwards [ae_le_eLpNormEssSup (μ := volume) (f := ρ)] with y hy
    simpa using ENNReal.toReal_mono htρ hy
  have hf : ∀ᵐ y ∂volume, ‖f y‖ ≤ (lam * mρ.toReal) * ‖v y‖ := by
    filter_upwards [hbρ] with y hy
    simp only [f, norm_mul, Real.norm_of_nonneg hlam.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (norm_nonneg _)) hlam.le
  have h : ∀ φ : Space n → ℝ, IsTest φ → (∫ y, v y * OMA.trlap φ y) = -∫ y, f y * φ y := by
    intro φ hφ
    have hup : (∫ y, v y * OMA.trlap φ y) = ∫ y, u y * OMA.trlap φ y :=
      integral_congr_ae (huv.mono (fun y hy => by rw [hy])) |>.symm
    rw [hup, OMA.weak_lap hφ hl hdloc hg (he φ hφ)]
    congr 1
    simp only [f, mul_assoc, integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards [huv] with y hy
    rw [hy]
  have hvi : Integrable (fun x => ‖v x‖ ^ p) volume := hi.congr (huv.mono fun x hx => by
    change ‖u x‖ ^ p = ‖v x‖ ^ p; rw [hx])
  exact (memLp_congr_ae huv).mpr (OMA.pde_bounded hv hvloc hfm (mul_nonneg hlam.le ENNReal.toReal_nonneg) hf h
    (OMA.tail_int hv hp hvi))