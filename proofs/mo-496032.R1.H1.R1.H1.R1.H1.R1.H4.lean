import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1

-- Step mo-496032.R1.H1.R1.H1.R1.H1.R1.H4: hypothesis H4 of reduction mo-496032.R1.H1.R1.H1.R1.H1.R1
-- Credit: @ebastos

namespace OMA.MO496032H4

open scoped ContDiff NNReal Topology
open Filter Set OMA.S_mo_496032

private lemma opNorm_fderiv_le_of_lipschitz {d : E3 → E3} {K : ℝ≥0}
    (hd : ContDiff ℝ ∞ d) (hlip : LipschitzWith K d) (x : E3) :
    ‖fderiv ℝ d x‖ ≤ (K : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hf : HasFDerivAt d (fderiv ℝ d x) x :=
    (hd.differentiable (by simp) x).hasFDerivAt
  have hlo := hf.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlo
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / ‖v‖ := div_pos hε hvpos
  have hev := hlo hε'
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set t : ℝ := min (δ / (2 * ‖v‖)) 1
  have htpos : 0 < t := lt_min (div_pos hδ (by positivity)) zero_lt_one
  have htv_lt : ‖t • v‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg htpos.le]
    have ht1 : t ≤ δ / (2 * ‖v‖) := min_le_left _ _
    have h1 : t * ‖v‖ ≤ δ / 2 := by
      have := mul_le_mul_of_nonneg_right ht1 hvpos.le
      have hdiv : δ / (2 * ‖v‖) * ‖v‖ = δ / 2 := by field_simp
      linarith
    linarith
  have hdist : dist (x + t • v) x < δ := by
    simpa [dist_eq_norm] using htv_lt
  have hsmall := hball hdist
  simp only [add_sub_cancel_left] at hsmall
  have hlip_t : ‖d (x + t • v) - d x‖ ≤ (K : ℝ) * ‖t • v‖ := by
    have := hlip.dist_le_mul (x + t • v) x
    simpa [dist_eq_norm, add_sub_cancel_left] using this
  have htri : ‖(fderiv ℝ d x) (t • v)‖ ≤
      ‖d (x + t • v) - d x‖ + ‖d (x + t • v) - d x - (fderiv ℝ d x) (t • v)‖ := by
    have heq : (fderiv ℝ d x) (t • v) =
        (d (x + t • v) - d x) - (d (x + t • v) - d x - (fderiv ℝ d x) (t • v)) := by abel
    exact (congrArg norm heq).trans_le (norm_sub_le _ _)
  have hscale : ‖(fderiv ℝ d x) (t • v)‖ = t * ‖(fderiv ℝ d x) v‖ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg htpos.le]
  have hnorm_tv : ‖t • v‖ = t * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg htpos.le]
  have hcombine : t * ‖(fderiv ℝ d x) v‖ ≤ t * ((K : ℝ) * ‖v‖ + ε) := by
    have hmul : ε / ‖v‖ * (t * ‖v‖) = t * ε := by field_simp
    rw [hscale] at htri
    rw [hnorm_tv] at hlip_t hsmall
    rw [hmul] at hsmall
    linarith
  exact le_of_mul_le_mul_left hcombine htpos

private lemma one_add_cle_of_opNorm_lt_one (L : E3 →L[ℝ] E3) (hL : ‖L‖ < 1) :
    ∃ A : E3 ≃L[ℝ] E3, (A : E3 →L[ℝ] E3) = ContinuousLinearMap.id ℝ E3 + L := by
  have hneg : ‖-L‖ < 1 := by simpa using hL
  have hunit : IsUnit ((1 : E3 →L[ℝ] E3) - (-L)) := isUnit_one_sub_of_norm_lt_one hneg
  rw [sub_neg_eq_add] at hunit
  obtain ⟨u, hu⟩ := hunit
  refine ⟨{
    toLinearMap := u.val.toLinearMap
    invFun := u.inv
    left_inv := fun x => by
      change (u.inv * u.val) x = x
      rw [u.inv_val]
      rfl
    right_inv := fun x => by
      change (u.val * u.inv) x = x
      rw [u.val_inv]
      rfl
    continuous_toFun := u.val.continuous
    continuous_invFun := u.inv.continuous
  }, ?_⟩
  exact hu

private theorem h4_proof : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro d hd hlip hsupp
  let f : E3 → E3 := fun x => x + d x
  have hhalf_coe : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
  have hinj : Function.Injective f := by
    intro x y hxy
    have hsub : x - y = -(d x - d y) := by
      have h1 : x + d x = y + d y := hxy
      calc x - y = (x + d x) - y - d x := by abel
        _ = (y + d y) - y - d x := by rw [h1]
        _ = -(d x - d y) := by abel
    have hdist : ‖d x - d y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      have := hlip.dist_le_mul x y
      simpa [dist_eq_norm, hhalf_coe] using this
    have hnorm : ‖x - y‖ = ‖d x - d y‖ := by rw [hsub, norm_neg]
    have h0 : ‖x - y‖ = 0 := by
      have hnn : 0 ≤ ‖x - y‖ := norm_nonneg _
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hsurj : Function.Surjective f := by
    intro y
    let g : E3 → E3 := fun x => y - d x
    have hglip : LipschitzWith (1 / 2) g := by
      refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
      have := hlip.dist_le_mul x₁ x₂
      simpa [g, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using this
    have hcon : ContractingWith (1 / 2) g := ⟨by norm_num, hglip⟩
    obtain ⟨x, hx, -, -⟩ := hcon.exists_fixedPoint 0 (edist_ne_top 0 (g 0))
    refine ⟨x, ?_⟩
    have hgx : y - d x = x := hx
    calc x + d x = (y - d x) + d x := by rw [hgx]
      _ = y := sub_add_cancel y (d x)
  let e : E3 ≃ E3 := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have he_eq : ∀ x, e x = x + d x := fun _ => rfl
  have he_smooth : ContDiff ℝ ∞ (e : E3 → E3) := contDiff_id.add hd
  have hfar : ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → e x = x := by
    obtain ⟨R0, hR0⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : E3)
    refine ⟨max R0 0 + 1, fun x hx => ?_⟩
    have hx_not : x ∉ tsupport d := by
      intro hmem
      have hcb := hR0 hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hcb
      linarith [le_max_left R0 0]
    have hdx : d x = 0 := by
      by_contra hne
      exact hx_not (subset_tsupport d hne)
    rw [he_eq, hdx, add_zero]
  have hsymm_smooth : ContDiff ℝ ∞ (e.symm : E3 → E3) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x := e.symm y
    have hex : e x = y := e.apply_symm_apply y
    have hL : ‖fderiv ℝ d x‖ < 1 := by
      have hle := opNorm_fderiv_le_of_lipschitz hd hlip x
      rw [hhalf_coe] at hle
      linarith
    obtain ⟨A, hA⟩ := one_add_cle_of_opNorm_lt_one (fderiv ℝ d x) hL
    have he_fderiv : HasFDerivAt (e : E3 → E3) (A : E3 →L[ℝ] E3) x := by
      rw [hA]
      exact (hasFDerivAt_id x).add ((hd.differentiable (by simp) x).hasFDerivAt)
    have he_strict : HasStrictFDerivAt (e : E3 → E3) (A : E3 →L[ℝ] E3) x := by
      have h1 : HasStrictFDerivAt (e : E3 → E3) (fderiv ℝ (e : E3 → E3) x) x :=
        he_smooth.contDiffAt.hasStrictFDerivAt (by simp)
      rwa [he_fderiv.fderiv] at h1
    have hloc_smooth : ContDiffAt ℝ ∞ (he_strict.localInverse (e : E3 → E3) A x) (e x) :=
      he_smooth.contDiffAt.to_localInverse he_fderiv (by simp)
    have hev_right := he_strict.eventually_right_inverse
    have hev_eq : (e.symm : E3 → E3) =ᶠ[𝓝 (e x)] he_strict.localInverse (e : E3 → E3) A x := by
      filter_upwards [hev_right] with z hz
      exact (e.symm_apply_eq.mpr hz.symm)
    rw [← hex]
    exact hloc_smooth.congr_of_eventuallyEq hev_eq
  exact ⟨e, he_smooth, hsymm_smooth, hfar, he_eq⟩

end OMA.MO496032H4

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1.H4 :=
  OMA.MO496032H4.h4_proof
