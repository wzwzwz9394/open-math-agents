import OMAStatements.S_mo_411897

lemma OMA.P_mo_411897.res {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {a : A}
    {z : ℂ} (h : ‖a‖ < ‖z‖) :
    z ∈ resolventSet ℂ a ∧ HasSum (fun k : ℕ => z⁻¹ • (z⁻¹ • a) ^ k) (resolvent a z) := by
  have h0 := (norm_nonneg a).trans_lt h
  have hz : z ≠ 0 := norm_pos_iff.1 h0
  have ht : ‖z⁻¹ • a‖ < 1 := by rwa [norm_smul, norm_inv, inv_mul_lt_iff₀ h0, mul_one]
  have e := spectrum.units_smul_resolvent_self (r := Units.mk0 z hz) (a := a)
  simp only [Units.smul_def, Units.val_mk0, Units.val_inv_eq_inv_val, resolvent, map_one] at e
  have := (hasSum_geom_series_inverse _ ht).const_smul z⁻¹
  rw [← e, inv_smul_smul₀ hz] at this
  exact ⟨spectrum.notMem_iff.1 fun hs => by
    simpa [Units.smul_def, hz, spectrum.mem_iff, isUnit_one_sub_of_norm_lt_one ht] using
      (spectrum.smul_mem_smul_iff (r := (Units.mk0 z hz)⁻¹)).2 hs, this⟩

open MeasureTheory in
lemma OMA.P_mo_411897.M {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {a : A}
    {R : ℝ} (hR : ‖a‖ < R) (n : ℕ) (c : ℂ) :
    ∮ z in C(0, R), (c * z ^ n) • resolvent a z = (2 * Real.pi * Complex.I) • c • a ^ n := by
  have hR0 : 0 < R := (norm_nonneg a).trans_lt hR
  have I : ∀ k, ∮ z in C(0, R), (c * z ^ n) • z⁻¹ • (z⁻¹ • a) ^ k =
      if k = n then (2 * Real.pi * Complex.I) • c • a ^ n else 0 := fun k => by
    rw [circleIntegral.integral_congr hR0.le fun z hz =>
      (?_ : _ = (c * (z - 0) ^ ((n : ℤ) - (k + 1 : ℕ))) • a ^ k),
      circleIntegral.integral_smul_const, circleIntegral.integral_const_mul]
    · split_ifs with h
      · rw [h, show (n : ℤ) - (n + 1 : ℕ) = -1 by omega]
        simp only [zpow_neg_one, circleIntegral.integral_sub_center_inv 0 hR0.ne']
        rw [mul_comm, mul_smul]
      · rw [circleIntegral.integral_sub_zpow_of_ne (by omega : (n : ℤ) - (k + 1 : ℕ) ≠ -1),
          mul_zero, zero_smul]
    · rw [smul_pow, smul_smul, smul_smul, sub_zero, zpow_sub₀ (Metric.ne_of_mem_sphere hz hR0.ne'),
        zpow_natCast, zpow_natCast]
      congr 1
      ring
  refine (?_ : HasSum (fun k : ℕ => ∮ z in C(0, R), (c * z ^ n) • z⁻¹ • (z⁻¹ • a) ^ k) _).unique
    (by simp only [I]; exact hasSum_ite_eq n _)
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ => |R| * (‖c‖ * |R| ^ n * (|R|⁻¹ * ‖((R : ℂ)⁻¹ • a) ^ k‖))) (fun k => ?_)
    (by simp [norm_smul, smul_pow])
    (.of_forall fun _ _ => (((summable_norm_geometric_of_norm_lt_one
      (by simpa [norm_smul, abs_of_pos hR0, inv_mul_lt_iff₀ hR0] using hR)).mul_left _).mul_left
        _).mul_left _)
    (by simp)
    (.of_forall fun θ _ =>
      ((OMA.P_mo_411897.res (by simp [abs_of_pos hR0, hR])).2.const_smul _).const_smul _)
  simp only [deriv_circleMap, smul_pow]
  apply_rules [AEStronglyMeasurable.smul, aestronglyMeasurable_const] <;>
    apply Measurable.aestronglyMeasurable <;> fun_prop

open OMA.S_mo_411897 in
lemma OMA.P_mo_411897.P {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {a : A}
    {R : ℝ} (hR : ‖a‖ < R) (p : Polynomial ℂ) :
    holoFuncCalc a R (fun z => p.eval z) = Polynomial.aeval a p := by
  have C : ∀ p : Polynomial ℂ, CircleIntegrable (fun z => p.eval z • resolvent a z) 0 R :=
    fun p => (p.continuous.continuousOn.smul fun z hz => (spectrum.hasDerivAt_resolvent_const_left
      (OMA.P_mo_411897.res (by simp_all)).1).continuousAt.continuousWithinAt).circleIntegrable
      ((norm_nonneg a).trans hR.le)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, ← hp, ← hq]
    simp only [holoFuncCalc, Polynomial.eval_add, add_smul,
      circleIntegral.integral_add (C p) (C q), smul_add]
  | monomial n c =>
    simp only [holoFuncCalc, Polynomial.eval_monomial, Polynomial.aeval_monomial]
    rw [OMA.P_mo_411897.M hR, inv_smul_smul₀ Complex.two_pi_I_ne_zero, Algebra.smul_def]

theorem OMA.solution : type_of% @OMA.S_mo_411897.main :=
  ⟨⟨fun _ _ _ _ _ _ _ hR hf => (hf.diffContOnCl_ball subset_rfl).circleIntegral_eq_zero hR,
    fun _ _ _ _ _ _ _ _ hw hf =>
      (hf.diffContOnCl_ball subset_rfl).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw⟩,
   ⟨fun _ _ _ _ _ a ha =>
      ⟨.oneSub a ha, rfl, rfl, (tsum_geometric_le_of_norm_lt_one a ha).trans (by simp)⟩,
    fun _ _ _ _ _ a => ⟨spectrum.isCompact a, spectrum.nonempty a,
      fun z hz => not_lt.1 fun h => hz (OMA.P_mo_411897.res h).1⟩,
    fun _ _ _ _ a => ⟨fun z w hz hw => by
      rw [resolvent, resolvent, Ring.inverse_sub_inverse (iff_of_true hz hw),
        sub_sub_sub_cancel_right, ← map_sub, mul_assoc, ← Algebra.smul_def, mul_smul_comm],
      fun z hz =>
        (spectrum.hasDerivAt_resolvent_const_left hz).differentiableAt.differentiableWithinAt⟩⟩,
   fun _ _ _ _ _ _ _ hR => ⟨fun n => by simpa using OMA.P_mo_411897.P hR (Polynomial.X ^ n),
    OMA.P_mo_411897.P hR, fun p q => by simp only [OMA.P_mo_411897.P hR, map_mul]⟩⟩
