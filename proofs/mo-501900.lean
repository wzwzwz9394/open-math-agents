import OMAStatements.S_mo_501900

section
open OMA.S_mo_501900 MeasureTheory Complex

private lemma ortho_aux (m n : ℕ) :
    ∫ α in (0 : ℝ)..1, eChar ((m : ℝ) * α) * starRingEnd ℂ (eChar ((n : ℝ) * α)) =
      if m = n then (1 : ℂ) else 0 := by
  have (α : ℝ) : eChar (m * α) * starRingEnd ℂ (eChar (n * α)) =
      exp ((m - n : ℤ) * (2 * Real.pi * I) * α) := by
    simp only [eChar, ← exp_conj, ← exp_add]
    congr 1
    simp only [map_mul, map_ofNat, conj_ofReal, conj_I]
    push_cast
    ring
  simp_rw [this]
  split_ifs with h
  · simp [h]
  rw [integral_exp_mul_complex (by simp [h, sub_eq_zero]), ofReal_one, mul_one,
    exp_int_mul_two_pi_mul_I]
  simp

private lemma parseval_aux (a : ℕ → ℂ) (N : ℕ) :
    ∫ α in (0 : ℝ)..1, ‖expSum a N α‖ ^ 2 = ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  apply ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  push_cast
  simp_rw [← mul_conj', expSum, map_sum, Finset.sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_finsetSum]
  · have (j : ℕ) : ∫ x in (0 : ℝ)..1, a i * eChar (i * x) * starRingEnd ℂ (a j * eChar (j * x)) =
        a i * starRingEnd ℂ (a j) * if i = j then 1 else 0 := by
      rw [← ortho_aux, ← intervalIntegral.integral_const_mul]
      congr 1
      funext x
      rw [map_mul]
      ring
    simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hi, ↓reduceIte]
  all_goals
    intro _ _
    apply Continuous.intervalIntegrable
    unfold eChar
    fun_prop

private lemma card_aux {E : Finset ℕ} {r : ℕ → ℝ} {c X : ℝ} (hc : 0 < c) (hX : 0 < X)
    (h : ∀ n ∈ E, c * X ≤ r n) : (E.card : ℝ) * (c * X) ^ 2 ≤ ∑ n ∈ E, r n ^ 2 := by
  simpa using E.card_nsmul_le_sum (fun n => r n ^ 2) _ fun n hn =>
    pow_le_pow_left₀ (by positivity) (h n hn) 2

theorem OMA.solution : type_of% @OMA.S_mo_501900.main := by
  refine ⟨ortho_aux, parseval_aux, fun a N m M hm hs _ hb => ?_,
    fun E r c X M B L hc hX _ _ _ h hs => (card_aux hc hX h).trans hs,
    fun E r c C X B L hc _ hX _ _ h hs => ?_, fun E r c C Q X B L hc _ _ hX _ _ h hs => ?_⟩
  · have hc (k : ℕ) : Continuous fun x => ‖expSum a N x‖ ^ k := by unfold expSum eChar; fun_prop
    rw [← parseval_aux, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
    refine (setIntegral_mono_on ((hc 4).integrableOn_Icc.mono_set hs)
      (((hc 2).integrableOn_Icc.mono_set hs).const_mul _) hm fun x hx => ?_).trans
      (setIntegral_mono_set ((hc 2).integrableOn_Icc.const_mul _)
        (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (ae_of_all _ hs))
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hb x hx) 2]
  all_goals
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hs
    simp only [div_mul_eq_mul_div]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [card_aux hc hX h, mul_pos hX hX]

end
