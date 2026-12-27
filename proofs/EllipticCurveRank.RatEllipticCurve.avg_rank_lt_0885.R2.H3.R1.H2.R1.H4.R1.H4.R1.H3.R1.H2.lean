import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1

-- Step EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R2.H3.R1.H2.R1.H4.R1.H4.R1.H3.R1.H2
-- Credit: @qwe75983

/-!
In degree two there are at most two infinite places. For negative m a real
place would give a real root of X² - m, so the only place is complex.
-/

open NumberField NumberField.InfinitePlace Polynomial

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
  classical
  intro m hs _ _ hm
  let f := X ^ 2 - C (m : ℚ)
  let : Fact (Irreducible f) := ⟨hm⟩
  let K := AdjoinRoot f
  have hd : Module.finrank ℚ K = 2 := by
    rw [(AdjoinRoot.powerBasis hm.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_X_pow_sub_C]
  have h := card_add_two_mul_card_eq_rank K
  rw [hd] at h
  change NumberField.Units.rank K ≤ if 0 < m then 1 else 0
  rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
  split
  · omega
  · next hneg =>
    have hm0 := hs.ne_zero
    have hn : (m : ℝ) < 0 := by exact_mod_cast (show m < 0 by omega)
    have hr : nrRealPlaces K = 0 := by
      apply Fintype.card_eq_zero_iff.mpr
      refine ⟨fun w => ?_⟩
      let e : K →ₐ[ℚ] ℝ := (embedding_of_isReal w.property).toRatAlgHom
      have hz := AdjoinRoot.aeval_algHom_eq_zero f e
      have sq : e (AdjoinRoot.root f) ^ 2 = (m : ℝ) := by
        simpa [f, sub_eq_zero] using! hz
      exact hn.not_ge (sq ▸ sq_nonneg (e (AdjoinRoot.root f)))
    omega
