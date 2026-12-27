import OMAReductions.R_mo_486532_R1

-- Credit: @longvvy
-- Credit: @xterLeVrai (shortening)

theorem OMA.solution : OMA.R_mo_486532_R1.H2 := by
  intro n K hn ⟨A, hdet, avoid⟩
  rw [dense_iff_inter_open]
  rintro U ho ⟨x, hx⟩
  let w := A⁻¹.mulVec x
  have hw : A.mulVec w ∈ U := by
    simpa [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A
      (isUnit_iff_ne_zero.mpr hdet)] using hx
  have hc : Continuous (fun u ↦ A.mulVec u) :=
    (Matrix.mulVecLin A).continuous_of_finiteDimensional
  obtain ⟨δ, hd, hball⟩ := Metric.isOpen_iff.mp (ho.preimage hc) w hw
  let t := 2 / δ
  have ht : 0 < t := by unfold t; positivity
  -- Round away from zero when the ordinary floor vanishes.
  have round (a : ℝ) : ∃ k : ℤ, k ≠ 0 ∧ |(k : ℝ) - a| ≤ 1 := by
    have hl := Int.floor_le a
    have hu := Int.lt_floor_add_one a
    by_cases h : ⌊a⌋ = 0
    · rw [h] at hl hu
      refine ⟨1, one_ne_zero, ?_⟩
      push_cast at *
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact ⟨_, h, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  choose z hz he using fun i ↦ round (t * w i)
  let y := A.mulVec fun i ↦ (z i : ℝ)
  refine ⟨t⁻¹ • y, ?_, ?_⟩
  · unfold y
    rw [← Matrix.mulVec_smul]
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hd]
    intro i
    rw [Real.dist_eq, Pi.smul_apply, smul_eq_mul,
      ← inv_mul_cancel_left₀ ht.ne' (w i), ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr ht), inv_mul_lt_iff₀ ht]
    rw [show t * δ = 2 by exact div_mul_cancel₀ _ hd.ne']
    exact (he i).trans_lt one_lt_two
  · have h : 1 ≤ K.gauge y := by
      by_contra! h
      exact avoid z (fun e ↦ hz ⟨0, hn⟩ (congrFun e _))
        (interior_maximal (show {u | K.gauge u < 1} ⊆ K.points from
          fun u hu ↦ (show K.gauge u < 1 from hu).le)
          (isOpen_lt K.continuous continuous_const) h)
    change 0 < K.gauge (t⁻¹ • y)
    rw [K.homogeneous]
    exact mul_pos (abs_pos.mpr (inv_ne_zero ht.ne')) (zero_lt_one.trans_le h)
