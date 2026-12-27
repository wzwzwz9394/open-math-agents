import OMAReductions.R_Erdos1201_erdos_1201_R2

open Filter

theorem OMA.solution : OMA.R_Erdos1201_erdos_1201_R2.H1 := by
  intro h ε hε η hη
  -- Choose a finite tolerance even when η is infinite.
  obtain ⟨δ, hδ, hδη⟩ := EReal.exists_between_coe_real hη
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (EReal.coe_pos.mp hδ)
  let m := n + 1
  have hm : 1 ≤ m := Nat.succ_pos n
  have hsmall : (1 : ℝ) / m < δ := by simpa [m] using hn
  obtain ⟨k, X, hX⟩ := h ε hε m hm
  refine ⟨k, ?_⟩
  refine le_trans (EReal.sub_le_sub le_rfl ((EReal.coe_lt_coe hsmall).trans hδη).le) ?_
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop X, eventually_gt_atTop 0] with x hx hx0
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hx' : 0 < (x : ℝ) := Nat.cast_pos.mpr hx0
  rw [← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_div, EReal.coe_le_coe_iff,
    one_sub_div hm'.ne', div_le_div_iff₀ hm' hx', mul_comm _ (m : ℝ)]
  have hcount := (Nat.cast_le (α := ℝ)).mpr (hX x hx)
  simpa only [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one] using hcount
