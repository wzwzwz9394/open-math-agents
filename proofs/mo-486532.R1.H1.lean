import OMAReductions.R_mo_486532_R1

-- Credit: @longvvy
-- Credit: @bigdegenenergy (related interior lemma)
-- Credit: @xterLeVrai (shortening)

open Filter Topology

theorem OMA.solution : OMA.R_mo_486532_R1.H1 := by
  intro n K
  constructor
  · apply Set.Subset.antisymm
    · intro x hx
      have h : ∀ᶠ t : ℝ in 𝓝[>] 1, t • x ∈ K.points :=
        ((continuous_id.smul continuous_const).continuousWithinAt :
          ContinuousWithinAt (fun t : ℝ ↦ t • x) _ 1)
          (by simpa using mem_interior_iff_mem_nhds.mp hx)
      obtain ⟨t, ht, hx'⟩ := (eventually_mem_nhdsWithin.and h).exists
      change 1 < t at ht
      have hp := zero_lt_one.trans ht
      change K.gauge (t • x) ≤ 1 at hx'
      rw [K.homogeneous, abs_of_pos hp] at hx'
      exact (mul_lt_mul_iff_right₀ hp).mp (by rw [mul_one]; exact hx'.trans_lt ht)
    · exact interior_maximal (fun x hx ↦ (show K.gauge x < 1 from hx).le)
        (isOpen_lt K.continuous continuous_const)
  · intro H hsub x
    by_contra! h
    -- Rescale by an intermediate value, even when the smaller gauge vanishes.
    obtain ⟨a, ha, hb⟩ := exists_between h
    have hp := (H.nonnegative x).trans_lt ha
    have hK : K.gauge (a⁻¹ • x) ≤ 1 := by
      refine hsub (show a⁻¹ • x ∈ H.points from ?_)
      change H.gauge (a⁻¹ • x) ≤ 1
      rw [H.homogeneous, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp, mul_one]
      exact ha.le
    rw [K.homogeneous, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp, mul_one] at hK
    exact hb.not_ge hK
