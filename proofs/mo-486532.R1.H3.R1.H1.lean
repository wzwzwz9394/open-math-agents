-- Credit: @bigdegenenergy
import OMAReductions.R_mo_486532_R1_H3_R1

-- Credit: @longvvy
-- Credit: @xterLeVrai (shortening)

open Filter Topology

theorem OMA.solution : OMA.R_mo_486532_R1_H3_R1.H1 := by
  intro n K
  apply Set.Subset.antisymm
  · intro x hx
    -- In the right neighbourhood of 1 the ray still lies in the body.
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
