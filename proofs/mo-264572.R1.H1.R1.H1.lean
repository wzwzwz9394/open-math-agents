import OMAReductions.R_mo_264572_R1_H1_R1


theorem OMA.solution : OMA.R_mo_264572_R1_H1_R1.H1 := by
  intro N m
  dsimp only
  intro hpos
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ N := by positivity
  have h10_ne : (10 : ℝ) ^ N ≠ 0 := ne_of_gt h10_pos
  have hdiv : Real.pi / (1 / (10 : ℝ) ^ N) = Real.pi * (10 : ℝ) ^ N := by
    field_simp
  rw [hdiv] at hpos
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hm_gt : ((3 * (10 : ℤ) ^ N : ℤ) : ℝ) < (m : ℝ) := by
    push_cast
    nlinarith
  have hm_int : (3 * (10 : ℤ) ^ N : ℤ) < m := by exact_mod_cast hm_gt
  have hm_nonneg : 0 ≤ m := by
    have : (0 : ℤ) ≤ 3 * (10 : ℤ) ^ N := by positivity
    omega
  lift m to ℕ using hm_nonneg with k
  have hk3 : 3 * 10 ^ N < k := by exact_mod_cast hm_int
  refine ⟨k, rfl, hk3, by simpa using hpos, ?_⟩
  intro hscaled
  rw [hdiv]
  push_cast
  rw [div_lt_iff₀' h10_pos]
  exact hscaled
