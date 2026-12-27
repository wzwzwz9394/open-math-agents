import OMAReductions.R_mo_121961_R1_H1_R1


theorem OMA.solution : OMA.R_mo_121961_R1_H1_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact ⟨k, le_of_lt hk⟩
  · intro k m c hm1 hlt
    have hbinom_pos : 0 < (4 * m).choose (2 * m) :=
      Nat.choose_pos (by omega)
    have hB : (0 : ℝ) < ((4 * m).choose (2 * m) : ℝ) := by exact_mod_cast hbinom_pos
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcast : (((k + 1) * c * (2 * m) : ℕ) : ℝ) <
        (((k + 2) * (4 * m).choose (2 * m) : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at hcast ⊢
    rw [div_lt_iff₀ hB]
    have h1 : 1 + 1 / ((k : ℝ) + 1) = ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
      field_simp
      ring
    rw [h1, div_mul_eq_mul_div, lt_div_iff₀ hk1]
    nlinarith
