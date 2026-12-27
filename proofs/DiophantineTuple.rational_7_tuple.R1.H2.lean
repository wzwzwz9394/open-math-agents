import OMAReductions.R_DiophantineTuple_rational_7_tuple_R1

/-! The integer square relations give rational square products after rescaling. -/

-- Credit: @longvvy

theorem OMA.solution : OMA.R_DiophantineTuple_rational_7_tuple_R1.H2 := by
  intro d m u hd hm hu1 hu2 hu3 hs
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  let v (i : Fin 6) : ℚ := (u i : ℚ) ^ 2 - (d : ℚ) ^ 2
  refine ⟨(m : ℚ) / (d : ℚ) ^ 2, fun i => v i / m,
    div_ne_zero hmq (pow_ne_zero _ hdq), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hu1 i)) hmq
  · intro i h
    have e := (div_eq_div_iff hmq (pow_ne_zero 2 hdq)).mp h
    apply hu2 i
    exact_mod_cast (show (d : ℚ) ^ 2 * ((u i : ℚ) ^ 2 - (d : ℚ) ^ 2) = (m : ℚ) ^ 2 by
      simpa only [v, mul_comm, pow_two] using e)
  · intro i j hij h
    apply hu3 i j hij
    have e := (div_left_inj' hmq).mp h
    change (u i : ℚ) ^ 2 - (d : ℚ) ^ 2 = (u j : ℚ) ^ 2 - (d : ℚ) ^ 2 at e
    exact_mod_cast (show (u i : ℚ) ^ 2 = (u j : ℚ) ^ 2 by linarith)
  · intro i
    refine ⟨(u i : ℚ) / d, ?_⟩
    dsimp only [v]
    field_simp
    <;> ring
  · intro i j hij
    obtain ⟨z, hz⟩ := hs i j hij
    have hzq : v i * v j + (m : ℚ) ^ 2 = (z : ℚ) ^ 2 := by
      dsimp only [v]
      exact_mod_cast hz
    refine ⟨(z : ℚ) / m, ?_⟩
    field_simp
    linear_combination hzq
