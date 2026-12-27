import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R3_H3_R1

theorem OMA.solution : OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R3_H3_R1.H1 := by
  intro a n _ha hn hd
  obtain ⟨x, hx⟩ := hd
  have xpos : 0 < x := Nat.pos_of_mul_pos_left (show 0 < a * x by omega)
  have hnx : x < n * x := by
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < n by omega) xpos
  refine ⟨x, n * x + 1, n * x * (n * x + 1), xpos, by omega, ?_, ?_⟩
  · simpa using Nat.mul_lt_mul_of_pos_right (show 1 < n * x by omega)
      (Nat.succ_pos (n * x))
  · have h : (a : ℚ) * x = n + 1 := by exact_mod_cast hx.symm
    have hn0 : 0 < n := by omega
    push_cast
    field_simp
    linear_combination ((n : ℚ) * x + 1) * h
