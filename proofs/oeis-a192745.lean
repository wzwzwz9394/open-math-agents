import OMAStatements.S_oeis_a192745

open Polynomial OMA.S_oeis_a192745 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192745.main := by
  rintro (_|_|_|k) _ <;> try omega
  have H n : a n = lcoeff ℤ 1 (modByMonicHom _ (p n)) := rfl
  simp only [H, ← smul_eq_mul, ← map_smul, ← map_add, ← map_sub]
  have E : p (k+3) - ((k+3:ℕ):ℤ) • p (k+2) + (((k+3:ℕ):ℤ)-2) • p (k+1) +
      (((k+3:ℕ):ℤ)-1) • p k =
      C (((k:ℤ)+2)*(k+1).factorial) +
        (X^2-X-1) * ((X-C ((k:ℤ)+2))*p k + C ((k+1).factorial:ℤ)) := by
    simp [p, smul_eq_C_mul, Nat.factorial_succ]
    ring
  erw [modByMonicHom_apply, (div_modByMonic_unique _ _ (by monicity!) ⟨E.symm,
    degree_C_le.trans_lt (by rw [show (X^2-X-1 : ℤ[X]).degree = 2 by compute_degree!]; decide)⟩).2]
  simp
