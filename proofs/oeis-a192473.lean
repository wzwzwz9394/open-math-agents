import OMAStatements.S_oeis_a192473

/- The characteristic polynomial of the claimed recurrence vanishes at both X and X²
modulo X²-X-1. One polynomial divisibility certificate therefore handles every index. -/

open Polynomial OMA.S_oeis_a192473 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192473.main := by
  rintro (_|_|_|_|_|k) _ <;> try omega
  let m : ℤ[X] := X ^ 2 - X - 1
  have hm : m.Monic := by
    dsimp [m]; monicity!
  have hd : m.degree = 2 := by
    dsimp [m]; compute_degree!
  let F := p (k + 5) - (4 : ℤ) • p (k + 4) +
    (3 : ℤ) • p (k + 3) + (2 : ℤ) • p (k + 2) - p (k + 1) - 1
  have hF : m ∣ F := by
    refine ⟨X ^ (k + 1) * (X ^ 2 - 3 * X + 1) +
      X ^ (2 * k + 4) * (X ^ 4 - X ^ 2 - 1) * (X ^ 2 + X - 1), ?_⟩
    dsimp [F, p, m]
    simp only [smul_eq_C_mul, map_ofNat, pow_add, pow_mul]
    ring
  have h1 : (1 : ℤ[X]) %ₘ m = 1 := by
    rw [modByMonic_eq_self_iff hm, degree_one, hd]; decide
  have h := congrArg (lcoeff ℤ 1) ((mem_ker_modByMonic hm).mpr hF)
  simp only [F, map_add, map_sub, map_smul, modByMonicHom_apply, h1] at h
  simp [a, m, coeff_one] at h ⊢
  linear_combination h
