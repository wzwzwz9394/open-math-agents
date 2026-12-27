import OMAStatements.S_oeis_a174016
open PowerSeries OMA.S_oeis_a174016

noncomputable abbrev D := d⁄dX ℚ

lemma o (S T : ℚ⟦X⟧) (q : T = S) : 2 * S ^ 2 * D T = D (S ^ 2) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a174016.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  set A := (-1 + 4 * X + S) * (2 - 4 * X)⁻¹ with e
  have q : C 4 * D A - C 24 * D A * X + C 48 * D A * X ^ 2 - C 64 * D A * X ^ 4 - C 48 * A * X ^ 2 + C 32 * A * X ^ 3 =
      C 4 - C 8 * X + C 24 * X ^ 2 - C 32 * X ^ 3 := by
    have h := o S (A * (2 - 4 * X) - (-1 + 4 * X)) (by rw [e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 4)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
