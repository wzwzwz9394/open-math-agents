import OMAStatements.S_oeis_a157100

open PowerSeries OMA.S_oeis_a157100

-- Credit: @caa1982 (first Lean proof, #22214), @czm111111 (shorter proof).
-- Source: https://oeis.org/A157100, recurrence by R. J. Mathar.

private theorem nC (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : PowerSeries ℚ) = C (OfNat.ofNat n : ℚ) :=
  (map_ofNat C n).symm

private theorem cXd (F : PowerSeries ℚ) (k : ℕ) : coeff k (X * d⁄dX ℚ F) = coeff k F * k := by
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

private theorem ode : (X - 5 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 - 4 * X ^ 5) * d⁄dX ℚ A +
    (1 - 4 * X + 6 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4) * A = 1 - 3 * X ^ 2 := by
  have q : X * (1 - X) * A ^ 2 - A + (1 + X) = 0 := by
    have h := congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
    have u : constantCoeff (X * (1 - X ^ 2) : ℚ⟦X⟧) = 0 := by simp
    have e := congrArg (substAlgHom (HasSubst.of_constantCoeff_zero' u)) h
    simp only [map_add, map_mul, map_pow, map_one, map_X, substAlgHom_X, coe_substAlgHom] at e
    unfold A
    linear_combination (1 + X) * e
  have h := congrArg (d⁄dX ℚ) q
  simp [Derivation.leibniz, smul_eq_mul] at h
  -- Complete the square of the derivative coefficient modulo the quadratic relation.
  linear_combination (X * (1 - X)) * (2 * (X * (1 - X)) * A - 1) * h -
    (4 * (X * (1 - X)) ^ 2 * d⁄dX ℚ A + (1 - 2 * X) * (2 * (X * (1 - X)) * A + 1)) * q

theorem OMA.solution : type_of% @OMA.S_oeis_a157100.main := by
  intro n hn
  have e := congrArg (coeff n) ode
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp only [nC, sub_mul, add_mul, pow_succ, pow_zero, one_mul, mul_assoc, map_add,
    map_sub, coeff_C_mul, cXd, coeff_succ_X_mul, coeff_derivative, coeff_X,
    coeff_one] at e
  simp at e
  push_cast at e ⊢
  linarith
