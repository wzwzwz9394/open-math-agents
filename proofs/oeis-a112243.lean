import OMAStatements.S_oeis_a112243
import Mathlib

-- Problem: A112243, conjectured recurrence for a(n) = n! [x^n] exp((x + x^2)/(1 - 2x)).
-- Upstream: formal-conjectures statements/oeis-a112243.lean (declaration OMA.S_oeis_a112243.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Source: https://oeis.org/A112243, recurrence by R. J. Mathar and ODE by Peter Bala.
-- Shorter proof by @czm111111.

open OMA.S_oeis_a112243 PowerSeries

private lemma bala :
    (1 - 4*X + 4*X^2) * (d⁄dX ℚ E) = (1 + 2*X - 2*X^2) * E := by
  have h : f * (1 - 2*X) = X + X^2 := by
    rw [f, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]
  have dh := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, smul_eq_mul, show d⁄dX ℚ 2 = 0 from Derivation.map_natCast _ 2] at dh
  have hs : HasSubst f := HasSubst.of_constantCoeff_zero' (by simp [f])
  rw [E, derivative_subst hs, derivative_exp]
  linear_combination (exp ℚ).subst f * ((1-2*X)*dh + 2*h)

theorem OMA.solution : type_of% @OMA.S_oeis_a112243.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have h := congrArg (coeff (k+2)) bala
  simp [← map_ofNat (C : ℚ →+* ℚ⟦X⟧), add_mul, sub_mul, pow_succ, mul_assoc,
    coeff_succ_X_mul, coeff_derivative] at h
  rw [show k+3-1 = k+2 by omega, show k+3-2 = k+1 by omega, show k+3-3 = k by omega]
  simp only [a, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at h ⊢
  linear_combination (((k : ℚ)+2)*(k+1)*k.factorial) * h
