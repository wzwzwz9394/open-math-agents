import OMAStatements.S_mo_481528
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

-- Formal proof history in #38907, #101296, #183199.
-- The derivative is a unit, so the auxiliary series follows from divisibility by X.
-- Perplexity Claude Opus 5.6 High drafted the shortening.
-- Codex GPT-6.3 Astra independently checked this version.
-- Credit: ＠zanperko (Žan Perko), shorter proof

open PowerSeries OMA.S_mo_481528 Nat in
theorem OMA.solution : type_of% @OMA.S_mo_481528.main := by
  intro A h B e n
  have d i : coeff i B = _ := coeff_derivative A i
  have b : constantCoeff B = 1 := by simpa [h] using congrArg constantCoeff e
  -- B is a unit, so the quotient of B - A by X * B is available without inverses.
  have u : IsUnit B := isUnit_iff_constantCoeff.2 (by simp [b])
  obtain ⟨Z,w⟩ := u.mul_right_dvd.2
    (X_dvd_iff.2 (by simp [b, h] : constantCoeff (B - A) = 0))
  have z : Z = 1 + X * Z + X * Z ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero X_ne_zero (pow_ne_zero 2 u.ne_zero))
    linear_combination e - (A - X * B * Z - X * B) * w
  have k : ∀ n q, (R n q : ℚ) = n ! * coeff n (B * Z ^ q) := by
    intro n; induction n with
    | zero => simp [R.eq_1, b, (by simpa using congrArg constantCoeff z : constantCoeff Z = 1)]
    | succ n ih => intro q; induction q with
      | zero =>
        have := congrArg (coeff (n + 1)) (w.trans (mul_assoc ..))
        simp [coeff_succ_X_mul, d] at this
        simp [R,ih,factorial_succ,d]; linear_combination -(n ! * (n + 1) : ℚ) * this
      | succ q iq =>
        have := congrArg (coeff (n + 1)) (by linear_combination B * Z ^ q * z : B * Z ^ (q + 1) = B * Z ^ q + X * (B * Z ^ (q + 1) + B * Z ^ (q + 2)))
        simp [coeff_succ_X_mul] at this
        rw [R]; push_cast; rw [iq,ih,ih,factorial_succ,this]; push_cast; ring
  simp [k,d,factorial_succ]; ring
