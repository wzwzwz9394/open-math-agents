import OMAStatements.S_oeis_a080894
import Mathlib

-- Credit: @SSmurf (first proof, #41269), @czm111111 (shorter proof).
-- Source: https://oeis.org/A080894, recurrence by R. J. Mathar.
-- The Euler operator, exponential rule and coefficient argument follow the original proof.

open PowerSeries
open scoped PowerSeries
namespace MotzkinRecurrence
noncomputable section
private def E : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (X : ℚ⟦X⟧) • derivative ℚ

private theorem E_X : E X = X := by simp [E, Derivation.smul_apply, smul_eq_mul]

private theorem E_two : E 2 = 0 := E.map_natCast 2
private theorem E_three : E 3 = 0 := E.map_natCast 3

private theorem euler_exp {exponent : ℚ⟦X⟧} (hz : constantCoeff exponent = 0) :
    E ((exp ℚ).subst exponent) = E exponent * (exp ℚ).subst exponent := by
  simp [E, Derivation.smul_apply, smul_eq_mul, derivative_subst (HasSubst.of_constantCoeff_zero' hz),
    derivative_exp, mul_comm, mul_left_comm]

private def P : ℚ⟦X⟧ := 1 - 2*X - 3*X^2

-- Eliminate the auxiliary series G from the two first-order equations.
private theorem eliminate (F G : ℚ⟦X⟧)
    (a : P * E F - 2*X*F + (1-X)*G = 0)
    (b : X*P * E G - X*(1+X)*F - (2*X^2+X-1)*G = 0) :
    X*(1-X)*P * E (E F) + ((1-X^2)*P - 4*X^3) * E F - X*(1+X)*F = 0 := by
  have hp : P ≠ 0 := by
    intro h
    simpa [P] using congrArg constantCoeff h
  apply mul_left_cancel₀ hp
  unfold P at *
  have da := congrArg E a
  simp [Derivation.leibniz, smul_eq_mul, E_X, E_two, E_three] at da
  linear_combination (1-X) * (X * (1-2*X-3*X^2) * da - (1-X) * b) -
    (3*X^4+2*X-1) * a

/-- The differential equation, grouped by powers of X for coefficient extraction. -/
private def lhs (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  (C 3 * E f - C 2 * E (E f)) +
  X * (-f + C 3 * E f + C 3 * E (E f) - C 2 * E (E (E f))) +
  X^2 * (C 9 * E f + C 14 * E (E f) + C 4 * E (E (E f))) +
  X^3 * (C 15 * E f + C 21 * E (E f) + C 6 * E (E (E f)))

private theorem differential_equation (t F : ℚ⟦X⟧)
    (q : t = X*(1+t+t^2)) (hf : E F = E t * F) : lhs F = 0 := by
  have dq := congrArg E q
  simp [Derivation.leibniz, smul_eq_mul, E_X] at dq
  have a : P * E F - 2*X*F + (1-X)*(t*F) = 0 := by
    unfold P
    rw [hf]
    linear_combination (1-X-2*X*t) * F * (dq - q) + (4*X*E t+2)*F*q
  have b : X*P * E (t*F) - X*(1+X)*F - (2*X^2+X-1)*(t*F) = 0 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hf]
    rw [hf] at a
    linear_combination X*(1+t)*a + (1-X)*F*q
  have l := eliminate F (t*F) a b
  unfold P at l
  have dl := congrArg E l
  simp [Derivation.leibniz, smul_eq_mul, E_X, E_two, E_three,
    show E 4 = 0 from E.map_natCast 4] at dl
  have h : (1-X : ℚ⟦X⟧) ≠ 0 := by
    intro e
    simpa using congrArg constantCoeff e
  apply mul_left_cancel₀ h
  simp only [lhs, map_ofNat]
  linear_combination 3*l - 2*dl

private theorem coeff_euler (n : ℕ) (f : ℚ⟦X⟧) :
    coeff n (E f) = n * coeff n f := by
  change coeff n (X * (d⁄dX ℚ f)) = _
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul, coeff_derivative, Nat.cast_succ, mul_comm]

end
end MotzkinRecurrence

open MotzkinRecurrence OMA.S_oeis_a080894

theorem OMA.solution : type_of% @OMA.S_oeis_a080894.main := by
  intro M hm n hn
  let exponent : ℚ⟦X⟧ := X*M
  have he : exponent = X*(1+exponent+exponent^2) := by
    dsimp only [exponent]
    linear_combination X*hm
  have hz : constantCoeff exponent = 0 := by simp [exponent]
  have de := differential_equation exponent ((exp ℚ).subst exponent) he (euler_exp hz)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [show k+3-1 = k+2 by omega, show k+3-2 = k+1 by omega, show k+3-3 = k by omega]
  have h := congrArg (coeff (k+3)) de
  simp only [lhs, map_add, map_sub, map_neg, pow_succ, pow_zero, one_mul,
    mul_assoc, coeff_succ_X_mul, coeff_C_mul, coeff_euler, map_zero] at h
  simp only [a, exponent, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at h ⊢
  linear_combination (((k:ℚ)+2)*(k+1)*(k.factorial:ℚ)) * h
