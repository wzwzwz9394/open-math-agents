import OMAStatements.S_oeis_a174193

-- Credit: @Mapika (first proof, #13689), @czm111111 (shorter proof).
-- Source: https://oeis.org/A174193, recurrence by R. J. Mathar.

/-!
As in the original proof, cancel the polynomial part and pass to first
differences. Here W is characterized by W²(1-4X)³ = 1. Differentiating
twice gives a certificate for the differences that works at all indices
n ≥ 4 without separate initial values.
-/

open PowerSeries OMA.S_oeis_a174193
namespace Differences
noncomputable section

abbrev D := d⁄dX ℚ
def W : ℚ⟦X⟧ := S * ((1-4*X)^2)⁻¹
def G := num * ((1-X) * (1-4*X)^2)⁻¹
def R := 1 - 3*X^2 - (1-6*X+X^2+34*X^3-26*X^4-4*X^5)*W

lemma dn (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← map_ofNat PowerSeries.C n, derivative_C]

lemma nz : (1-4*X : ℚ⟦X⟧) ≠ 0 := by
  intro e
  simpa using congrArg constantCoeff e

lemma prod : W * (1-4*X)^2 = S := by
  rw [W, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]

lemma ode : (1-4*X) * D W = 6*W := by
  have cat := congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  have c : map (Nat.castRingHom ℚ) catalanSeries = OMA.S_oeis_a174193.C := by
    ext n
    simp [catalanSeries, OMA.S_oeis_a174193.C]
  rw [map_add, map_mul, map_pow, map_X, map_one, c] at cat
  have e : S^2 = 1-4*X := by
    unfold S
    linear_combination 4*X*cat
  have q : W^2 * (1-4*X)^3 = 1 := by
    apply mul_right_cancel₀ nz
    rw [← prod] at e
    linear_combination e
  have h := congrArg D q
  simp [dn] at h
  have nw : W ≠ 0 := by intro he; simp [he] at q
  apply mul_left_cancel₀ (show 2*W*(1-4*X)^2 ≠ 0 from
    mul_ne_zero (mul_ne_zero (by
      intro t
      rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 2] at t
      have := congrArg constantCoeff t
      norm_num at this) nw) (pow_ne_zero _ nz))
  linear_combination h

lemma diff : R = G - X*G := by
  have e : G * ((1-X)*(1-4*X)^2) = num := by
    rw [G, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]
  apply mul_right_cancel₀ (pow_ne_zero 2 nz)
  rw [num, ← prod] at e
  unfold R
  linear_combination -e

/- Rewrite the second-order operator on R as the sum of two multiples
of the first-order identity for W and its derivative. -/
set_option maxHeartbeats 1600000 in
lemma certificate :
    (-404489*X + 2743326*X^2 - 1929552*X^3 - 10287712*X^4) * D (D R) +
    (2270857 - 10366018*X - 8248200*X^2 + 47498400*X^3) * D R +
    (18663680*X - 76226920*X^2) * R =
    7465472*X - 30490768*X^2 + 5075472*X^3 + 5416632*X^4 := by
  have h := congrArg D ode
  simp [R, dn] at h ⊢
  linear_combination
    -(-404489*X + 3552304*X^2 - 4584781*X^3 - 28058824*X^4 +
      51351222*X^5 + 59803888*X^6 - 71371608*X^7 - 10287712*X^8) * h -
    (2270857 - 14098754*X + 808921*X^2 + 72830766*X^3 + 65515882*X^4 -
      186143316*X^5 - 82750984*X^6 - 29659440*X^7) * ode

end
end Differences

open Differences

theorem OMA.solution : type_of% @OMA.S_oeis_a174193.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (coeff (k+5)) certificate
  simp (disch := omega) [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧), coeff_X,
    add_mul, sub_mul, pow_succ, mul_assoc, coeff_succ_X_mul, coeff_derivative] at h
  simp only [Differences.diff, map_sub, coeff_succ_X_mul] at h
  have ha (i : ℕ) : a i = coeff (i+2) G / 2 := rfl
  simp [ha]
  linear_combination h/2
