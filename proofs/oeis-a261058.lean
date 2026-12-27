import OMAStatements.S_oeis_a261058
import Mathlib

namespace OMA.A261058proof

open PowerSeries

lemma dP : d⁄dX ℚ (1 - 4 * X * (1 - X ^ 2) : ℚ⟦X⟧) = -4 + 12 * X ^ 2 := by
  have h : (1 - 4 * X * (1 - X ^ 2) : ℚ⟦X⟧) = 1 - (4 : ℚ) • X + (4 : ℚ) • X ^ 3 := by
    simp only [smul_eq_C_mul, map_ofNat]; ring
  rw [h, map_add, map_sub, Derivation.map_smul, Derivation.map_smul, derivative_one, derivative_X, derivative_pow,
    derivative_X]
  simp only [smul_eq_C_mul, map_ofNat]
  push_cast; ring

theorem a261058 : type_of% @OMA.S_oeis_a261058.main := by
  intro S F g H hS hS0 hF hg hH n hn
  -- the derivative relations
  have e1 : 2 * (S * d⁄dX ℚ S) = 2 * (6 * X ^ 2 - 2) := by
    have := congrArg (d⁄dX ℚ) hS
    rw [derivative_pow, dP] at this
    norm_num at this
    linear_combination this
  have e2 : F * d⁄dX ℚ S + S * d⁄dX ℚ F = 0 := by
    have := congrArg (d⁄dX ℚ) hF
    rw [Derivation.leibniz, derivative_one] at this
    simp only [smul_eq_mul] at this
    linear_combination this
  -- the ODE for F
  have ode : 2 * ((1 - 4 * X * (1 - X ^ 2)) * d⁄dX ℚ F) = 2 * ((2 - 6 * X ^ 2) * F) := by
    linear_combination 2 * (-(d⁄dX ℚ F)) * hS + 2 * S * e2 - F * e1
  -- H in terms of F
  have hQ : 2 * (1 - X ^ 2) * H = F - 1 := by
    rw [hH]; linear_combination F * hg - hF
  -- coefficient relation T(m)
  have T : ∀ m : ℕ, 3 ≤ m → ((m : ℚ) + 1) * coeff (m + 1) F - (4 * m + 2) * coeff m F
      + (4 * m - 2) * coeff (m - 2) F = 0 := by
    intro m hm
    have := congrArg (coeff m) ode
    rw [show 2 * ((1 - 4 * X * (1 - X ^ 2)) * d⁄dX ℚ F) = C 2 * d⁄dX ℚ F - C 8 * (X ^ 1 * d⁄dX ℚ F) + C 8 * (X ^ 3 * d⁄dX ℚ F) by
          simp only [map_ofNat]; ring,
        show 2 * ((2 - 6 * X ^ 2) * F) = C 4 * F - C 12 * (X ^ 2 * F) by simp only [map_ofNat]; ring] at this
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_derivative] at this
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show m - 1 + 1 = m by omega, show m - 3 + 1 = m - 2 by omega] at this
    have c1 : ((m - 1 : ℕ) : ℚ) = m - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have c3 : ((m - 3 : ℕ) : ℚ) = m - 3 := by rw [Nat.cast_sub (by omega)]; simp
    rw [c1, c3] at this
    linear_combination this / 2
  have q : ∀ k, coeff (k + 2) F = 2 * (coeff (k + 2) H - coeff k H) := by
    intro k
    have := congrArg (coeff (k + 2)) hQ
    rw [show 2 * (1 - X ^ 2) * H = C 2 * H - C 2 * (X ^ 2 * H) by simp only [map_ofNat]; ring] at this
    simp only [map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_one] at this
    simp at this
    linear_combination -this
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  have T1 := T (k + 6) (by omega)
  have T2 := T (k + 5) (by omega)
  simp only [q, Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, add_assoc, Nat.reduceAdd] at T1 T2 ⊢
  linear_combination (1 / 2 : ℚ) * T1 + (5 / 2 : ℚ) * T2

end OMA.A261058proof

theorem OMA.solution : type_of% @OMA.S_oeis_a261058.main := OMA.A261058proof.a261058
