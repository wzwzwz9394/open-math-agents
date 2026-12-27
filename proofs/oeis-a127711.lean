import OMAStatements.S_oeis_a127711
import Mathlib
open Matrix Nat

open OMA.S_oeis_a127711

-- triangle = diag(catalan)⁻¹ * U with U a unit lower-triangular integer matrix, so its inverse is U⁻¹ * diag(catalan).
theorem OMA.solution : type_of% @OMA.S_oeis_a127711.main := fun N i j => by
  let U := of fun r c : Fin (N + 1) => if c.1 ≤ r ∧ r.1 ≤ 2 * c then (1 : ℤ) else 0
  have h : IsUnit U.det := by
    rw [U.det_of_isLowerTriangular fun r c h => if_neg (by simp_all)]
    simp [U, two_mul]
  have c (k : ℕ) : fib (k + 1) ≠ 0 := (fib_pos.2 (succ_pos k)).ne'
  use U⁻¹ i j * fib (j.1 + 1)
  rw [inv_eq_left_inv (B := (algebraMap ℤ ℚ).mapMatrix U⁻¹ * .diagonal (fun k => (fib (k.1 + 1) : ℚ)))]
  · simp [mul_diagonal]
  rw [mul_assoc, show diagonal _ * triangle N = (algebraMap ℤ ℚ).mapMatrix U by
    ext
    simp [triangle, U, c], ← map_mul, U.nonsing_inv_mul h, map_one]
