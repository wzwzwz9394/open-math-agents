import OMAStatements.S_oeis_a212339
import Mathlib.Tactic.LinearCombination

open OMA.S_oeis_a212339 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a212339.main := by
  let d := ((1-2*X)*(1+X+X^2) : ℚ⟦X⟧)
  have e (f) : d * mk (shortBranches f) = mk f := by
    rw [show d = 1-X^1-X^2-C 2*X^3 by rw [map_ofNat]; ring]
    ext (_|_|_|k) <;> simp [sub_mul,mul_assoc,coeff_X_pow_mul',shortBranches] <;> ring
  have z : d*zeroMarks = 1 := by rw [zeroMarks,e]; ext; simp [coeff_one]
  have y : d*mk a = markedRoot := by rw [a,e]; ext; simp
  linear_combination (norm := (unfold markedRoot shortLeft; ring)) d^2*y + X*(d*zeroMarks+1-d*shortLeft)*z
