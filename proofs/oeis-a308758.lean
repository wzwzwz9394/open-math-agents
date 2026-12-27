import OMAStatements.S_oeis_a308758
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

open OMA.S_oeis_a308758 PowerSeries Finset

-- Separate the term with zero copies of the new part and
-- shift all the remaining multiplicities by one.
theorem steps (d : ℕ) (h : 0<d) (f : ℕ → ℤ) :
    (1-X^d)*mk (accumulate d f) = mk f ∧
    (1-X^d)*mk (weighted d f) = X^d*mk (accumulate d f) := by
  constructor <;> ext n <;>
    simp only [sub_mul, one_mul, map_sub, coeff_mk, coeff_X_pow_mul'] <;>
    by_cases g : d ≤ n
  all_goals first
    | simp [g, Nat.div_eq_of_lt (not_le.mp g), weighted, accumulate]
    | obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' g
      simp only [Nat.le_add_left, if_true, Nat.add_sub_cancel, weighted, accumulate, Nat.add_div_right _ h]
      rw [sum_range_succ']
      simp [Nat.mul_add, Nat.add_sub_add_right, add_mul, sum_add_distrib]

set_option maxHeartbeats 700000 in
theorem gf : ((1-X)^5*(1+X)^3*(1+X^2)^2*(1+X+X^2)^2 : ℤ⟦X⟧)*mk a =
    X^4*(1+X+X^2+X^3+X^4+X^5+X^6) := by
  have o : (1-X)*mk ones = 1 := by
    ext (_|n) <;> simp [sub_mul,coeff_succ_X_mul,ones]
  have y : mk a = X^4*(mk partCount+mk pWeight+mk qWeight) := by
    ext n
    simp only [coeff_mk,coeff_X_pow_mul',a,map_add]
  have z : (1-X : ℤ⟦X⟧) ≠ 0 := by
    intro h
    simpa [coeff_X] using congrArg (coeff 0) h
  apply mul_left_cancel₀ z
  rw [y]
  have u := steps 2 (by decide) ones
  have v := steps 3 (by decide) pairs
  have w := steps 4 (by decide) triples
  have q := (steps 4 (by decide) (weighted 3 pairs)).1
  let A := (1-X : ℤ⟦X⟧)
  let B := (1-X^2 : ℤ⟦X⟧)
  let D := (1-X^3 : ℤ⟦X⟧)
  let H := (1-X^4 : ℤ⟦X⟧)
  linear_combination (norm := ring!) X^4 * (A*B*D^2*H*(w.2+q) + A*B*D^2*w.1 +
    A*B*D*H*(v.2) + A*B*(1-X^7)*v.1 + (1-X^7)*(A*u.1+o))

theorem OMA.solution : type_of% @OMA.S_oeis_a308758.main := by
  refine ⟨gf, fun n hn => ?_⟩
  have h := gf
  rw [show ((1-X)^5*(1+X)^3*(1+X^2)^2*(1+X+X^2)^2 : ℤ⟦X⟧) =
        1-X^2-C 2*X^3-C 2*X^4+C 2*X^5+C 3*X^6+C 4*X^7-C 4*X^9-C 3*X^10
          -C 2*X^11+C 2*X^12+C 2*X^13+X^14-X^16 by norm_num; ring,
      show (X^4*(1+X+X^2+X^3+X^4+X^5+X^6) : ℤ⟦X⟧) = X^4+X^5+X^6+X^7+X^8+X^9+X^10 by ring] at h
  have e := congrArg (coeff n) h
  simp (disch := omega) only [if_pos,if_neg,sub_mul,add_mul,one_mul,mul_assoc,map_sub,
    map_add,coeff_C_mul,coeff_X_pow_mul',coeff_mk,coeff_X_pow] at e
  omega
