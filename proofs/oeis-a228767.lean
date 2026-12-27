import OMAStatements.S_oeis_a228767
import Mathlib

open PowerSeries Finset OMA.S_oeis_a228767
theorem U (k : ℕ) : term (k + 1) = -((2 * k + 1) * (2 + 4 ^ k) / 2 + bernoulli' (2 * k + 1)) := by
  have h (x : ℚ) := congrArg (Polynomial.eval x) (Polynomial.sum_bernoulli (2 * k))
  have g := Polynomial.bernoulli_eval_one_add (2 * k + 1) 1
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, Polynomial.eval_smul] at h
  have : term (k + 1) = ∑ i ∈ range (2 * k + 2), (((2 * k + 1).choose i : ℚ) • (Polynomial.bernoulli i).eval 1 + ((2 * k + 1).choose i : ℚ) • (Polynomial.bernoulli i).eval 2) * (-1 / 2) := by
    rw [term, transformed]
    refine sum_congr rfl fun i hi => ?_
    have : (-1 : ℚ) ^ (2 * k + 1 - i) * (-1) ^ i = -1 := by rw [← pow_add]; exact Odd.neg_one_pow (by grind)
    grind [input, smul_eq_mul]
  rw [this, ← sum_mul, sum_add_distrib, sum_range_succ, h, sum_range_succ, h]
  norm_num [pow_mul] at *
  grind
theorem V (k : ℕ) : term (k + 2) = (8 + 4 ^ (k + 2)) * (1 - 2 * (k + 2)) / 8 := by
  rw [U, bernoulli'_eq_zero_of_odd (by simp) (by omega)]
  grind
theorem OMA.solution : type_of% @OMA.S_oeis_a228767.main := by
  have a : term 1 = -2 := by norm_num [U]
  have : term 0 = 0 := rfl
  refine ⟨a, V, ?_⟩
  ext (_ | _ | _ | _ | _ | _ | n) <;> simp [pow_succ, mul_add, add_mul, mul_sub, sub_mul, coeff_X, ← map_ofNat C, mul_assoc, coeff_succ_X_mul, V, *] <;> grind
