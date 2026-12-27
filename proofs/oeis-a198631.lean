import OMAStatements.S_oeis_a198631
import Mathlib

open OMA.S_oeis_a198631 PowerSeries Finset Nat
theorem Z n k (h : n < k) : T n k = 0 := by fun_induction T n k <;> grind
theorem K e (a : exp ℚ*e = 1) n : let h := 2*(1+e)⁻¹
    let F i := h*(1-h+1)^i
    let G (i k : ℕ) := (-1/2:ℚ)^k*(i+1)*(2*k+i)!/(k+i+1)!
    let S n i N := ∑ k ∈ range N, G i k * T n k
    ∀ i, n ! * coeff n (F i) = S n i (n+1) := by
  have c := congr((d⁄dX ℚ $a, constantCoeff $a))
  simp [derivative_exp] at c
  intro h F G S i
  have d : 2*d⁄dX ℚ h = h*(2-h) := by simp [h, two_mul]; grind [PowerSeries.mul_inv_cancel (1+e) (by simp [c])]
  have P n i N : S (n+1) i (N+1) = (i+1)/2*S n (i+1) N - i*S n i N + (2*N+1)*G i N * T n N := by
    induction' N with k <;> simp [S, sum_range_succ, T] at *
    have : G i (k+1) = (i+1)/2*G (i+1) k - (i+2*k+1)*G i k := by
      simp [G, mul_add, ← add_assoc, add_right_comm _ 1, factorial_succ]
      field_simp
      ring
    grind
  induction' n with n ih generalizing i
  · simp [F, h, two_mul, S, G, T, c, factorial_succ]
    norm_num
    field_simp
  have := congr(coeff n $(show 2•(d⁄dX ℚ (F i)+i•F i) = (i+1)•F (i+1) by
    simp [F]
    cases i <;> grind))
  rw [P, Z, ← ih, ← ih]
  simp [coeff_derivative, factorial_succ, -nsmul_eq_mul] at *
  linear_combination n ! * this/2
  simp
theorem OMA.solution : type_of% @OMA.S_oeis_a198631.main := by
  intro n
  have := K _ exp_mul_exp_neg_eq_one n 0
  simp [r, evalNegHom] at *
  rw [this]
  congr! 1 with k
  have : (2*k)! = 2^k*k !*(2*k-1)‼ := by
    rw [← doubleFactorial_two_mul]
    cases k
    · rfl
    apply factorial_eq_mul_doubleFactorial
  simp [this, factorial_succ, div_pow]
  field_simp
