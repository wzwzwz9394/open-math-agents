import OMAStatements.S_oeis_a115399
import Mathlib

open OMA.S_oeis_a115399 Polynomial Finset
theorem P (N : ℕ) (v : ℤ[X]) (o : v = X^2*(1+X)) : ∃ s : ℤ[X], (∀ n < 2*N, s.coeff n = (-1)^n*a n) ∧ v*(1+4*v)*derivative s+(1+2*v)*derivative v*s = derivative v-v^N*((-1)^N*N.centralBinom*derivative v) := by
  refine ⟨∑ k ∈ range N, C ((-1)^k*catalan k : ℤ)*v^k,?_,?_⟩
  · intro n h
    rw [a,finset_sum_coeff,mul_sum]
    simp_rw [o,coeff_C_mul,mul_pow,← pow_mul,coeff_X_pow_mul',coeff_one_add_X_pow]
    symm
    apply sum_subset_zero_on_sdiff
    · grind
    · grind
    intro k _
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by grind)
    grind [neg_one_pow_eq_or ℤ r]
  induction' N with N h
  · simp
  have a := congrArg (Nat.cast (R := ℤ[X])) (Nat.eq_of_mul_eq_mul_left N.succ_pos (by grind [N.succ_mul_centralBinom_succ,succ_mul_catalan_eq_centralBinom N]) : (N+1).centralBinom = (4*N+2)*catalan N)
  have e : v*derivative (v^N) = N*v^N*derivative v := by
    cases N <;> simp [derivative_pow]
    ring
  simp [pow_succ,derivative_pow,sum_range_succ,← succ_mul_catalan_eq_centralBinom N] at *
  linear_combination h+(-1)^N*(catalan N:ℤ[X])*(1+4*v)*e-derivative v*v^N*v*(-1)^N*a
theorem OMA.solution : type_of% @OMA.S_oeis_a115399.main := by
  intro n h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨s,q,t⟩ := P (m+5) _ rfl
  rw [mul_pow,← pow_mul] at t
  replace t := congrArg (coeff · (m+5)) t
  obtain _|m := m <;> simp (disch := omega) [sq,mul_add,add_mul,mul_assoc,coeff_X_pow_mul',coeff_derivative,coeff_X,q] at t
  · grind
  grind [neg_one_pow_eq_or ℤ m]
