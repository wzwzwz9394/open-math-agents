import OMAStatements.S_oeis_a059297

-- Credit: @prasledi (first proof, #28016), @MMexicann (#124581), @czm111111 (shorter proof).
-- Source: https://oeis.org/A059297 and https://oeis.org/A137452.
-- Use the reverse product and the Taylor translation of #124581.
-- Differentiate the translated Abel polynomial to remove one
-- row and one column at a time.

namespace OMA.S_oeis_a059297.Proof
open OMA.S_oeis_a059297 Polynomial Finset

private noncomputable def abel : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => X * (X - C ((n + 1 : ℕ) : ℤ)) ^ n

private lemma entry (n j : ℕ) : A137452 n j = (abel n).coeff j := by
  cases n <;> simp [abel, A137452, coeff_one, eq_comm]

private lemma row_degree (n : ℕ) : (abel n).natDegree ≤ n := by
  cases n with
  | zero => simp [abel]
  | succ n =>
    apply natDegree_mul_le.trans
    simp only [natDegree_X, natDegree_pow, natDegree_X_sub_C, mul_one]
    omega

private lemma translate (p : ℤ[X]) (N k : ℕ) (hp : p.natDegree < N) :
    (∑ j ∈ range N, p.coeff j * ((j.choose k : ℤ) * (k : ℤ) ^ (j - k))) =
      (taylor (k : ℤ) p).coeff k := by
  conv_rhs => rw [as_sum_range' p N hp]
  simp only [map_sum, finsetSum_coeff, taylor_monomial, coeff_C_mul, coeff_X_add_C_pow]
  exact sum_congr rfl fun j _ => by ac_rfl

private lemma shift_deriv (n k : ℕ) :
    derivative (taylor ((k:ℤ)+1) (abel (n+1))) =
      C ((n:ℤ)+1) * taylor (k:ℤ) (abel n) := by
  cases n with
  | zero => simp [abel]
  | succ n =>
    simp only [abel, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, Nat.cast_succ]
    rw [derivative_mul, derivative_pow]
    simp [pow_succ]
    ring

private lemma shifted (n k : ℕ) :
    (taylor (k:ℤ) (abel n)).coeff k = if n = k then 1 else 0 := by
  induction k generalizing n with
  | zero => cases n <;> simp [abel]
  | succ k ih =>
    cases n with
    | zero => simp [abel, coeff_one]
    | succ n =>
      have h := congrArg (fun p : ℤ[X] => p.coeff k) (shift_deriv n k)
      simp only [coeff_derivative, coeff_C_mul, ih] at h
      apply mul_right_cancel₀ (show (k:ℤ)+1 ≠ 0 by omega)
      rw [Nat.cast_succ, h]
      by_cases e : n = k <;> simp [e]

private lemma reverse_mul (N : ℕ) : block A137452 N * block A059297 N = 1 := by
  ext i k
  simp only [block, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j => A137452 i j * A059297 j k) N]
  simp only [entry, A059297]
  rw [translate _ _ _ ((row_degree i).trans_lt i.isLt), shifted]
  exact if_congr Fin.val_inj rfl rfl

end OMA.S_oeis_a059297.Proof

open OMA.S_oeis_a059297.Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a059297.main := fun N =>
  ⟨mul_eq_one_comm.mp (reverse_mul N), reverse_mul N⟩
