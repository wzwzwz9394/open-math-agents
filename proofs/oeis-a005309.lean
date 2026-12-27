import OMAStatements.S_oeis_a005309

open PowerSeries OMA.S_oeis_a005309 Finset

-- Keep the coefficients through degree seven, where the proposed
-- recurrence would give 64 in place of the actual coefficient 60.
def M (a b : List ℤ) := (List.range 8).map fun i =>
  ∑ j ∈ range (i+1), a.getD j 0 * b.getD (i-j) 0

def R (f : PowerSeries ℤ) a := ∀ i < 8, coeff i f = List.getD a i 0

lemma mul {f g a b} (u : R f a) (v : R g b) : R (f*g) (M a b) := fun i h => by
  simp [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,M,h]
  exact sum_congr rfl fun j k => by simp at k; simp [u j (by omega),v (i-j) (by omega)]

lemma pow {f a} (u : R f a) : ∀ n, R (f^n) ((M a)^[n] [1])
  | 0 => fun i _ => by cases i <;> simp
  | n+1 => by rw [pow_succ',Function.iterate_succ_apply']; exact mul u (pow u n)

def Q : ℕ → List ℤ
  | 0 => [1]
  | n+1 => M (Q n) ((M ((List.range 8).map fun m =>
      if m = 0 then 1 else if n+1 ∣ m then 2 else 0))^[n] [1])

lemma q n : R (∏ k ∈ Icc 1 n, fermionicFactor k ^ (k-1)) (Q n) := by
  induction n with
  | zero => intro i _; cases i <;> simp [Q]
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega)]
    exact mul ih (pow (fun i h => by simp [fermionicFactor,h]) n)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005309.main) := by
  intro h
  have t := congrArg (coeff (6+1)) h
  rw [add_mul,mul_assoc,map_add,coeff_C_mul,coeff_succ_X_mul] at t
  rw [map_neg,map_add,map_sub,coeff_C_mul,coeff_C_mul] at t
  simp [coeff_X_pow,coeff_X,A005309,q 7 7 (by decide),q 6 6 (by decide)] at t
  revert t
  decide
