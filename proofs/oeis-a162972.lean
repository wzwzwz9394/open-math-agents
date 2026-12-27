import OMAStatements.S_oeis_a162972
open OMA.S_oeis_a162972 PowerSeries

namespace OMA_A162972_Proof

noncomputable def L (n : ℕ) : ℚ := coeff n logOneSub
noncomputable def P (n : ℕ) : ℚ := coeff n (expNeg * logOneSub)
noncomputable def Q (n : ℕ) : ℚ := coeff n (expNeg * geom)

noncomputable def d (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n expNeg
noncomputable def l (n : ℕ) : ℚ := (n.factorial : ℚ) * L n
noncomputable def p (n : ℕ) : ℚ := (n.factorial : ℚ) * P n
noncomputable def q (n : ℕ) : ℚ := (n.factorial : ℚ) * Q n

lemma geom_eq : geom = 1 + X * geom := by
  ext n
  cases n <;> simp [geom, coeff_succ_X_mul]

lemma dexp : d⁄dX ℚ expNeg = -expNeg := by
  ext n
  rw [coeff_derivative, map_neg]
  simp only [expNeg, coeff_mk]
  rw [Nat.factorial_succ]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma dlog : d⁄dX ℚ logOneSub = -geom := by
  ext n
  rw [coeff_derivative, map_neg]
  simp only [logOneSub, geom, coeff_mk, if_neg (Nat.succ_ne_zero n)]
  push_cast
  field_simp

lemma ra (j : ℕ) : a (j + 1) = ((j : ℚ) + 1) * a j + ((j : ℚ) + 1) * d j + p (j + 1) - l (j + 1) := by
  have h : coeff (j + 1) egf = coeff j egf + coeff j expNeg + P (j + 1) - L (j + 1) := by
    unfold P L egf
    conv_lhs => rw [geom_eq, mul_add, mul_one, map_add, mul_left_comm, coeff_succ_X_mul]
    simp only [map_add, map_sub, sub_mul, one_mul, coeff_succ_X_mul]
    ring
  unfold a d p l
  rw [h, Nat.factorial_succ]
  push_cast
  ring

lemma rp (j : ℕ) : p (j + 1) = -p j - q j := by
  have h := congrArg (coeff j) ((d⁄dX ℚ).leibniz expNeg logOneSub)
  rw [coeff_derivative, dlog, dexp] at h
  simp only [smul_eq_mul, map_add, mul_neg, map_neg, mul_comm logOneSub, neg_mul] at h
  unfold p q P Q
  rw [Nat.factorial_succ]
  push_cast
  linear_combination (j.factorial : ℚ) * h

lemma rq (j : ℕ) : q (j + 1) = ((j : ℚ) + 1) * q j + d (j + 1) := by
  unfold q d Q
  conv_lhs => rw [geom_eq, mul_add, mul_one, map_add, mul_left_comm, coeff_succ_X_mul]
  rw [Nat.factorial_succ]
  push_cast
  ring

lemma rd (j : ℕ) : d (j + 1) = -d j := by
  simp only [d, expNeg, coeff_mk, Nat.factorial_succ]
  have : (j.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma rl (j : ℕ) : l (j + 2) = ((j : ℚ) + 1) * l (j + 1) := by
  simp only [l, L, logOneSub, coeff_mk, Nat.succ_ne_zero, if_false, Nat.factorial_succ (j + 1)]
  push_cast
  field_simp
  ring

lemma sol : type_of% @main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  simp only [Nat.reduceSubDiff, ra, rp, rq, rd, rl]
  push_cast
  ring

end OMA_A162972_Proof


theorem OMA.solution : type_of% @OMA.S_oeis_a162972.main := OMA_A162972_Proof.sol
