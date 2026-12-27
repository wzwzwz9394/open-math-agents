import OMAStatements.S_oeis_a291520

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a291520.lean (via LTS Wiki)
-- Robert Price's OEIS entry A291520, Chai Wah Wu's conjecture.
-- Statement formalized by @jleguina. The prior proof gives the parity formula.
-- As in A291568, evaluate only the initial coefficients and cancel the tail.
-- Related proof: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a291568.lean (via LTS Wiki)
open OMA.S_oeis_a291520 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a291520.main := by
  have A (n : ℕ) (hn : 4 ≤ n) : a n = if 2 ∣ n then 4 else 5 := by
    unfold a uhat
    apply le_antisymm
    · refine (Finset.fold_min_le _).2 (.inr ?_)
      split_ifs with h
      · exact ⟨2, by simp [h]; omega, by norm_num [val, delta] <;> omega⟩
      · exact ⟨1, by simp; omega, by norm_num [val, delta] <;> omega⟩
    refine (Finset.le_fold_min _).2 ⟨by split_ifs <;> omega, fun d hd => ?_⟩
    have := Nat.pos_of_mem_divisors hd
    by_cases h : 4 < d
    · have hc : ⌈(4 : ℚ) / d⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by norm_num; positivity,
        (div_le_one (by positivity)).mpr (by exact_mod_cast h.le)⟩
      simp [val, hc, min_def]; split_ifs <;> omega
    have := Nat.dvd_of_mem_divisors hd
    split_ifs <;> interval_cases d <;> norm_num [val, delta] <;> omega
  have P (n : ℕ) (h : 5 < n) : a n = a (n - 2) := by
    rw [A n (by omega), A (n - 2) (by omega)]
    split_ifs <;> omega
  refine ⟨P, .trans ?_ (show -X^1 - 2 • (X^2 + X^3 + X^4 + X^5) = _ by ring)⟩
  ext n
  simp only [mul_sub, mul_one, map_neg, map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  by_cases h : 5 < n
  · rw [P n h]
    simp (disch := omega) [if_neg, if_pos]
  · interval_cases n <;> decide +kernel
