import OMAStatements.S_mo_449981

-- Original formal proof by @ivillar (#31247). Incumbent by @BillyBlaz (#124689).
-- Formal proof history in #31247, #46290, #124689.
-- Count copies of the largest part in reverse order using a direct bijection.
-- Perplexity GPT-6.3 Astra High drafted the shortening.
-- Codex GPT-6.3 Astra independently checked this version.
open OMA.S_mo_449981 PowerSeries Finset Nat

theorem OMA.solution : type_of% @OMA.S_mo_449981.main := by
  intro m n hm
  suffices ∀ n q, R m n q = coeff (m ^ (n + 1) * (q + 1) - 1) (series m n) by
    simpa using this n 0
  apply Nat.rec
  · simp [R, series, geometric]
  · intro n ih q
    have h := Nat.pow_pos (n:=n+1) hm
    -- Count copies of the largest part first, in reverse recurrence order.
    rw [R, ← sum_range_reflect, series, mul_comm (series m n), coeff_mul,
      sum_antidiagonal_eq_sum_range_succ_mk, pow_succ m (n + 1), mul_assoc,
      succ_eq_add_one,Nat.sub_add_cancel (Nat.mul_pos h (by positivity))]
    simp [geometric, ite_mul, ← sum_filter]
    refine sum_bij (fun j _ => m ^ (n + 1) * j) ?_ ?_ ?_ ?_
    · simp [Nat.mul_lt_mul_left h]
    · simp; grind
    · simp [dvd_def,and_imp]
      rintro _ a j rfl
      exact ⟨j,(Nat.mul_lt_mul_left h).mp a,rfl⟩
    · intro j hj
      rw [ih, Nat.sub_right_comm _ 1 j, Nat.sub_add_cancel (by simp at hj; omega),
        Nat.mul_sub, Nat.sub_right_comm]
