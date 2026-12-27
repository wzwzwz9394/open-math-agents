import OMAReductions.R_mo_184918_R1_H2_R1


private lemma nth_prime_ge_add_two : ∀ k : ℕ, k + 2 ≤ Nat.nth Nat.Prime k := by
  intro k
  induction k with
  | zero =>
    exact (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime 0).two_le
  | succ k ih =>
    have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
      Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self k)
    omega

theorem OMA.solution : OMA.R_mo_184918_R1_H2_R1.H1 := by
  refine ⟨fun f hf => (summable_nat_add_iff 7).mp hf, ?_⟩
  intro n
  have h10 : 10 ≤ Nat.nth Nat.Prime (n + 8) := by
    have := nth_prime_ge_add_two (n + 8)
    omega
  have hcast10 : (10 : ℝ) ≤ (Nat.nth Nat.Prime (n + 8) : ℝ) := by exact_mod_cast h10
  have hexp2_lt10 : Real.exp 2 < (10 : ℝ) := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [he2]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hlog_gt2 : 2 < Real.log (Nat.nth Nat.Prime (n + 8) : ℝ) := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le hexp2_lt10 hcast10)
  have hloglog_pos : 0 < Real.log (Real.log (Nat.nth Nat.Prime (n + 8) : ℝ)) :=
    Real.log_pos (by linarith)
  exact ⟨h10, hlog_gt2, hloglog_pos⟩
