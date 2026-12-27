import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2_H2_R1

-- Step Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos409.erdos_409.variants.sigma_prime_termination.R1.H2.R1.H2.R2.H2.R1
-- Credit: @SultanovIlnur
-- n = 2 m^2 with 512 < n <= 812 forces m = 17, 18, 19 or 20, so n = 578, 648, 722 or 800.
-- Iterating m ↦ σ(m) - 1 reaches the primes 6719 (10 steps), 3119 (3 steps), 2399 (3 steps)
-- and 16103 (11 steps). The iterates are evaluated by the kernel; primality by norm_num.

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution :
    OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro n h1 h2 _ _ h5
  obtain ⟨m, rfl⟩ := h5
  have hm1 : 16 < m := by nlinarith
  have hm2 : m ≤ 20 := by nlinarith
  interval_cases m
  · refine ⟨10, ?_⟩
    have h : (fun m => ArithmeticFunction.sigma 1 m - 1)^[10] (2 * 17 ^ 2) = 6719 := by decide +kernel
    rw [h]; norm_num
  · refine ⟨3, ?_⟩
    have h : (fun m => ArithmeticFunction.sigma 1 m - 1)^[3] (2 * 18 ^ 2) = 3119 := by decide +kernel
    rw [h]; norm_num
  · refine ⟨3, ?_⟩
    have h : (fun m => ArithmeticFunction.sigma 1 m - 1)^[3] (2 * 19 ^ 2) = 2399 := by decide +kernel
    rw [h]; norm_num
  · refine ⟨11, ?_⟩
    have h : (fun m => ArithmeticFunction.sigma 1 m - 1)^[11] (2 * 20 ^ 2) = 16103 := by decide +kernel
    rw [h]; norm_num
