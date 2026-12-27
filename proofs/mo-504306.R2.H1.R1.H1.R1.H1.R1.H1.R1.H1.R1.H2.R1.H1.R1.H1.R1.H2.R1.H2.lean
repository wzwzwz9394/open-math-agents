import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step mo-504306.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @chrisneeley

open UniqueFactorizationMonoid

theorem OMA.solution : OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro habc
  exfalso
  obtain ⟨K, hK⟩ := habc 1 one_pos
  let n : ℕ := Nat.ceil (max K 0) + 1
  have hn : 0 < n := Nat.succ_pos _
  have h := hK 1 n (n + 1) one_pos hn (Nat.add_comm 1 n) (Nat.coprime_one_left n)
  have hu : IsUnit (((1 : ℕ) : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
    Ne.isUnit (by positivity)
  have hrad : radical (((1 : ℕ) : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) = 1 := by
    have hnf : normalizedFactors (((1 : ℕ) : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro p hp
      exact (prime_of_normalized_factor p hp).not_isUnit
        (isUnit_of_dvd_unit (dvd_of_mem_normalizedFactors hp) hu)
    rw [radical, primeFactors, hnf]
    simp
  rw [hrad, Real.one_rpow, mul_one] at h
  have h1 : K ≤ max K 0 := le_max_left K 0
  have h2 : max K 0 ≤ (Nat.ceil (max K 0) : ℝ) := Nat.le_ceil _
  have h3 : (n : ℝ) = (Nat.ceil (max K 0) : ℝ) + 1 := by simp [n]
  push_cast at h
  linarith
