import OMAReductions.R_oeis_a283239_R1_H1_R1_H2_R1

-- Step oeis-a283239.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a283239.R1.H1.R1.H2.R1
-- Credit: @leonardofz

private lemma crt_sq_add_30 {a b : ℕ} (hcop : Nat.Coprime a b)
    (ha : ∃ r : ℤ, (a : ℤ) ∣ r ^ 2 + 30)
    (hb : ∃ r : ℤ, (b : ℤ) ∣ r ^ 2 + 30) :
    ∃ r : ℤ, ((a * b : ℕ) : ℤ) ∣ r ^ 2 + 30 := by
  obtain ⟨r1, hr1⟩ := ha
  obtain ⟨r2, hr2⟩ := hb
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  obtain ⟨u, v, huv⟩ := hcopZ
  refine ⟨r2 * (u * a) + r1 * (v * b), ?_⟩
  rw [Nat.cast_mul]
  have hdvdA : (a : ℤ) ∣ (r2 * (u * a) + r1 * (v * b)) ^ 2 + 30 := by
    have h1 : r2 * (u * a) + r1 * (v * b) = r1 + (r2 - r1) * u * a := by
      linear_combination r1 * huv
    rw [h1]
    have h2 : (r1 + (r2 - r1) * u * a) ^ 2 + 30 =
        (r1 ^ 2 + 30) + (a : ℤ) * (2 * r1 * (r2 - r1) * u + ((r2 - r1) * u) ^ 2 * a) := by
      ring
    rw [h2]
    exact dvd_add hr1 (dvd_mul_right _ _)
  have hdvdB : (b : ℤ) ∣ (r2 * (u * a) + r1 * (v * b)) ^ 2 + 30 := by
    have h1 : r2 * (u * a) + r1 * (v * b) = r2 + (r1 - r2) * v * b := by
      linear_combination r2 * huv
    rw [h1]
    have h2 : (r2 + (r1 - r2) * v * b) ^ 2 + 30 =
        (r2 ^ 2 + 30) + (b : ℤ) * (2 * r2 * (r1 - r2) * v + ((r1 - r2) * v) ^ 2 * b) := by
      ring
    rw [h2]
    exact dvd_add hr2 (dvd_mul_right _ _)
  obtain ⟨k1, hk1⟩ := hdvdA
  obtain ⟨k2, hk2⟩ := hdvdB
  refine ⟨k2 * u + k1 * v, ?_⟩
  linear_combination -((r2 * (u * a) + r1 * (v * b)) ^ 2 + 30) * huv + u * (a : ℤ) * hk2 + v * (b : ℤ) * hk1

private lemma exists_root_prod (S : Finset ℕ)
    (hP : ∀ p ∈ S, p.Prime)
    (hR : ∀ p ∈ S, ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 + 30) :
    ∃ r : ℤ, ((∏ p ∈ S, p : ℕ) : ℤ) ∣ r ^ 2 + 30 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s has ih =>
    have ha_prime : a.Prime := hP a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      rw [ha_prime.coprime_iff_not_dvd]
      intro hdvd
      have heq : a = p := (Nat.prime_dvd_prime_iff_eq ha_prime (hs_prime p hp)).mp hdvd
      exact has (heq ▸ hp)
    rw [Finset.prod_insert has]
    exact crt_sq_add_30 hcop (hR a (Finset.mem_insert_self a s))
      (ih hs_prime (fun p hp => hR p (Finset.mem_insert_of_mem hp)))

theorem OMA.solution : OMA.R_oeis_a283239_R1_H1_R1_H2_R1.H2 := by
  classical
  intro M hM hodd
  let d : ℕ := ∏ p ∈ M.primeFactors, p ^ (M.factorization p / 2)
  let S : Finset ℕ := M.primeFactors.filter (fun p => Odd (M.factorization p))
  let m : ℕ := ∏ p ∈ S, p
  refine ⟨d, m, ?_, ?_⟩
  · have hfac : ∏ p ∈ M.primeFactors, p ^ (M.factorization p) = M :=
      Nat.prod_factorization_pow_eq_self hM.ne'
    have hm_eq : m = ∏ p ∈ M.primeFactors, p ^ (M.factorization p % 2) := by
      dsimp [m, S]
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro p _
      rcases Nat.mod_two_eq_zero_or_one (M.factorization p) with h0 | h1
      · have hne : ¬ Odd (M.factorization p) := by rw [Nat.odd_iff]; omega
        simp [hne, h0]
      · have ho : Odd (M.factorization p) := Nat.odd_iff.mpr h1
        simp [ho, h1]
    have hd_sq : d ^ 2 = ∏ p ∈ M.primeFactors, p ^ (2 * (M.factorization p / 2)) := by
      dsimp [d]
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro p _
      rw [← pow_mul, mul_comm]
    rw [hd_sq, hm_eq, ← Finset.prod_mul_distrib]
    calc
      M = ∏ p ∈ M.primeFactors, p ^ (M.factorization p) := hfac.symm
      _ = ∏ p ∈ M.primeFactors, p ^ (2 * (M.factorization p / 2)) * p ^ (M.factorization p % 2) := by
        apply Finset.prod_congr rfl
        intro p _
        rw [← pow_add, Nat.div_add_mod]
  · apply exists_root_prod S
    · intro p hp
      exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact hodd p (Nat.prime_of_mem_primeFactors hp'.1) hp'.2
