import OMAReductions.R_oeis_a334543_R1

-- Step oeis-a334543.R1.H1: admissible covering progression for intermediate multiples of 6.

private lemma coprime_of_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) (hcop : Nat.Coprime b m) :
    Nat.Coprime a m := by
  rw [Nat.coprime_iff_gcd_eq_one, h.gcd_eq]
  exact hcop.gcd_eq_one

private lemma covering_step {k m M r : ℕ} (hm1 : 1 ≤ m) (hmltk : m < k)
    (hMpos : 0 < M) (hM6 : 6 ∣ M) (hr6 : r % 6 = 5)
    (hcop1 : Nat.Coprime r M) (hcop2 : Nat.Coprime (r + 6 * k) M)
    (hcov : ∀ j : ℕ, 1 ≤ j → j < m → ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p ∣ r + 6 * j) :
    ∃ M' r' : ℕ, 0 < M' ∧ 6 ∣ M' ∧ r' % 6 = 5 ∧
      Nat.Coprime r' M' ∧ Nat.Coprime (r' + 6 * k) M' ∧
      ∀ j : ℕ, 1 ≤ j → j < m + 1 → ∃ p : ℕ, p.Prime ∧ p ∣ M' ∧ p ∣ r' + 6 * j := by
  obtain ⟨q, hqge, hqprime⟩ := Nat.exists_infinite_primes (M + 6 * k + 1)
  have hqM : M < q := by omega
  have hq6k : 6 * k < q := by omega
  have hqpos : 0 < q := hqprime.pos
  have hnotdvdM : ¬ q ∣ M := fun hd => by
    have hle : q ≤ M := Nat.le_of_dvd hMpos hd
    omega
  have hcopMq : Nat.Coprime M q := (hqprime.coprime_iff_not_dvd.mpr hnotdvdM).symm
  let a : ℕ := q - 6 * m
  have ha_pos : 0 < a := by dsimp only [a]; omega
  have ha_lt : a < q := by dsimp only [a]; omega
  obtain ⟨r', hr'M, hr'q⟩ := Nat.chineseRemainder hcopMq r a
  refine ⟨M * q, r', Nat.mul_pos hMpos hqpos, dvd_mul_of_dvd_left hM6 q, ?_, ?_, ?_, ?_⟩
  · have hr'6 : r' ≡ r [MOD 6] := Nat.ModEq.of_dvd hM6 hr'M
    change r' % 6 = r % 6 at hr'6
    rw [hr'6, hr6]
  · refine Nat.Coprime.mul_right (coprime_of_modEq hr'M hcop1) ?_
    refine (hqprime.coprime_iff_not_dvd.mpr ?_).symm
    intro hqd
    have hmod0 : r' % q = 0 := Nat.dvd_iff_mod_eq_zero.mp hqd
    have hmod_eq : r' % q = a % q := hr'q
    rw [hmod0, Nat.mod_eq_of_lt ha_lt] at hmod_eq
    omega
  · refine Nat.Coprime.mul_right
      (coprime_of_modEq (Nat.ModEq.add_right (6 * k) hr'M) hcop2) ?_
    refine (hqprime.coprime_iff_not_dvd.mpr ?_).symm
    intro hqd
    have hmod0 : (r' + 6 * k) % q = 0 := Nat.dvd_iff_mod_eq_zero.mp hqd
    have hmod_eq : (r' + 6 * k) % q = (a + 6 * k) % q := Nat.ModEq.add_right (6 * k) hr'q
    have hsplit : a + 6 * k = q + 6 * (k - m) := by dsimp only [a]; omega
    have hrem_lt : 6 * (k - m) < q := by omega
    rw [hmod0, hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt hrem_lt] at hmod_eq
    omega
  · intro j hj1 hj2
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hjm | hjm
    · obtain ⟨p, hp, hpM, hpr⟩ := hcov j hj1 hjm
      refine ⟨p, hp, dvd_mul_of_dvd_left hpM q, ?_⟩
      exact (Nat.ModEq.dvd_iff (Nat.ModEq.add_right (6 * j) hr'M) hpM).mpr hpr
    · refine ⟨q, hqprime, dvd_mul_left q M, ?_⟩
      rw [hjm]
      have hmod_eq : (r' + 6 * m) % q = (a + 6 * m) % q := Nat.ModEq.add_right (6 * m) hr'q
      have hsum : a + 6 * m = q := by dsimp only [a]; omega
      rw [hsum, Nat.mod_self] at hmod_eq
      exact Nat.dvd_iff_mod_eq_zero.mpr hmod_eq

private lemma exists_covering (k : ℕ) (_hk : 1 ≤ k) :
    ∀ m : ℕ, 1 ≤ m → m ≤ k →
      ∃ M r : ℕ, 0 < M ∧ 6 ∣ M ∧ r % 6 = 5 ∧
        Nat.Coprime r M ∧ Nat.Coprime (r + 6 * k) M ∧
        ∀ j : ℕ, 1 ≤ j → j < m → ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p ∣ r + 6 * j := by
  intro m
  induction m with
  | zero =>
    intro hm
    omega
  | succ m ih =>
    intro hm hmk
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨6, 5, by omega, dvd_refl 6, by omega, by decide, ?_, ?_⟩
      · have hmod : 5 + 6 * k ≡ 5 [MOD 6] := Nat.add_mul_mod_self_left 5 6 k
        exact coprime_of_modEq hmod (by decide)
      · intro j hj1 hj2
        omega
    · obtain ⟨M, r, hMpos, hM6, hr6, hcop1, hcop2, hcov⟩ := ih (by omega) (by omega)
      exact covering_step (by omega) (by omega) hMpos hM6 hr6 hcop1 hcop2 hcov

theorem OMA.solution : OMA.R_oeis_a334543_R1.H1 := by
  intro k hk
  obtain ⟨M, r, hMpos, hM6, hr6, hcop1, hcop2, hcov⟩ := exists_covering k hk k hk (by omega)
  refine ⟨M, r, hMpos, hM6, hr6, hcop1, hcop2, ?_⟩
  intro n hnM hnr j hj1 hjk hprime
  obtain ⟨p, hp, hpM, hpr⟩ := hcov j hj1 hjk
  have hmod : n ≡ r [MOD M] := hnr
  have hpn : p ∣ n + 6 * j :=
    (Nat.ModEq.dvd_iff (Nat.ModEq.add_right (6 * j) hmod) hpM).mpr hpr
  rcases hprime.eq_one_or_self_of_dvd p hpn with hp1 | hpeq
  · exact hp.ne_one hp1
  · have hpM_le : p ≤ M := Nat.le_of_dvd hMpos hpM
    omega
