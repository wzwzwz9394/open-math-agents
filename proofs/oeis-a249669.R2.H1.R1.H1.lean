import OMAReductions.R_oeis_a249669_R2_H1_R1

open OMA.S_oeis_a249669

private def value (i : ℕ) : ℕ := (0x7c9f87eefdaf9ff3be37c5f79ee7db7b0f57eabd47a7f4be8bcdf93f1fe27c277eefbdefbc76fed9da7b3762ebbd73ab751ea1d3ba1741e7fcf39972de55ca793724e47c838f717e2bc4787f0be11c1b81efddf3bcf76eeadd1b9f72ee4dbfb676b6d5da7b3f666cad93b1f606bbd65abb55ea8d2fa5349e8dd17a2b44685d09a073fe7eceb9c335667ccd98f3065ecb195328e4ec939172063fc698c71762ac4f89311621c3f85b09e12c1b83303e04c077fafedfabf17caf7debbd1796f1ddcbb375aea5d0b9771ee2dbbb736e2db5afb5b6b2d55a3b3d676cdd9ab2b652c7589b05602be57aaef5ceb8d6ead759eb155eab3556a9550a95526a3543a835029dd35a694ca97d2ca574a292d20a3b4728cd16a2343a82d049fd3ee7ccf59e73be74ce79cd392704dd9b73626bcd29a3332644c69852fe5ecba96f2ce584ae95b2a252c9e93926e4cc9291b2324548790d20e4047d8f11de3a4728e31be34c638c51822fc5a8b315a29c5189d12e254458891061fc3886d0d619c328610b214c2784908e10c1e83b06a0bc1582904a07c0e8170260440680b00e01401802 >>> (11*i)) &&& 2047

private def test (x : ℕ) : Bool :=
  if x ≤ 45 then decide x.Prime else x.gcd 0x4e0ea0cebbd7cd1981890784d6b3c8385e98a0000000000 == 1

private theorem test_eq (x : ℕ) (hx : x < 2025) : test x = true ↔ x.Prime := by
  unfold test
  split
  · exact iff_of_eq (decide_eq_true_eq (p := x.Prime))
  · rw [beq_iff_eq, show 0x4e0ea0cebbd7cd1981890784d6b3c8385e98a0000000000 = Nat.factorial 45 by decide +kernel]
    constructor
    · intro h
      have hc := Nat.coprime_iff_gcd_eq_one.mpr h
      rw [Nat.prime_def_le_sqrt]
      refine ⟨by omega, ?_⟩
      intro d hd hd' dvd
      have hs : x.sqrt < 45 := Nat.sqrt_lt.mpr (by omega)
      have h' := (hc.of_dvd_left dvd).eq_one_of_dvd (Nat.dvd_factorial (by omega) (by omega))
      omega
    · intro hp
      apply Nat.coprime_iff_gcd_eq_one.mp
      rw [hp.coprime_iff_not_dvd]
      intro h
      exact (Nat.not_le.mpr (by omega : 45 < x)) (hp.dvd_factorial.mp h)

private def checkStep (i : ℕ) : Bool :=
  test (value (i+1)) && decide (value (i+1) < 2025) && decide (value i < value (i+1)) &&
    (List.range (value (i+1)-value i-1)).all fun j => !(test (value i+1+j))

private def allSteps : ℕ → Bool
  | 0 => true
  | i+1 => checkStep i && allSteps i

private theorem checked : allSteps 300 = true := by decide +kernel

private theorem get (i n : ℕ) (hi : i < n) (h : allSteps n = true) : checkStep i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allSteps, Bool.and_eq_true] at h
    by_cases e : i = n
    · subst i; exact h.1
    · exact ih (by omega) h.2

private theorem prime_eq (i : ℕ) (hi : i < 301) : Nat.nth Nat.Prime i = value i := by
  induction i with
  | zero => exact Nat.nth_prime_zero_eq_two
  | succ i ih =>
    have h := get i 300 (by omega) checked
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.not_eq_true'] at h
    have e := ih (by omega)
    have hl : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i+1) := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    rw [e] at hl
    refine le_antisymm (le_of_not_gt fun hlt => ?_) (le_of_not_gt fun hlt => ?_)
    · have ht := Nat.le_nth_of_lt_nth_succ hlt ((test_eq _ h.1.1.2).mp h.1.1.1)
      rw [e] at ht
      exact h.1.2.not_ge ht
    · have hp := Nat.prime_nth_prime (i+1)
      have hc := h.2 (Nat.nth Nat.Prime (i+1) - (value i + 1)) (by omega)
      rw [Nat.add_sub_of_le (show value i + 1 ≤ Nat.nth Nat.Prime (i+1) from hl)] at hc
      exact (Bool.eq_false_iff.mp hc) ((test_eq _ (by omega)).mpr hp)

private def powerCheck : ℕ → Bool
  | 0 => true
  | j+1 => decide (value (2*j+2) ^ (2*j+2) ≤ value (2*j+1) ^ (2*j+3)) && powerCheck j

private theorem inequalities (i n : ℕ) (hi : i < n) (h : powerCheck n = true) :
    value (2*i+2) ^ (2*i+2) ≤ value (2*i+1) ^ (2*i+3) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [powerCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases e : i = n
    · subst i; exact h.1
    · exact ih (by omega) h.2

theorem OMA.solution : OMA.R_oeis_a249669_R2_H1_R1.H1 := by
  intro n hn hn' he
  obtain ⟨a,ha⟩ := he
  have e : 2*(a-1)+2=n := by omega
  have h := inequalities (a-1) 150 (by omega) (by decide +kernel)
  rw [e, show 2*(a-1)+1=n-1 by omega, show 2*(a-1)+3=n+1 by omega] at h
  apply Nat.le_floor
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : n ≠ 0)).mp ?_
  rw [← Real.rpow_mul_natCast (by positivity), show (1+1/(n:ℝ))*n = (↑(n+1):ℝ) by
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    push_cast
    field_simp, Real.rpow_natCast]
  rw [pr, pr, Nat.add_sub_cancel, prime_eq n (by omega), prime_eq (n-1) (by omega)]
  exact_mod_cast h
