import OMAReductions.R_oeis_a225057_R1_H2_R1


private lemma pow6_mod5 (n : ℕ) : 6 ^ n % 5 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]

private lemma pow6_mod7 (n : ℕ) : 6 ^ n % 7 = 1 ∨ 6 ^ n % 7 = 6 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> decide

private lemma prime_of_no_small_and_rough {m : ℕ} (hm2 : 2 ≤ m)
    (h2 : m % 2 ≠ 0) (h3 : m % 3 ≠ 0) (h5 : m % 5 ≠ 0) (h7 : m % 7 ≠ 0)
    (hrough : ∀ q : ℕ, q.Prime → 11 ≤ q → q ^ 2 ≤ m → ¬ (q ∣ m)) : m.Prime := by
  by_contra hcomp
  have hsq : m.minFac ^ 2 ≤ m := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < m) hcomp
  have hqp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
  by_cases hlt : m.minFac < 11
  · have hq2 : 2 ≤ m.minFac := hqp.two_le
    have hmod0 : m % m.minFac = 0 := Nat.mod_eq_zero_of_dvd hdvd
    interval_cases m.minFac <;> first | omega | (exfalso; revert hqp; decide)
  · exact hrough m.minFac hqp (by omega) hsq hdvd

theorem OMA.solution : OMA.R_oeis_a225057_R1_H2_R1.H1 := by
  intro n p hn1 hp2 h5a h5b h7a h7b hrough
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn1
  have h6pos : 6 ≤ 6 ^ (1 + k) := by
    calc
      6 = 6 ^ 1 := by norm_num
      _ ≤ 6 ^ (1 + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm_ge : 12 ≤ p * 6 ^ (1 + k) := Nat.mul_le_mul hp2 h6pos
  have hdvd6 : 6 ∣ p * 6 ^ (1 + k) := by
    rw [pow_add, pow_one]
    exact ⟨p * 6 ^ k, by ring⟩
  obtain ⟨u, hu⟩ := hdvd6
  have hmod5 := pow6_mod5 (1 + k)
  have h5_prod : (p * 6 ^ (1 + k)) % 5 = p % 5 := by
    rw [Nat.mul_mod, hmod5, mul_one, Nat.mod_mod]
  have h7_cases := pow6_mod7 (1 + k)
  have h7_prod : (p * 6 ^ (1 + k)) % 7 ≠ 1 ∧ (p * 6 ^ (1 + k)) % 7 ≠ 6 := by
    rw [Nat.mul_mod]
    rcases h7_cases with h7 | h7 <;> rw [h7] <;> omega
  refine ⟨?_, ?_⟩
  · refine prime_of_no_small_and_rough (by omega) (by omega) (by omega) ?_ ?_ ?_
    · intro h0
      have : (p * 6 ^ (1 + k) - 1 + 1) % 5 = 1 := by omega
      rw [Nat.sub_add_cancel (by omega), h5_prod] at this
      exact h5a this
    · intro h0
      have : (p * 6 ^ (1 + k) - 1 + 1) % 7 = 1 := by omega
      rw [Nat.sub_add_cancel (by omega)] at this
      exact h7_prod.1 this
    · intro q hq hq11 hqsq
      exact (hrough q hq hq11 (hqsq.trans (by omega))).1
  · refine prime_of_no_small_and_rough (by omega) (by omega) (by omega) ?_ ?_ ?_
    · intro h0
      have : (p * 6 ^ (1 + k) + 1) % 5 = ((p % 5) + 1) % 5 := by
        rw [Nat.add_mod, h5_prod]
      omega
    · intro h0
      have : (p * 6 ^ (1 + k) + 1) % 7 = (((p * 6 ^ (1 + k)) % 7) + 1) % 7 := by
        rw [Nat.add_mod]
      omega
    · intro q hq hq11 hqsq
      exact (hrough q hq hq11 hqsq).2

