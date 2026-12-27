import OMAReductions.R_oeis_a326929_R1_H1_R1

-- Step oeis-a326929.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a326929.R1.H1.R1
-- Credit: @chrisneeley

namespace OMA.P_oeis_a326929_R1_H1_R1_H1

open OMA.S_oeis_a326929 OMA.R_oeis_a326929_R1_H1_R1

private lemma pal_two_digits {n k : ℕ} (hp : Pal n) (hk : 1 ≤ k)
    (hlo : 10 ^ k ≤ n) (hhi : n < 10 * 10 ^ k) :
    (10 * (n % 10) + (n / 10) % 10) * 10 ^ (k - 1) ≤ n ∧
    n < (10 * (n % 10) + (n / 10) % 10 + 1) * 10 ^ (k - 1) := by
  have hpos : 0 < n := (pow_pos (by decide : 0 < (10 : ℕ)) _).trans_le hlo
  let l := Nat.digits 10 n
  have hlenLow : k < l.length := (Nat.lt_digits_length_iff (by decide) n).mpr hlo
  have hlenHigh : l.length ≤ k + 1 := (Nat.digits_length_le_iff (by decide) n).mpr (by
    simpa only [pow_succ, Nat.mul_comm] using hhi)
  have hlen : l.length = k + 1 := by omega
  have hdiv_pos : 0 < n / 10 := by
    have : 10 ≤ 10 ^ k := by
      calc 10 = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  have hl0 : l[0]'(by omega) = n % 10 := by
    simp [l, Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) hpos.ne']
  have hl1 : l[1]'(by omega) = (n / 10) % 10 := by
    have hcons : l = (n % 10) :: Nat.digits 10 (n / 10) :=
      Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) hpos.ne'
    have hcons2 : Nat.digits 10 (n / 10) = ((n / 10) % 10) :: Nat.digits 10 ((n / 10) / 10) :=
      Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) hdiv_pos.ne'
    simp [hcons, hcons2]
  have hrev : l.reverse = l := hp
  have hlk : l[k]'(by omega) = n % 10 := by
    have h1 : l.reverse[k]'(by simp [hlen]) = l[0]'(by omega) := by
      rw [List.getElem_reverse]
      congr 1; omega
    simpa [hrev, hl0] using h1
  have hlk1 : l[k - 1]'(by omega) = (n / 10) % 10 := by
    have h1 : l.reverse[k - 1]'(by simp [hlen]) = l[1]'(by omega) := by
      rw [List.getElem_reverse]
      congr 1; omega
    simpa [hrev, hl1] using h1
  have htake_len : (l.take (k - 1)).length = k - 1 := by simp [hlen]; omega
  have hsplit : l = l.take (k - 1) ++ [(n / 10) % 10, n % 10] := by
    apply List.ext_getElem
    · simp [hlen]; omega
    · intro i hi1 hi2
      by_cases hi : i < k - 1
      · rw [List.getElem_append_left (by omega), List.getElem_take]
      · rw [List.getElem_append_right (by omega)]
        have : i = k - 1 ∨ i = k := by omega
        rcases this with h | h
        · have h1 : i - (l.take (k - 1)).length = 0 := by omega
          simp only [h1, List.getElem_cons_zero]; simpa [h] using hlk1
        · have h1 : i - (l.take (k - 1)).length = 1 := by omega
          simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]; simpa [h] using hlk
  have hof := congrArg (Nat.ofDigits 10) hsplit
  rw [Nat.ofDigits_digits, Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_singleton,
    htake_len] at hof
  have hrest : Nat.ofDigits 10 (l.take (k - 1)) < 10 ^ (k - 1) := by
    have h := Nat.ofDigits_lt_base_pow_length (b := 10) (l := l.take (k - 1)) (by decide)
      (fun d hd => Nat.digits_lt_base (by decide) (List.mem_of_mem_take hd))
    rwa [htake_len] at h
  have hcomm : 10 ^ (k - 1) * ((n / 10) % 10 + 10 * (n % 10)) =
      (10 * (n % 10) + (n / 10) % 10) * 10 ^ (k - 1) := by ring
  have hadd : (10 * (n % 10) + (n / 10) % 10 + 1) * 10 ^ (k - 1) =
      (10 * (n % 10) + (n / 10) % 10) * 10 ^ (k - 1) + 10 ^ (k - 1) := by ring
  omega

private lemma divisors_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).divisors = {1, p, q, p * q} := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton, ne_eq,
    mul_eq_zero, hp.ne_zero, hq.ne_zero, or_self, not_false_eq_true, and_true]
  constructor
  · intro hd
    rcases (Nat.dvd_mul).mp hd with ⟨a, b, ha, hb, rfl⟩
    rcases (Nat.dvd_prime hp).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hb with rfl | rfl <;>
    simp
  · rintro (h | h | h | h) <;> rw [h]
    · exact one_dvd _
    · exact dvd_mul_right p q
    · exact dvd_mul_left q p

private lemma exists_pow10_window {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, 10 ^ k ≤ n ∧ n < 10 * 10 ^ k := by
  refine ⟨Nat.log 10 n, Nat.pow_log_le_self 10 hn.ne', ?_⟩
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 10) n
  simpa [pow_succ, Nat.mul_comm] using h

private lemma mod10_of_four_mul {M : ℕ} (h : (4 * M) % 10 = 8) :
    M % 10 = 2 ∨ M % 10 = 7 := by omega

private lemma mod100_of_four_mul {M : ℕ} (h1 : (4 * M) % 100 = 28) (h2 : M % 10 = 7) :
    (M / 10) % 10 = 0 ∨ (M / 10) % 10 = 5 := by omega

private lemma coeff_bounds {x y : ℕ} (h : (10 + x) * (30 + y) < 320) :
    x = 0 ∧ (y = 0 ∨ y = 1) := by
  have hx : x = 0 := by nlinarith
  subst hx
  have hy : y = 0 ∨ y = 1 := by omega
  exact ⟨rfl, hy⟩

end OMA.P_oeis_a326929_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a326929_R1_H1_R1.H1 := by
  open OMA.S_oeis_a326929 OMA.R_oeis_a326929_R1_H1_R1 OMA.P_oeis_a326929_R1_H1_R1_H1 in
  intro p q hp hq hp11 hq11 hp10 hq10 _ hspec
  have hpq : p ≠ q := by omega
  have hdiv : (p * q).divisors = {1, p, q, p * q} := divisors_prime_mul hp hq
  have hpal_p : Pal p := hspec.1 p (by rw [hdiv]; simp)
  have hpal_q : Pal q := hspec.1 q (by rw [hdiv]; simp)
  have hpal_pq : Pal (p * q) := hspec.1 (p * q) (by rw [hdiv]; simp)
  have hcard : (p * q).divisors.card = 4 := by
    rw [hdiv]
    have h1p : (1 : ℕ) ≠ p := by omega
    have h1q : (1 : ℕ) ≠ q := by omega
    have h1pq : (1 : ℕ) ≠ p * q := by nlinarith only [hp11, hq11]
    have hppq : p ≠ p * q := by nlinarith only [hp11, hq11]
    have hqpq : q ≠ p * q := by nlinarith only [hp11, hq11]
    simp [h1p, h1q, h1pq, hpq, hppq, hqpq]
  have hsum : (p * q).divisors.sum id = (p + 1) * (q + 1) := by
    rw [hdiv]
    have h1p : (1 : ℕ) ≠ p := by omega
    have h1q : (1 : ℕ) ≠ q := by omega
    have h1pq : (1 : ℕ) ≠ p * q := by nlinarith only [hp11, hq11]
    have hppq : p ≠ p * q := by nlinarith only [hp11, hq11]
    have hqpq : q ≠ p * q := by nlinarith only [hp11, hq11]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      h1p, h1q, h1pq, hpq, hppq, hqpq, or_self, not_false_eq_true, Finset.sum_singleton, id]
    ring
  obtain ⟨M, h4M, hpal_M⟩ : ∃ M : ℕ, 4 * M = (p + 1) * (q + 1) ∧ Pal M := by
    refine ⟨(p + 1) * (q + 1) / 4, ?_, ?_⟩
    · have hmod : (p * q).divisors.sum id % (p * q).divisors.card = 0 := hspec.2.1
      rw [hsum, hcard] at hmod
      omega
    · have h := hspec.2.2
      rw [hsum, hcard] at h
      exact h
  obtain ⟨a, ha_lo, ha_hi⟩ := exists_pow10_window (by omega : 0 < p)
  obtain ⟨b, hb_lo, hb_hi⟩ := exists_pow10_window (by omega : 0 < q)
  have ha2 : 2 ≤ a := by
    by_contra! ha
    interval_cases a
    · omega
    · have hp_win := pal_window hpal_p ha_lo ha_hi
      rw [hp10] at hp_win
      omega
  have hb2 : 2 ≤ b := by
    by_contra! hb
    interval_cases b
    · omega
    · have hq_win := pal_window hpal_q hb_lo hb_hi
      rw [hq10] at hq_win
      have : q = 33 := by omega
      subst this
      exact (by decide : ¬ Nat.Prime 33) hq
  have hp_win := pal_window hpal_p ha_lo ha_hi
  rw [hp10] at hp_win
  have hq_win := pal_window hpal_q hb_lo hb_hi
  rw [hq10] at hq_win
  have hpq_lo : 3 * 10 ^ (a + b) ≤ p * q := by
    rw [pow_add]
    calc 3 * (10 ^ a * 10 ^ b) = (1 * 10 ^ a) * (3 * 10 ^ b) := by ring
      _ ≤ p * q := Nat.mul_le_mul hp_win.2.1 hq_win.2.1
  have hpq_hi8 : p * q < 8 * 10 ^ (a + b) := by
    rw [pow_add]
    calc p * q < (2 * 10 ^ a) * (4 * 10 ^ b) := Nat.mul_lt_mul'' hp_win.2.2 hq_win.2.2
      _ = 8 * (10 ^ a * 10 ^ b) := by ring
  have hpq_win := pal_window hpal_pq
    (by have h0 := Nat.zero_le (10 ^ (a + b)); linarith only [hpq_lo, h0] : 10 ^ (a + b) ≤ p * q)
    (by have h0 := Nat.zero_le (10 ^ (a + b)); linarith only [hpq_hi8, h0] : p * q < 10 * 10 ^ (a + b))
  have hpq10 : (p * q) % 10 = 3 := by rw [Nat.mul_mod, hp10, hq10]
  rw [hpq10] at hpq_win
  have h4M_mod10 : (4 * M) % 10 = 8 := by
    have h1 : (p + 1) % 10 = 2 := by omega
    have h2 : (q + 1) % 10 = 4 := by omega
    rw [h4M, Nat.mul_mod, h1, h2]
  have hM_mod10 : M % 10 = 2 ∨ M % 10 = 7 := mod10_of_four_mul h4M_mod10
  have hpow_a : 10 ^ a ≤ 10 ^ (a + b - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_b : 10 ^ b ≤ 10 ^ (a + b - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1_le : 1 ≤ 10 ^ (a + b - 2) := Nat.one_le_pow _ _ (by decide)
  have hpow_ab : 10 ^ (a + b) = 100 * 10 ^ (a + b - 2) := by
    have h : a + b = (a + b - 2) + 2 := by omega
    conv_lhs => rw [h]
    rw [pow_add]; ring
  have hpow_ab1 : 10 ^ (a + b - 1) = 10 * 10 ^ (a + b - 2) := by
    have h : a + b - 1 = (a + b - 2) + 1 := by omega
    conv_lhs => rw [h]
    rw [pow_add]; ring
  have h4M_eq : 4 * M = p * q + p + q + 1 := by rw [h4M]; ring
  have h4M_gt : 3 * 10 ^ (a + b) < 4 * M := by linarith only [h4M_eq, hpq_lo]
  have h4M_lt : 4 * M < 407 * 10 ^ (a + b - 2) := by
    linarith only [h4M_eq, hpq_win.2.2, hp_win.2.2, hq_win.2.2, hpow_a, hpow_b, h1_le, hpow_ab]
  have hM_lt_ab : M < 10 ^ (a + b) := by
    by_contra! hge
    have hM_hi : M < 10 * 10 ^ (a + b) := by linarith only [h4M_lt, hpow_ab]
    have hMw := pal_window hpal_M hge hM_hi
    rcases hM_mod10 with h | h <;> (rw [h] at hMw; linarith only [hMw.2.1, h4M_lt, hpow_ab])
  have hM_lo : 10 ^ (a + b - 1) ≤ M := by linarith only [h4M_gt, hpow_ab, hpow_ab1]
  have hM_hi : M < 10 * 10 ^ (a + b - 1) := by linarith only [hM_lt_ab, hpow_ab, hpow_ab1]
  have hM_win := pal_window hpal_M hM_lo hM_hi
  have hM7 : M % 10 = 7 := by
    rcases hM_mod10 with h2 | h7
    · rw [h2] at hM_win; linarith only [hM_win.2.2, h4M_gt, hpow_ab, hpow_ab1]
    · exact h7
  rw [hM7] at hM_win
  have hpq_lt320 : p * q < 320 * 10 ^ (a + b - 2) := by
    linarith only [h4M_eq, hM_win.2.2, hpow_ab1]
  have hp2 := pal_two_digits hpal_p (by omega) ha_lo ha_hi
  rw [hp10] at hp2
  have hq2 := pal_two_digits hpal_q (by omega) hb_lo hb_hi
  rw [hq10] at hq2
  have hpow_mul : 10 ^ (a - 1) * 10 ^ (b - 1) = 10 ^ (a + b - 2) := by
    rw [← pow_add]; congr 1; omega
  have hprod_lo : (10 + (p / 10) % 10) * (30 + (q / 10) % 10) * 10 ^ (a + b - 2) ≤ p * q := by
    rw [← hpow_mul]
    calc (10 + (p / 10) % 10) * (30 + (q / 10) % 10) * (10 ^ (a - 1) * 10 ^ (b - 1))
        = ((10 * 1 + (p / 10) % 10) * 10 ^ (a - 1)) * ((10 * 3 + (q / 10) % 10) * 10 ^ (b - 1)) := by ring
      _ ≤ p * q := Nat.mul_le_mul hp2.1 hq2.1
  have hpow_pos : 0 < 10 ^ (a + b - 2) := by positivity
  have hcoeff_lt : (10 + (p / 10) % 10) * (30 + (q / 10) % 10) < 320 := by
    nlinarith only [hprod_lo, hpq_lt320, hpow_pos]
  obtain ⟨ha1, hb1⟩ := coeff_bounds hcoeff_lt
  rcases hb1 with hb1_0 | hb1_1
  · have h2p : 2 ∣ p + 1 := by clear * - hp10; omega
    have h4q : 4 ∣ q + 1 := by clear * - hq10 hb1_0; omega
    have h8 : 8 ∣ 4 * M := by rw [h4M]; exact mul_dvd_mul h2p h4q
    clear * - h8 hM7
    omega
  · have h4M100 : (4 * M) % 100 = 28 := by
      have h1 : (p + 1) % 100 = 2 := by clear * - hp10 ha1; omega
      have h2 : (q + 1) % 100 = 14 := by clear * - hq10 hb1_1; omega
      rw [h4M, Nat.mul_mod, h1, h2]
    have hm1 : (M / 10) % 10 = 0 ∨ (M / 10) % 10 = 5 := mod100_of_four_mul h4M100 hM7
    have hM2 := pal_two_digits hpal_M (by omega) hM_lo hM_hi
    rw [hM7] at hM2
    have hpow_sub : 10 ^ (a + b - 1 - 1) = 10 ^ (a + b - 2) := by congr 1
    rw [hpow_sub] at hM2
    have h310 : 310 * 10 ^ (a + b - 2) < 4 * M := by
      rw [ha1, hb1_1] at hprod_lo
      linarith only [hprod_lo, h4M_eq]
    rcases hm1 with hm0 | hm5
    · rw [hm0] at hM2; linarith only [hM2.2, h310]
    · rw [hm5] at hM2; linarith only [hM2.2, h310]
