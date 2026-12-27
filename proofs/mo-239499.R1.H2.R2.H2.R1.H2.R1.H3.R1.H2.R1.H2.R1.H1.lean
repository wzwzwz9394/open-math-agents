import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy


namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1

private theorem odd_divides_quarter {m d : ℕ} (hm : m % 2 = 1)
    (h : m ∣ 4 * d) : m ∣ d := by
  have hc : Nat.Coprime m 2 := by
    rw [Nat.coprime_comm]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  rw [show 4 * d = 2 * (2 * d) by ring] at h
  exact hc.dvd_of_dvd_mul_left (hc.dvd_of_dvd_mul_left h)

private theorem pair_difference {m j k d : ℕ} (hm : m % 2 = 1)
    (h : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12)
    (he : ((j : ℤ) - k) ^ 2 + 12 = 16 * (d : ℤ)) : m ∣ d := by
  rw [he] at h
  have hz : 4 * m ∣ 16 * d := by exact_mod_cast h
  have hz' : 4 * m ∣ 4 * (4 * d) := by simpa [← mul_assoc] using hz
  exact odd_divides_quarter hm (Nat.dvd_of_mul_dvd_mul_left (by decide) hz')

private theorem cast_branch {c m n : ℕ} {ε : ℤ} (r : ℕ)
    (h : (2 : ℤ) ^ m + ε * 2 ^ ((m + 1) / 2) + 1 = (c : ℤ) * (4 + (n : ℤ) ^ 2)) :
    (2 : ZMod r) ^ m + (ε : ZMod r) * 2 ^ ((m + 1) / 2) + 1 =
      (c : ZMod r) * (4 + (n : ZMod r) ^ 2) := by
  have hz := congrArg (fun z : ℤ => (z : ZMod r)) h
  push_cast at hz
  exact hz

private theorem cofactor_pow {c m n : ℕ} {ε : ℤ}
    (hm : m % 2 = 1) (hε : ε ^ 2 = 1)
    (h : (2 : ℤ) ^ m + ε * 2 ^ ((m + 1) / 2) + 1 = (c : ℤ) * (4 + (n : ℤ) ^ 2)) :
    (2 : ZMod c) ^ (2 * m) = -1 := by
  let a : ZMod c := 2 ^ m
  let b : ZMod c := 2 ^ ((m + 1) / 2)
  have hb : b ^ 2 = 2 * a := by
    dsimp [a, b]
    rw [← pow_mul, show (m + 1) / 2 * 2 = m + 1 by omega, pow_succ, mul_comm]
  have he : (ε : ZMod c) ^ 2 = 1 := by
    have he' := congrArg (fun z : ℤ => (z : ZMod c)) hε
    push_cast at he'
    exact he'
  have hz := cast_branch c h
  rw [ZMod.natCast_self, zero_mul] at hz
  change a + (ε : ZMod c) * b + 1 = 0 at hz
  rw [show 2 * m = m * 2 by omega, pow_mul]
  change a ^ 2 = -1
  linear_combination (a - (ε : ZMod c) * b + 1) * hz +
    (ε : ZMod c) ^ 2 * hb + 2 * a * he

private theorem pow_transfer {c m d : ℕ}
    (hm : m % 2 = 1) (hd : d % 2 = 1) (hmd : m ∣ d)
    (hp : (2 : ZMod c) ^ (2 * m) = -1) :
    (2 : ZMod c) ^ (2 * d) = -1 := by
  obtain ⟨t, ht⟩ := hmd
  have htodd : t % 2 = 1 := by
    rwa [ht, Nat.mul_mod, hm, one_mul, Nat.mod_mod] at hd
  rw [ht, show 2 * (m * t) = (2 * m) * t by ring, pow_mul, hp]
  exact (Nat.odd_iff.mpr htodd).neg_one_pow

private theorem reject_power {c d period rem : ℕ}
    (hperiod : (2 : ZMod c) ^ period = 1) (he : 2 * d = period * (2 * d / period) + rem)
    (hrem : (2 : ZMod c) ^ rem ≠ -1) (h : (2 : ZMod c) ^ (2 * d) = -1) :
    False := by
  rw [he, pow_add, pow_mul, hperiod, one_pow, one_mul] at h
  exact hrem h

private theorem periodic_pow {c p : ℕ} (h : (2 : ZMod c) ^ p = 1) (e : ℕ) :
    (2 : ZMod c) ^ e = (2 : ZMod c) ^ (e % p) := by
  conv_lhs => rw [← Nat.div_add_mod e p]
  rw [pow_add, pow_mul, h, one_pow, one_mul]

set_option maxRecDepth 8000 in
private theorem reject_157_special {m n : ℕ} {ε : ℤ} (hm : 367 < m)
    (hm3 : m % 9 = 3 → 3 ∣ n) (hε : ε ^ 2 = 1) (hd : m ∣ 3783)
    (hB : (2 : ℤ) ^ m + ε * 2 ^ ((m + 1) / 2) + 1 = 157 * (4 + (n : ℤ) ^ 2)) :
    False := by
  obtain ⟨u, hu⟩ := hd
  have hub : u ≤ 10 := by
    have hle := Nat.mul_le_mul_right u (show 368 ≤ m by omega)
    omega
  have hms : m = 1261 ∨ m = 3783 := by
    interval_cases u <;> omega
  have hsign : ε = -1 ∨ ε = 1 := by
    have hz : (ε - 1) * (ε + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with h | h <;> omega
  have hper : (2 : ZMod 157) ^ 52 = 1 := by decide +kernel
  rcases hms with rfl | rfl <;> rcases hsign with rfl | rfl
  · have h := cast_branch 157 hB
    rw [ZMod.natCast_self, zero_mul, periodic_pow hper 1261,
      periodic_pow hper ((1261 + 1) / 2)] at h
    exact (by decide +kernel : ¬ ((2 : ZMod 157) ^ 13 + (-1) * 2 ^ 7 + 1 = 0)) h
  · have h := cast_branch 37 hB
    have h37 : (2 : ZMod 37) ^ 36 = 1 := by decide +kernel
    rw [periodic_pow h37 1261, periodic_pow h37 ((1261 + 1) / 2)] at h
    have htable : ∀ r : Fin 37,
        (2 : ZMod 37) ^ (1261 % 36) + 1 * 2 ^ (((1261 + 1) / 2) % 36) + 1 ≠
        157 * (4 + (r.val : ZMod 37) ^ 2) := by decide +kernel
    have hh := htable ⟨n % 37, Nat.mod_lt n (by decide)⟩
    rw [Fin.val_mk, ZMod.natCast_mod] at hh
    exact hh (by simpa using h)
  · have h := cast_branch 3 hB
    have hn : (n : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff n 3).mpr (hm3 (by decide))
    have h3 : (2 : ZMod 3) ^ 2 = 1 := by decide +kernel
    rw [hn, periodic_pow h3 3783, periodic_pow h3 ((3783 + 1) / 2)] at h
    exact (by decide +kernel : ¬ ((2 : ZMod 3) ^ 1 + (-1) * 2 ^ 0 + 1 =
      157 * (4 + 0 ^ 2))) (by simpa using h)
  · have h := cast_branch 157 hB
    rw [ZMod.natCast_self, zero_mul, periodic_pow hper 3783,
      periodic_pow hper ((3783 + 1) / 2)] at h
    exact (by decide +kernel : ¬ ((2 : ZMod 157) ^ 39 + 1 * 2 ^ 20 + 1 = 0)) h
private theorem branch_transfer {c m d n : ℕ} {ε : ℤ}
    (hm : m % 2 = 1) (hd : d % 2 = 1) (hmd : m ∣ d) (hε : ε ^ 2 = 1)
    (hB : (2 : ℤ) ^ m + ε * 2 ^ ((m + 1) / 2) + 1 = (c : ℤ) * (4 + (n : ℤ) ^ 2)) :
    ((2 : ZMod c) ^ d + 2 ^ ((d + 1) / 2) + 1 = 0) ∨
    ((2 : ZMod c) ^ d - 2 ^ ((d + 1) / 2) + 1 = 0) := by
  obtain ⟨u, hu⟩ := hmd
  have huodd : u % 2 = 1 := by rwa [hu, Nat.mul_mod, hm, one_mul, Nat.mod_mod] at hd
  let v := u / 2
  have huv : u = 2 * v + 1 := by dsimp [v]; omega
  let a : ZMod c := 2 ^ m
  let b : ZMod c := 2 ^ ((m + 1) / 2)
  have ha2 : a ^ 2 = -1 := by
    have h := cofactor_pow hm hε hB
    rwa [show 2 * m = m * 2 by omega, pow_mul] at h
  have ha4 : a ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, ha2, neg_one_sq]
  have hv4 : a ^ v = a ^ (v % 4) := by
    conv_lhs => rw [← Nat.div_add_mod v 4]
    rw [pow_add, pow_mul, ha4, one_pow, one_mul]
  have hd1 : (2 : ZMod c) ^ d = (a ^ (v % 4)) ^ 2 * a := by
    rw [hu, pow_mul, huv, pow_succ, mul_comm 2 v, pow_mul]
    change (a ^ v) ^ 2 * a = _
    rw [hv4]
  have ht : (d + 1) / 2 = (m + 1) / 2 + m * v := by
    have he : d + 1 = 2 * ((m + 1) / 2 + m * v) := by
      rw [hu, huv]
      have hh : 2 * ((m + 1) / 2) = m + 1 := by omega
      nlinarith only [hh]
    omega
  have hd2 : (2 : ZMod c) ^ ((d + 1) / 2) = b * a ^ (v % 4) := by
    rw [ht, pow_add, pow_mul]
    change b * a ^ v = _
    rw [hv4]
  have he' : ε = 1 ∨ ε = -1 := by
    have hz : (ε - 1) * (ε + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with h | h <;> omega
  have hbase := cast_branch c hB
  rw [ZMod.natCast_self, zero_mul] at hbase
  change a + (ε : ZMod c) * b + 1 = 0 at hbase
  rw [hd1, hd2]
  have ha3 : a ^ 3 = -a := by rw [pow_succ, ha2, neg_one_mul]
  have hvlt : v % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases (v % 4) <;> rcases he' with rfl | rfl <;>
    norm_num [ha2, ha3] at hbase ⊢
  · left; linear_combination hbase
  · right; linear_combination hbase
  · right; linear_combination -a * hbase + ha2
  · left; linear_combination -a * hbase + ha2
  · right; linear_combination hbase
  · left; linear_combination hbase
  · left; linear_combination -a * hbase + ha2
  · right; linear_combination -a * hbase + ha2

private theorem reject_branches {c d period : ℕ}
    (hp : (2 : ZMod c) ^ period = 1)
    (hf : (2 : ZMod c) ^ (d % period) + 2 ^ (((d + 1) / 2) % period) + 1 ≠ 0)
    (hg : (2 : ZMod c) ^ (d % period) - 2 ^ (((d + 1) / 2) % period) + 1 ≠ 0)
    (h : (2 : ZMod c) ^ d + 2 ^ ((d + 1) / 2) + 1 = 0 ∨
         (2 : ZMod c) ^ d - 2 ^ ((d + 1) / 2) + 1 = 0) : False := by
  rcases h with h | h
  · rw [periodic_pow hp d, periodic_pow hp ((d + 1) / 2)] at h
    exact hf h
  · rw [periodic_pow hp d, periodic_pow hp ((d + 1) / 2)] at h
    exact hg h
private theorem smaller_factor {j k N : ℕ} (hN : 0 < N) (hN' : N < 114 ^ 2)
    (h : j * k = N) (hle : j ≤ k) :
    ∃ v : Fin 114, v.val * (N / v.val) = N ∧
      ((j : ℤ) - k) ^ 2 + 12 = ((v.val : ℤ) - (N / v.val : ℕ)) ^ 2 + 12 := by
  have hj : 0 < j := by
    by_contra! hj
    simp [show j = 0 by omega] at h
    omega
  have hsq : j * j ≤ N := h ▸ Nat.mul_le_mul_left j hle
  have hjlt : j < 114 := by
    by_contra! hjlt
    have hb := Nat.mul_le_mul hjlt hjlt
    nlinarith only [hb, hsq, hN']
  have hk : N / j = k := by rw [← h, Nat.mul_div_cancel_left _ hj]
  exact ⟨⟨j, hjlt⟩, by simpa [hk] using h, by simp [hk]⟩

private theorem pair_normal {j k N : ℕ} (hN : 0 < N) (hN' : N < 114 ^ 2)
    (h : j * k = N) :
    ∃ v : Fin 114, v.val * (N / v.val) = N ∧
      ((j : ℤ) - k) ^ 2 + 12 = ((v.val : ℤ) - (N / v.val : ℕ)) ^ 2 + 12 := by
  rcases le_total j k with hj | hk
  · exact smaller_factor hN hN' h hj
  · obtain ⟨v, hv, he⟩ := smaller_factor hN hN' (by rwa [mul_comm k j]) hk
    exact ⟨v, hv, by rw [← he]; ring⟩

set_option maxRecDepth 8000 in
private theorem reject_53 {m j k : ℕ} (hmgt : 367 < m) (hm : m % 2 = 1)
    (hpow : (2 : ZMod 53) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 53)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 423) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (423 / v.val) = 423 →
      ((v.val : ℤ) - (423 / v.val : ℕ)) ^ 2 + 12 = 16 * (11131 : ℤ) ∨
      ((v.val : ℤ) - (423 / v.val : ℕ)) ^ 2 + 12 = 16 * (1191 : ℤ) ∨
      ((v.val : ℤ) - (423 / v.val : ℕ)) ^ 2 + 12 = 16 * (91 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 53) ^ 52 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair
  · exact reject_power (d := 11131) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 11131) hm hd hpair) hpow)
  · exact reject_power (d := 1191) (rem := 42) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1191) hm hd hpair) hpow)
  · have hle := Nat.le_of_dvd (by decide : 0 < 91) (pair_difference (d := 91) hm hd hpair)
    omega

set_option maxRecDepth 8000 in
private theorem reject_61 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 61) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 61)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 487) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (487 / v.val) = 487 →
      ((v.val : ℤ) - (487 / v.val : ℕ)) ^ 2 + 12 = 16 * (14763 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 61) ^ 60 = 1 := by decide +kernel
  have hpair := ht
  exact reject_power (d := 14763) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 14763) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_85 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 85) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 85)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 679) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (679 / v.val) = 679 →
      ((v.val : ℤ) - (679 / v.val : ℕ)) ^ 2 + 12 = 16 * (28731 : ℤ) ∨
      ((v.val : ℤ) - (679 / v.val : ℕ)) ^ 2 + 12 = 16 * (507 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 85) ^ 8 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 28731) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 28731) hm hd hpair) hpow)
  · exact reject_power (d := 507) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 507) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_101 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 101) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 101)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 807) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (807 / v.val) = 807 →
      ((v.val : ℤ) - (807 / v.val : ℕ)) ^ 2 + 12 = 16 * (40603 : ℤ) ∨
      ((v.val : ℤ) - (807 / v.val : ℕ)) ^ 2 + 12 = 16 * (4423 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 101) ^ 100 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 40603) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 40603) hm hd hpair) hpow)
  · exact reject_power (d := 4423) (rem := 46) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 4423) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_109 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 109) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 109)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 871) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (871 / v.val) = 871 →
      ((v.val : ℤ) - (871 / v.val : ℕ)) ^ 2 + 12 = 16 * (47307 : ℤ) ∨
      ((v.val : ℤ) - (871 / v.val : ℕ)) ^ 2 + 12 = 16 * (183 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 109) ^ 36 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 47307) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 47307) hm hd hpair) hpow)
  · exact reject_power (d := 183) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 183) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_149 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 149) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 149)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 1191) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (1191 / v.val) = 1191 →
      ((v.val : ℤ) - (1191 / v.val : ℕ)) ^ 2 + 12 = 16 * (88507 : ℤ) ∨
      ((v.val : ℤ) - (1191 / v.val : ℕ)) ^ 2 + 12 = 16 * (9703 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 149) ^ 148 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 88507) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 88507) hm hd hpair) hpow)
  · exact reject_power (d := 9703) (rem := 18) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 9703) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_157 {m j k n : ℕ} {ε : ℤ} (hmgt : 367 < m) (hm : m % 2 = 1)
    (hm3 : m % 9 = 3 → 3 ∣ n) (hε : ε ^ 2 = 1)
    (hB : (2 : ℤ) ^ m + ε * 2 ^ ((m + 1) / 2) + 1 = 157 * (4 + (n : ℤ) ^ 2))
    (hjk : j * k + 1 = 8 * 157)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 1255) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (1255 / v.val) = 1255 →
      ((v.val : ℤ) - (1255 / v.val : ℕ)) ^ 2 + 12 = 16 * (98283 : ℤ) ∨
      ((v.val : ℤ) - (1255 / v.val : ℕ)) ^ 2 + 12 = 16 * (3783 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 157) ^ 52 = 1 := by decide +kernel
  have hpow := cofactor_pow hm hε hB
  rcases ht with hpair | hpair
  · exact reject_power (d := 98283) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 98283) hm hd hpair) hpow)
  · exact reject_157_special hmgt hm3 hε (pair_difference (d := 3783) hm hd hpair) hB

set_option maxRecDepth 8000 in
private theorem reject_173 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 173) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 173)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 1383) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (1383 / v.val) = 1383 →
      ((v.val : ℤ) - (1383 / v.val : ℕ)) ^ 2 + 12 = 16 * (119371 : ℤ) ∨
      ((v.val : ℤ) - (1383 / v.val : ℕ)) ^ 2 + 12 = 16 * (13111 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 173) ^ 172 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 119371) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 119371) hm hd hpair) hpow)
  · exact reject_power (d := 13111) (rem := 78) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 13111) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_181 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 181) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 181)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 1447) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (1447 / v.val) = 1447 →
      ((v.val : ℤ) - (1447 / v.val : ℕ)) ^ 2 + 12 = 16 * (130683 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 181) ^ 180 = 1 := by decide +kernel
  have hpair := ht
  exact reject_power (d := 130683) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 130683) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_197 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 197) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 197)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 1575) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (1575 / v.val) = 1575 →
      ((v.val : ℤ) - (1575 / v.val : ℕ)) ^ 2 + 12 = 16 * (154843 : ℤ) ∨
      ((v.val : ℤ) - (1575 / v.val : ℕ)) ^ 2 + 12 = 16 * (17031 : ℤ) ∨
      ((v.val : ℤ) - (1575 / v.val : ℕ)) ^ 2 + 12 = 16 * (6007 : ℤ) ∨
      ((v.val : ℤ) - (1575 / v.val : ℕ)) ^ 2 + 12 = 16 * (2971 : ℤ) ∨
      ((v.val : ℤ) - (1575 / v.val : ℕ)) ^ 2 + 12 = 16 * (1723 : ℤ) ∨
      ((v.val : ℤ) - (1575 / v.val : ℕ)) ^ 2 + 12 = 16 * (507 : ℤ) ∨
      ((v.val : ℤ) - (1575 / v.val : ℕ)) ^ 2 + 12 = 16 * (183 : ℤ) ∨
      ((v.val : ℤ) - (1575 / v.val : ℕ)) ^ 2 + 12 = 16 * (91 : ℤ) ∨
      ((v.val : ℤ) - (1575 / v.val : ℕ)) ^ 2 + 12 = 16 * (7 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 197) ^ 196 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair | hpair | hpair | hpair | hpair | hpair
  · exact reject_power (d := 154843) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 154843) hm hd hpair) hpow)
  · exact reject_power (d := 17031) (rem := 154) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 17031) hm hd hpair) hpow)
  · exact reject_power (d := 6007) (rem := 58) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 6007) hm hd hpair) hpow)
  · exact reject_power (d := 2971) (rem := 62) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 2971) hm hd hpair) hpow)
  · exact reject_power (d := 1723) (rem := 114) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1723) hm hd hpair) hpow)
  · exact reject_power (d := 507) (rem := 34) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 507) hm hd hpair) hpow)
  · exact reject_power (d := 183) (rem := 170) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 183) hm hd hpair) hpow)
  · exact reject_power (d := 91) (rem := 182) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 91) hm hd hpair) hpow)
  · exact reject_power (d := 7) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 7) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_205 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 205) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 205)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 1639) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (1639 / v.val) = 1639 →
      ((v.val : ℤ) - (1639 / v.val : ℕ)) ^ 2 + 12 = 16 * (167691 : ℤ) ∨
      ((v.val : ℤ) - (1639 / v.val : ℕ)) ^ 2 + 12 = 16 * (1191 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 205) ^ 20 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 167691) (rem := 2) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 167691) hm hd hpair) hpow)
  · exact reject_power (d := 1191) (rem := 2) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1191) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_221 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 221) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 221)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 1767) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (1767 / v.val) = 1767 →
      ((v.val : ℤ) - (1767 / v.val : ℕ)) ^ 2 + 12 = 16 * (194923 : ℤ) ∨
      ((v.val : ℤ) - (1767 / v.val : ℕ)) ^ 2 + 12 = 16 * (21463 : ℤ) ∨
      ((v.val : ℤ) - (1767 / v.val : ℕ)) ^ 2 + 12 = 16 * (343 : ℤ) ∨
      ((v.val : ℤ) - (1767 / v.val : ℕ)) ^ 2 + 12 = 16 * (43 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 221) ^ 24 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 194923) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 194923) hm hd hpair) hpow)
  · exact reject_power (d := 21463) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 21463) hm hd hpair) hpow)
  · exact reject_power (d := 343) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 343) hm hd hpair) hpow)
  · exact reject_power (d := 43) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 43) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_229 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 229) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 229)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 1831) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (1831 / v.val) = 1831 →
      ((v.val : ℤ) - (1831 / v.val : ℕ)) ^ 2 + 12 = 16 * (209307 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 229) ^ 76 = 1 := by decide +kernel
  have hpair := ht
  exact reject_power (d := 209307) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 209307) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_269 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 269) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 269)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 2151) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (2151 / v.val) = 2151 →
      ((v.val : ℤ) - (2151 / v.val : ℕ)) ^ 2 + 12 = 16 * (288907 : ℤ) ∨
      ((v.val : ℤ) - (2151 / v.val : ℕ)) ^ 2 + 12 = 16 * (31863 : ℤ) ∨
      ((v.val : ℤ) - (2151 / v.val : ℕ)) ^ 2 + 12 = 16 * (3307 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 269) ^ 268 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair
  · exact reject_power (d := 288907) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 288907) hm hd hpair) hpow)
  · exact reject_power (d := 31863) (rem := 210) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 31863) hm hd hpair) hpow)
  · exact reject_power (d := 3307) (rem := 182) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 3307) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_277 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 277) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 277)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 2215) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (2215 / v.val) = 2215 →
      ((v.val : ℤ) - (2215 / v.val : ℕ)) ^ 2 + 12 = 16 * (306363 : ℤ) ∨
      ((v.val : ℤ) - (2215 / v.val : ℕ)) ^ 2 + 12 = 16 * (11991 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 277) ^ 92 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 306363) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 306363) hm hd hpair) hpow)
  · exact reject_power (d := 11991) (rem := 62) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 11991) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_293 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 293) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 293)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 2343) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (2343 / v.val) = 2343 →
      ((v.val : ℤ) - (2343 / v.val : ℕ)) ^ 2 + 12 = 16 * (342811 : ℤ) ∨
      ((v.val : ℤ) - (2343 / v.val : ℕ)) ^ 2 + 12 = 16 * (37831 : ℤ) ∨
      ((v.val : ℤ) - (2343 / v.val : ℕ)) ^ 2 + 12 = 16 * (2551 : ℤ) ∨
      ((v.val : ℤ) - (2343 / v.val : ℕ)) ^ 2 + 12 = 16 * (91 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 293) ^ 292 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 342811) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 342811) hm hd hpair) hpow)
  · exact reject_power (d := 37831) (rem := 34) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 37831) hm hd hpair) hpow)
  · exact reject_power (d := 2551) (rem := 138) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 2551) hm hd hpair) hpow)
  · exact reject_power (d := 91) (rem := 182) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 91) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_317 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 317) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 317)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 2535) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (2535 / v.val) = 2535 →
      ((v.val : ℤ) - (2535 / v.val : ℕ)) ^ 2 + 12 = 16 * (401323 : ℤ) ∨
      ((v.val : ℤ) - (2535 / v.val : ℕ)) ^ 2 + 12 = 16 * (44311 : ℤ) ∨
      ((v.val : ℤ) - (2535 / v.val : ℕ)) ^ 2 + 12 = 16 * (15751 : ℤ) ∨
      ((v.val : ℤ) - (2535 / v.val : ℕ)) ^ 2 + 12 = 16 * (2071 : ℤ) ∨
      ((v.val : ℤ) - (2535 / v.val : ℕ)) ^ 2 + 12 = 16 * (1483 : ℤ) ∨
      ((v.val : ℤ) - (2535 / v.val : ℕ)) ^ 2 + 12 = 16 * (43 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 317) ^ 316 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair | hpair | hpair
  · exact reject_power (d := 401323) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 401323) hm hd hpair) hpow)
  · exact reject_power (d := 44311) (rem := 142) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 44311) hm hd hpair) hpow)
  · exact reject_power (d := 15751) (rem := 218) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 15751) hm hd hpair) hpow)
  · exact reject_power (d := 2071) (rem := 34) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 2071) hm hd hpair) hpow)
  · exact reject_power (d := 1483) (rem := 122) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1483) hm hd hpair) hpow)
  · exact reject_power (d := 43) (rem := 86) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 43) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_349 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 349) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 349)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 2791) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (2791 / v.val) = 2791 →
      ((v.val : ℤ) - (2791 / v.val : ℕ)) ^ 2 + 12 = 16 * (486507 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 349) ^ 348 = 1 := by decide +kernel
  have hpair := ht
  exact reject_power (d := 486507) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 486507) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_365 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 365) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 365)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 2919) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (2919 / v.val) = 2919 →
      ((v.val : ℤ) - (2919 / v.val : ℕ)) ^ 2 + 12 = 16 * (532171 : ℤ) ∨
      ((v.val : ℤ) - (2919 / v.val : ℕ)) ^ 2 + 12 = 16 * (58807 : ℤ) ∨
      ((v.val : ℤ) - (2919 / v.val : ℕ)) ^ 2 + 12 = 16 * (10507 : ℤ) ∨
      ((v.val : ℤ) - (2919 / v.val : ℕ)) ^ 2 + 12 = 16 * (871 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 365) ^ 36 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 532171) (rem := 2) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 532171) hm hd hpair) hpow)
  · exact reject_power (d := 58807) (rem := 2) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 58807) hm hd hpair) hpow)
  · exact reject_power (d := 10507) (rem := 26) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 10507) hm hd hpair) hpow)
  · exact reject_power (d := 871) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 871) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_373 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 373) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 373)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 2983) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (2983 / v.val) = 2983 →
      ((v.val : ℤ) - (2983 / v.val : ℕ)) ^ 2 + 12 = 16 * (555771 : ℤ) ∨
      ((v.val : ℤ) - (2983 / v.val : ℕ)) ^ 2 + 12 = 16 * (1191 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 373) ^ 372 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 555771) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 555771) hm hd hpair) hpow)
  · exact reject_power (d := 1191) (rem := 150) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1191) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_389 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 389) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 389)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 3111) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (3111 / v.val) = 3111 →
      ((v.val : ℤ) - (3111 / v.val : ℕ)) ^ 2 + 12 = 16 * (604507 : ℤ) ∨
      ((v.val : ℤ) - (3111 / v.val : ℕ)) ^ 2 + 12 = 16 * (66823 : ℤ) ∨
      ((v.val : ℤ) - (3111 / v.val : ℕ)) ^ 2 + 12 = 16 * (1723 : ℤ) ∨
      ((v.val : ℤ) - (3111 / v.val : ℕ)) ^ 2 + 12 = 16 * (7 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 389) ^ 388 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 604507) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 604507) hm hd hpair) hpow)
  · exact reject_power (d := 66823) (rem := 174) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 66823) hm hd hpair) hpow)
  · exact reject_power (d := 1723) (rem := 342) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1723) hm hd hpair) hpow)
  · exact reject_power (d := 7) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 7) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_397 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 397) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 397)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 3175) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (3175 / v.val) = 3175 →
      ((v.val : ℤ) - (3175 / v.val : ℕ)) ^ 2 + 12 = 16 * (629643 : ℤ) ∨
      ((v.val : ℤ) - (3175 / v.val : ℕ)) ^ 2 + 12 = 16 * (24807 : ℤ) ∨
      ((v.val : ℤ) - (3175 / v.val : ℕ)) ^ 2 + 12 = 16 * (651 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 397) ^ 44 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair
  · exact reject_power (d := 629643) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 629643) hm hd hpair) hpow)
  · exact reject_power (d := 24807) (rem := 26) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 24807) hm hd hpair) hpow)
  · exact reject_power (d := 651) (rem := 26) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 651) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_421 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 421) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 421)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 3367) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (3367 / v.val) = 3367 →
      ((v.val : ℤ) - (3367 / v.val : ℕ)) ^ 2 + 12 = 16 * (708123 : ℤ) ∨
      ((v.val : ℤ) - (3367 / v.val : ℕ)) ^ 2 + 12 = 16 * (14043 : ℤ) ∨
      ((v.val : ℤ) - (3367 / v.val : ℕ)) ^ 2 + 12 = 16 * (3783 : ℤ) ∨
      ((v.val : ℤ) - (3367 / v.val : ℕ)) ^ 2 + 12 = 16 * (183 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 421) ^ 420 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 708123) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 708123) hm hd hpair) hpow)
  · exact reject_power (d := 14043) (rem := 366) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 14043) hm hd hpair) hpow)
  · exact reject_power (d := 3783) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 3783) hm hd hpair) hpow)
  · exact reject_power (d := 183) (rem := 366) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 183) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_445 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 445) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 445)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 3559) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (3559 / v.val) = 3559 →
      ((v.val : ℤ) - (3559 / v.val : ℕ)) ^ 2 + 12 = 16 * (791211 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 445) ^ 44 = 1 := by decide +kernel
  have hpair := ht
  exact reject_power (d := 791211) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 791211) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_461 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 461) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 461)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 3687) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (3687 / v.val) = 3687 →
      ((v.val : ℤ) - (3687 / v.val : ℕ)) ^ 2 + 12 = 16 * (849163 : ℤ) ∨
      ((v.val : ℤ) - (3687 / v.val : ℕ)) ^ 2 + 12 = 16 * (93943 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 461) ^ 460 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 849163) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 849163) hm hd hpair) hpow)
  · exact reject_power (d := 93943) (rem := 206) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 93943) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_485 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 485) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 485)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 3879) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (3879 / v.val) = 3879 →
      ((v.val : ℤ) - (3879 / v.val : ℕ)) ^ 2 + 12 = 16 * (939931 : ℤ) ∨
      ((v.val : ℤ) - (3879 / v.val : ℕ)) ^ 2 + 12 = 16 * (104007 : ℤ) ∨
      ((v.val : ℤ) - (3879 / v.val : ℕ)) ^ 2 + 12 = 16 * (11131 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 485) ^ 48 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair
  · exact reject_power (d := 939931) (rem := 38) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 939931) hm hd hpair) hpow)
  · exact reject_power (d := 104007) (rem := 30) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 104007) hm hd hpair) hpow)
  · exact reject_power (d := 11131) (rem := 38) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 11131) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_493 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 493) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 493)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 3943) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (3943 / v.val) = 3943 →
      ((v.val : ℤ) - (3943 / v.val : ℕ)) ^ 2 + 12 = 16 * (971211 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 493) ^ 56 = 1 := by decide +kernel
  have hpair := ht
  exact reject_power (d := 971211) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 971211) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_509 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 509) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 509)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 4071) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (4071 / v.val) = 4071 →
      ((v.val : ℤ) - (4071 / v.val : ℕ)) ^ 2 + 12 = 16 * (1035307 : ℤ) ∨
      ((v.val : ℤ) - (4071 / v.val : ℕ)) ^ 2 + 12 = 16 * (114583 : ℤ) ∨
      ((v.val : ℤ) - (4071 / v.val : ℕ)) ^ 2 + 12 = 16 * (1483 : ℤ) ∨
      ((v.val : ℤ) - (4071 / v.val : ℕ)) ^ 2 + 12 = 16 * (7 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 509) ^ 508 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 1035307) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1035307) hm hd hpair) hpow)
  · exact reject_power (d := 114583) (rem := 58) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 114583) hm hd hpair) hpow)
  · exact reject_power (d := 1483) (rem := 426) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1483) hm hd hpair) hpow)
  · exact reject_power (d := 7) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 7) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_533 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 533) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 533)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 4263) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (4263 / v.val) = 4263 →
      ((v.val : ℤ) - (4263 / v.val : ℕ)) ^ 2 + 12 = 16 * (1135291 : ℤ) ∨
      ((v.val : ℤ) - (4263 / v.val : ℕ)) ^ 2 + 12 = 16 * (125671 : ℤ) ∨
      ((v.val : ℤ) - (4263 / v.val : ℕ)) ^ 2 + 12 = 16 * (22651 : ℤ) ∨
      ((v.val : ℤ) - (4263 / v.val : ℕ)) ^ 2 + 12 = 16 * (2071 : ℤ) ∨
      ((v.val : ℤ) - (4263 / v.val : ℕ)) ^ 2 + 12 = 16 * (871 : ℤ) ∨
      ((v.val : ℤ) - (4263 / v.val : ℕ)) ^ 2 + 12 = 16 * (91 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 533) ^ 60 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair | hpair | hpair
  · exact reject_power (d := 1135291) (rem := 2) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1135291) hm hd hpair) hpow)
  · exact reject_power (d := 125671) (rem := 2) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 125671) hm hd hpair) hpow)
  · exact reject_power (d := 22651) (rem := 2) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 22651) hm hd hpair) hpow)
  · exact reject_power (d := 2071) (rem := 2) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 2071) hm hd hpair) hpow)
  · exact reject_power (d := 871) (rem := 2) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 871) hm hd hpair) hpow)
  · exact reject_power (d := 91) (rem := 2) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 91) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_541 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 541) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 541)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 4327) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (4327 / v.val) = 4327 →
      ((v.val : ℤ) - (4327 / v.val : ℕ)) ^ 2 + 12 = 16 * (1169643 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 541) ^ 540 = 1 := by decide +kernel
  have hpair := ht
  exact reject_power (d := 1169643) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1169643) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_557 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 557) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 557)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 4455) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (4455 / v.val) = 4455 →
      ((v.val : ℤ) - (4455 / v.val : ℕ)) ^ 2 + 12 = 16 * (1239883 : ℤ) ∨
      ((v.val : ℤ) - (4455 / v.val : ℕ)) ^ 2 + 12 = 16 * (137271 : ℤ) ∨
      ((v.val : ℤ) - (4455 / v.val : ℕ)) ^ 2 + 12 = 16 * (49063 : ℤ) ∨
      ((v.val : ℤ) - (4455 / v.val : ℕ)) ^ 2 + 12 = 16 * (14763 : ℤ) ∨
      ((v.val : ℤ) - (4455 / v.val : ℕ)) ^ 2 + 12 = 16 * (9703 : ℤ) ∨
      ((v.val : ℤ) - (4455 / v.val : ℕ)) ^ 2 + 12 = 16 * (4971 : ℤ) ∨
      ((v.val : ℤ) - (4455 / v.val : ℕ)) ^ 2 + 12 = 16 * (1191 : ℤ) ∨
      ((v.val : ℤ) - (4455 / v.val : ℕ)) ^ 2 + 12 = 16 * (651 : ℤ) ∨
      ((v.val : ℤ) - (4455 / v.val : ℕ)) ^ 2 + 12 = 16 * (183 : ℤ) ∨
      ((v.val : ℤ) - (4455 / v.val : ℕ)) ^ 2 + 12 = 16 * (43 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 557) ^ 556 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair | hpair | hpair | hpair | hpair | hpair | hpair
  · exact reject_power (d := 1239883) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1239883) hm hd hpair) hpow)
  · exact reject_power (d := 137271) (rem := 434) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 137271) hm hd hpair) hpow)
  · exact reject_power (d := 49063) (rem := 270) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 49063) hm hd hpair) hpow)
  · exact reject_power (d := 14763) (rem := 58) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 14763) hm hd hpair) hpow)
  · exact reject_power (d := 9703) (rem := 502) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 9703) hm hd hpair) hpow)
  · exact reject_power (d := 4971) (rem := 490) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 4971) hm hd hpair) hpow)
  · exact reject_power (d := 1191) (rem := 158) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1191) hm hd hpair) hpow)
  · exact reject_power (d := 651) (rem := 190) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 651) hm hd hpair) hpow)
  · exact reject_power (d := 183) (rem := 366) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 183) hm hd hpair) hpow)
  · exact reject_power (d := 43) (rem := 86) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 43) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_565 {m j k n : ℕ} {ε : ℤ} (hm : m % 2 = 1) (hε : ε ^ 2 = 1)
    (hB : (2 : ℤ) ^ m + ε * 2 ^ ((m + 1) / 2) + 1 = 565 * (4 + (n : ℤ) ^ 2))
    (hjk : j * k + 1 = 8 * 565)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 4519) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (4519 / v.val) = 4519 →
      ((v.val : ℤ) - (4519 / v.val : ℕ)) ^ 2 + 12 = 16 * (1275771 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 565) ^ 28 = 1 := by decide +kernel
  have hpow := cofactor_pow hm hε hB
  have hpair := ht
  exact reject_branches (d := 1275771) hperiod (by decide +kernel) (by decide +kernel)
      (branch_transfer hm (by decide +kernel) (pair_difference (d := 1275771) hm hd hpair) hε hB)

set_option maxRecDepth 8000 in
private theorem reject_613 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 613) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 613)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 4903) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (4903 / v.val) = 4903 →
      ((v.val : ℤ) - (4903 / v.val : ℕ)) ^ 2 + 12 = 16 * (1501851 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 613) ^ 612 = 1 := by decide +kernel
  have hpair := ht
  exact reject_power (d := 1501851) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1501851) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_629 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 629) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 629)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 5031) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (5031 / v.val) = 5031 →
      ((v.val : ℤ) - (5031 / v.val : ℕ)) ^ 2 + 12 = 16 * (1581307 : ℤ) ∨
      ((v.val : ℤ) - (5031 / v.val : ℕ)) ^ 2 + 12 = 16 * (175143 : ℤ) ∨
      ((v.val : ℤ) - (5031 / v.val : ℕ)) ^ 2 + 12 = 16 * (18907 : ℤ) ∨
      ((v.val : ℤ) - (5031 / v.val : ℕ)) ^ 2 + 12 = 16 * (8743 : ℤ) ∨
      ((v.val : ℤ) - (5031 / v.val : ℕ)) ^ 2 + 12 = 16 * (507 : ℤ) ∨
      ((v.val : ℤ) - (5031 / v.val : ℕ)) ^ 2 + 12 = 16 * (343 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 629) ^ 72 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair | hpair | hpair
  · exact reject_power (d := 1581307) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1581307) hm hd hpair) hpow)
  · exact reject_power (d := 175143) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 175143) hm hd hpair) hpow)
  · exact reject_power (d := 18907) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 18907) hm hd hpair) hpow)
  · exact reject_power (d := 8743) (rem := 62) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 8743) hm hd hpair) hpow)
  · exact reject_power (d := 507) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 507) hm hd hpair) hpow)
  · exact reject_power (d := 343) (rem := 38) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 343) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_653 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 653) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 653)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 5223) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (5223 / v.val) = 5223 →
      ((v.val : ℤ) - (5223 / v.val : ℕ)) ^ 2 + 12 = 16 * (1704331 : ℤ) ∨
      ((v.val : ℤ) - (5223 / v.val : ℕ)) ^ 2 + 12 = 16 * (188791 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 653) ^ 652 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 1704331) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1704331) hm hd hpair) hpow)
  · exact reject_power (d := 188791) (rem := 74) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 188791) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_661 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 661) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 661)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 5287) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (5287 / v.val) = 5287 →
      ((v.val : ℤ) - (5287 / v.val : ℕ)) ^ 2 + 12 = 16 * (1746363 : ℤ) ∨
      ((v.val : ℤ) - (5287 / v.val : ℕ)) ^ 2 + 12 = 16 * (5403 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 661) ^ 660 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 1746363) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1746363) hm hd hpair) hpow)
  · exact reject_power (d := 5403) (rem := 246) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 5403) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_677 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 677) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 677)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 5415) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (5415 / v.val) = 5415 →
      ((v.val : ℤ) - (5415 / v.val : ℕ)) ^ 2 + 12 = 16 * (1831963 : ℤ) ∨
      ((v.val : ℤ) - (5415 / v.val : ℕ)) ^ 2 + 12 = 16 * (202951 : ℤ) ∨
      ((v.val : ℤ) - (5415 / v.val : ℕ)) ^ 2 + 12 = 16 * (72631 : ℤ) ∨
      ((v.val : ℤ) - (5415 / v.val : ℕ)) ^ 2 + 12 = 16 * (7483 : ℤ) ∨
      ((v.val : ℤ) - (5415 / v.val : ℕ)) ^ 2 + 12 = 16 * (4423 : ℤ) ∨
      ((v.val : ℤ) - (5415 / v.val : ℕ)) ^ 2 + 12 = 16 * (91 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 677) ^ 676 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair | hpair | hpair
  · exact reject_power (d := 1831963) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1831963) hm hd hpair) hpow)
  · exact reject_power (d := 202951) (rem := 302) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 202951) hm hd hpair) hpow)
  · exact reject_power (d := 72631) (rem := 598) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 72631) hm hd hpair) hpow)
  · exact reject_power (d := 7483) (rem := 94) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 7483) hm hd hpair) hpow)
  · exact reject_power (d := 4423) (rem := 58) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 4423) hm hd hpair) hpow)
  · exact reject_power (d := 91) (rem := 182) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 91) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_685 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 685) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 685)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 5479) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (5479 / v.val) = 5479 →
      ((v.val : ℤ) - (5479 / v.val : ℕ)) ^ 2 + 12 = 16 * (1875531 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 685) ^ 68 = 1 := by decide +kernel
  have hpair := ht
  exact reject_power (d := 1875531) (rem := 46) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1875531) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_701 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 701) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 701)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 5607) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (5607 / v.val) = 5607 →
      ((v.val : ℤ) - (5607 / v.val : ℕ)) ^ 2 + 12 = 16 * (1964203 : ℤ) ∨
      ((v.val : ℤ) - (5607 / v.val : ℕ)) ^ 2 + 12 = 16 * (217623 : ℤ) ∨
      ((v.val : ℤ) - (5607 / v.val : ℕ)) ^ 2 + 12 = 16 * (39403 : ℤ) ∨
      ((v.val : ℤ) - (5607 / v.val : ℕ)) ^ 2 + 12 = 16 * (23563 : ℤ) ∨
      ((v.val : ℤ) - (5607 / v.val : ℕ)) ^ 2 + 12 = 16 * (3783 : ℤ) ∨
      ((v.val : ℤ) - (5607 / v.val : ℕ)) ^ 2 + 12 = 16 * (43 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 701) ^ 700 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair | hpair | hpair
  · exact reject_power (d := 1964203) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1964203) hm hd hpair) hpow)
  · exact reject_power (d := 217623) (rem := 546) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 217623) hm hd hpair) hpow)
  · exact reject_power (d := 39403) (rem := 406) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 39403) hm hd hpair) hpow)
  · exact reject_power (d := 23563) (rem := 226) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 23563) hm hd hpair) hpow)
  · exact reject_power (d := 3783) (rem := 566) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 3783) hm hd hpair) hpow)
  · exact reject_power (d := 43) (rem := 86) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 43) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_709 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 709) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 709)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 5671) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (5671 / v.val) = 5671 →
      ((v.val : ℤ) - (5671 / v.val : ℕ)) ^ 2 + 12 = 16 * (2009307 : ℤ) ∨
      ((v.val : ℤ) - (5671 / v.val : ℕ)) ^ 2 + 12 = 16 * (183 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 709) ^ 708 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 2009307) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 2009307) hm hd hpair) hpow)
  · exact reject_power (d := 183) (rem := 366) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 183) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_733 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 733) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 733)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 5863) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (5863 / v.val) = 5863 →
      ((v.val : ℤ) - (5863 / v.val : ℕ)) ^ 2 + 12 = 16 * (2147691 : ℤ) ∨
      ((v.val : ℤ) - (5863 / v.val : ℕ)) ^ 2 + 12 = 16 * (17031 : ℤ) ∨
      ((v.val : ℤ) - (5863 / v.val : ℕ)) ^ 2 + 12 = 16 * (11991 : ℤ) ∨
      ((v.val : ℤ) - (5863 / v.val : ℕ)) ^ 2 + 12 = 16 * (651 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 733) ^ 244 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 2147691) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 2147691) hm hd hpair) hpow)
  · exact reject_power (d := 17031) (rem := 146) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 17031) hm hd hpair) hpow)
  · exact reject_power (d := 11991) (rem := 70) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 11991) hm hd hpair) hpow)
  · exact reject_power (d := 651) (rem := 82) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 651) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_757 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 757) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 757)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 6055) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (6055 / v.val) = 6055 →
      ((v.val : ℤ) - (6055 / v.val : ℕ)) ^ 2 + 12 = 16 * (2290683 : ℤ) ∨
      ((v.val : ℤ) - (6055 / v.val : ℕ)) ^ 2 + 12 = 16 * (90903 : ℤ) ∨
      ((v.val : ℤ) - (6055 / v.val : ℕ)) ^ 2 + 12 = 16 * (46011 : ℤ) ∨
      ((v.val : ℤ) - (6055 / v.val : ℕ)) ^ 2 + 12 = 16 * (1191 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 757) ^ 756 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 2290683) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 2290683) hm hd hpair) hpow)
  · exact reject_power (d := 90903) (rem := 366) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 90903) hm hd hpair) hpow)
  · exact reject_power (d := 46011) (rem := 546) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 46011) hm hd hpair) hpow)
  · exact reject_power (d := 1191) (rem := 114) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1191) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_773 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 773) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 773)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 6183) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (6183 / v.val) = 6183 →
      ((v.val : ℤ) - (6183 / v.val : ℕ)) ^ 2 + 12 = 16 * (2388571 : ℤ) ∨
      ((v.val : ℤ) - (6183 / v.val : ℕ)) ^ 2 + 12 = 16 * (264711 : ℤ) ∨
      ((v.val : ℤ) - (6183 / v.val : ℕ)) ^ 2 + 12 = 16 * (28731 : ℤ) ∨
      ((v.val : ℤ) - (6183 / v.val : ℕ)) ^ 2 + 12 = 16 * (2551 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 773) ^ 772 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 2388571) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 2388571) hm hd hpair) hpow)
  · exact reject_power (d := 264711) (rem := 602) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 264711) hm hd hpair) hpow)
  · exact reject_power (d := 28731) (rem := 334) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 28731) hm hd hpair) hpow)
  · exact reject_power (d := 2551) (rem := 470) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 2551) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_797 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 797) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 797)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 6375) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (6375 / v.val) = 6375 →
      ((v.val : ℤ) - (6375 / v.val : ℕ)) ^ 2 + 12 = 16 * (2539243 : ℤ) ∨
      ((v.val : ℤ) - (6375 / v.val : ℕ)) ^ 2 + 12 = 16 * (281431 : ℤ) ∨
      ((v.val : ℤ) - (6375 / v.val : ℕ)) ^ 2 + 12 = 16 * (100807 : ℤ) ∨
      ((v.val : ℤ) - (6375 / v.val : ℕ)) ^ 2 + 12 = 16 * (10507 : ℤ) ∨
      ((v.val : ℤ) - (6375 / v.val : ℕ)) ^ 2 + 12 = 16 * (8011 : ℤ) ∨
      ((v.val : ℤ) - (6375 / v.val : ℕ)) ^ 2 + 12 = 16 * (3307 : ℤ) ∨
      ((v.val : ℤ) - (6375 / v.val : ℕ)) ^ 2 + 12 = 16 * (343 : ℤ) ∨
      ((v.val : ℤ) - (6375 / v.val : ℕ)) ^ 2 + 12 = 16 * (7 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 797) ^ 796 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair | hpair | hpair | hpair | hpair
  · exact reject_power (d := 2539243) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 2539243) hm hd hpair) hpow)
  · exact reject_power (d := 281431) (rem := 90) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 281431) hm hd hpair) hpow)
  · exact reject_power (d := 100807) (rem := 226) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 100807) hm hd hpair) hpow)
  · exact reject_power (d := 10507) (rem := 318) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 10507) hm hd hpair) hpow)
  · exact reject_power (d := 8011) (rem := 102) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 8011) hm hd hpair) hpow)
  · exact reject_power (d := 3307) (rem := 246) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 3307) hm hd hpair) hpow)
  · exact reject_power (d := 343) (rem := 686) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 343) hm hd hpair) hpow)
  · exact reject_power (d := 7) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 7) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_821 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 821) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 821)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 6567) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (6567 / v.val) = 6567 →
      ((v.val : ℤ) - (6567 / v.val : ℕ)) ^ 2 + 12 = 16 * (2694523 : ℤ) ∨
      ((v.val : ℤ) - (6567 / v.val : ℕ)) ^ 2 + 12 = 16 * (298663 : ℤ) ∨
      ((v.val : ℤ) - (6567 / v.val : ℕ)) ^ 2 + 12 = 16 * (21463 : ℤ) ∨
      ((v.val : ℤ) - (6567 / v.val : ℕ)) ^ 2 + 12 = 16 * (1723 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 821) ^ 820 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 2694523) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 2694523) hm hd hpair) hpow)
  · exact reject_power (d := 298663) (rem := 366) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 298663) hm hd hpair) hpow)
  · exact reject_power (d := 21463) (rem := 286) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 21463) hm hd hpair) hpow)
  · exact reject_power (d := 1723) (rem := 166) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1723) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_829 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 829) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 829)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 6631) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (6631 / v.val) = 6631 →
      ((v.val : ℤ) - (6631 / v.val : ℕ)) ^ 2 + 12 = 16 * (2747307 : ℤ) ∨
      ((v.val : ℤ) - (6631 / v.val : ℕ)) ^ 2 + 12 = 16 * (6807 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 829) ^ 828 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 2747307) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 2747307) hm hd hpair) hpow)
  · exact reject_power (d := 6807) (rem := 366) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 6807) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_845 {m j k n : ℕ} {ε : ℤ} (hm : m % 2 = 1) (hε : ε ^ 2 = 1)
    (hB : (2 : ℤ) ^ m + ε * 2 ^ ((m + 1) / 2) + 1 = 845 * (4 + (n : ℤ) ^ 2))
    (hjk : j * k + 1 = 8 * 845)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 6759) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (6759 / v.val) = 6759 →
      ((v.val : ℤ) - (6759 / v.val : ℕ)) ^ 2 + 12 = 16 * (2854411 : ℤ) ∨
      ((v.val : ℤ) - (6759 / v.val : ℕ)) ^ 2 + 12 = 16 * (316407 : ℤ) ∨
      ((v.val : ℤ) - (6759 / v.val : ℕ)) ^ 2 + 12 = 16 * (34411 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 845) ^ 156 = 1 := by decide +kernel
  have hpow := cofactor_pow hm hε hB
  rcases ht with hpair | hpair | hpair
  · exact reject_power (d := 2854411) (rem := 2) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 2854411) hm hd hpair) hpow)
  · exact reject_branches (d := 316407) hperiod (by decide +kernel) (by decide +kernel)
      (branch_transfer hm (by decide +kernel) (pair_difference (d := 316407) hm hd hpair) hε hB)
  · exact reject_power (d := 34411) (rem := 26) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 34411) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_853 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 853) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 853)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 6823) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (6823 / v.val) = 6823 →
      ((v.val : ℤ) - (6823 / v.val : ℕ)) ^ 2 + 12 = 16 * (2908731 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 853) ^ 852 = 1 := by decide +kernel
  have hpair := ht
  exact reject_power (d := 2908731) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 2908731) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_877 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 877) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 877)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 7015) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (7015 / v.val) = 7015 →
      ((v.val : ℤ) - (7015 / v.val : ℕ)) ^ 2 + 12 = 16 * (3074763 : ℤ) ∨
      ((v.val : ℤ) - (7015 / v.val : ℕ)) ^ 2 + 12 = 16 * (122151 : ℤ) ∨
      ((v.val : ℤ) - (7015 / v.val : ℕ)) ^ 2 + 12 = 16 * (4971 : ℤ) ∨
      ((v.val : ℤ) - (7015 / v.val : ℕ)) ^ 2 + 12 = 16 * (183 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 877) ^ 876 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 3074763) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 3074763) hm hd hpair) hpow)
  · exact reject_power (d := 122151) (rem := 774) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 122151) hm hd hpair) hpow)
  · exact reject_power (d := 4971) (rem := 306) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 4971) hm hd hpair) hpow)
  · exact reject_power (d := 183) (rem := 366) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 183) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_901 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 901) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 901)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 7207) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (7207 / v.val) = 7207 →
      ((v.val : ℤ) - (7207 / v.val : ℕ)) ^ 2 + 12 = 16 * (3245403 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 901) ^ 104 = 1 := by decide +kernel
  have hpair := ht
  exact reject_power (d := 3245403) (rem := 62) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 3245403) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_941 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 941) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 941)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 7527) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (7527 / v.val) = 7527 →
      ((v.val : ℤ) - (7527 / v.val : ℕ)) ^ 2 + 12 = 16 * (3540043 : ℤ) ∨
      ((v.val : ℤ) - (7527 / v.val : ℕ)) ^ 2 + 12 = 16 * (392503 : ℤ) ∨
      ((v.val : ℤ) - (7527 / v.val : ℕ)) ^ 2 + 12 = 16 * (20023 : ℤ) ∨
      ((v.val : ℤ) - (7527 / v.val : ℕ)) ^ 2 + 12 = 16 * (1483 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 941) ^ 940 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 3540043) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 3540043) hm hd hpair) hpow)
  · exact reject_power (d := 392503) (rem := 106) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 392503) hm hd hpair) hpow)
  · exact reject_power (d := 20023) (rem := 566) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 20023) hm hd hpair) hpow)
  · exact reject_power (d := 1483) (rem := 146) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1483) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_949 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 949) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 949)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 7591) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (7591 / v.val) = 7591 →
      ((v.val : ℤ) - (7591 / v.val : ℕ)) ^ 2 + 12 = 16 * (3600507 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 949) ^ 36 = 1 := by decide +kernel
  have hpair := ht
  exact reject_power (d := 3600507) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 3600507) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_965 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 965) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 965)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 7719) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (7719 / v.val) = 7719 →
      ((v.val : ℤ) - (7719 / v.val : ℕ)) ^ 2 + 12 = 16 * (3722971 : ℤ) ∨
      ((v.val : ℤ) - (7719 / v.val : ℕ)) ^ 2 + 12 = 16 * (412807 : ℤ) ∨
      ((v.val : ℤ) - (7719 / v.val : ℕ)) ^ 2 + 12 = 16 * (2971 : ℤ) ∨
      ((v.val : ℤ) - (7719 / v.val : ℕ)) ^ 2 + 12 = 16 * (7 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 965) ^ 96 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 3722971) (rem := 86) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 3722971) hm hd hpair) hpow)
  · exact reject_power (d := 412807) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 412807) hm hd hpair) hpow)
  · exact reject_power (d := 2971) (rem := 86) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 2971) hm hd hpair) hpow)
  · exact reject_power (d := 7) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 7) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_997 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 997) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 997)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 7975) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (7975 / v.val) = 7975 →
      ((v.val : ℤ) - (7975 / v.val : ℕ)) ^ 2 + 12 = 16 * (3974043 : ℤ) ∨
      ((v.val : ℤ) - (7975 / v.val : ℕ)) ^ 2 + 12 = 16 * (158007 : ℤ) ∨
      ((v.val : ℤ) - (7975 / v.val : ℕ)) ^ 2 + 12 = 16 * (31863 : ℤ) ∨
      ((v.val : ℤ) - (7975 / v.val : ℕ)) ^ 2 + 12 = 16 * (5403 : ℤ) ∨
      ((v.val : ℤ) - (7975 / v.val : ℕ)) ^ 2 + 12 = 16 * (3783 : ℤ) ∨
      ((v.val : ℤ) - (7975 / v.val : ℕ)) ^ 2 + 12 = 16 * (507 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 997) ^ 332 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair | hpair | hpair
  · exact reject_power (d := 3974043) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 3974043) hm hd hpair) hpow)
  · exact reject_power (d := 158007) (rem := 282) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 158007) hm hd hpair) hpow)
  · exact reject_power (d := 31863) (rem := 314) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 31863) hm hd hpair) hpow)
  · exact reject_power (d := 5403) (rem := 182) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 5403) hm hd hpair) hpow)
  · exact reject_power (d := 3783) (rem := 262) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 3783) hm hd hpair) hpow)
  · exact reject_power (d := 507) (rem := 18) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 507) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1013 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1013) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1013)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 8103) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (8103 / v.val) = 8103 →
      ((v.val : ℤ) - (8103 / v.val : ℕ)) ^ 2 + 12 = 16 * (4102651 : ℤ) ∨
      ((v.val : ℤ) - (8103 / v.val : ℕ)) ^ 2 + 12 = 16 * (454951 : ℤ) ∨
      ((v.val : ℤ) - (8103 / v.val : ℕ)) ^ 2 + 12 = 16 * (2071 : ℤ) ∨
      ((v.val : ℤ) - (8103 / v.val : ℕ)) ^ 2 + 12 = 16 * (91 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1013) ^ 92 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 4102651) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 4102651) hm hd hpair) hpow)
  · exact reject_power (d := 454951) (rem := 22) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 454951) hm hd hpair) hpow)
  · exact reject_power (d := 2071) (rem := 2) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 2071) hm hd hpair) hpow)
  · exact reject_power (d := 91) (rem := 90) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 91) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1021 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1021) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1021)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 8167) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (8167 / v.val) = 8167 →
      ((v.val : ℤ) - (8167 / v.val : ℕ)) ^ 2 + 12 = 16 * (4167723 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1021) ^ 340 = 1 := by decide +kernel
  have hpair := ht
  exact reject_power (d := 4167723) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 4167723) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1037 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1037) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1037)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 8295) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (8295 / v.val) = 8295 →
      ((v.val : ℤ) - (8295 / v.val : ℕ)) ^ 2 + 12 = 16 * (4299403 : ℤ) ∨
      ((v.val : ℤ) - (8295 / v.val : ℕ)) ^ 2 + 12 = 16 * (476791 : ℤ) ∨
      ((v.val : ℤ) - (8295 / v.val : ℕ)) ^ 2 + 12 = 16 * (170983 : ℤ) ∨
      ((v.val : ℤ) - (8295 / v.val : ℕ)) ^ 2 + 12 = 16 * (86731 : ℤ) ∨
      ((v.val : ℤ) - (8295 / v.val : ℕ)) ^ 2 + 12 = 16 * (18091 : ℤ) ∨
      ((v.val : ℤ) - (8295 / v.val : ℕ)) ^ 2 + 12 = 16 * (8743 : ℤ) ∨
      ((v.val : ℤ) - (8295 / v.val : ℕ)) ^ 2 + 12 = 16 * (2551 : ℤ) ∨
      ((v.val : ℤ) - (8295 / v.val : ℕ)) ^ 2 + 12 = 16 * (43 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1037) ^ 120 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair | hpair | hpair | hpair | hpair
  · exact reject_power (d := 4299403) (rem := 86) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 4299403) hm hd hpair) hpow)
  · exact reject_power (d := 476791) (rem := 62) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 476791) hm hd hpair) hpow)
  · exact reject_power (d := 170983) (rem := 86) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 170983) hm hd hpair) hpow)
  · exact reject_power (d := 86731) (rem := 62) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 86731) hm hd hpair) hpow)
  · exact reject_power (d := 18091) (rem := 62) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 18091) hm hd hpair) hpow)
  · exact reject_power (d := 8743) (rem := 86) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 8743) hm hd hpair) hpow)
  · exact reject_power (d := 2551) (rem := 62) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 2551) hm hd hpair) hpow)
  · exact reject_power (d := 43) (rem := 86) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 43) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1061 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1061) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1061)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 8487) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (8487 / v.val) = 8487 →
      ((v.val : ℤ) - (8487 / v.val : ℕ)) ^ 2 + 12 = 16 * (4500763 : ℤ) ∨
      ((v.val : ℤ) - (8487 / v.val : ℕ)) ^ 2 + 12 = 16 * (499143 : ℤ) ∨
      ((v.val : ℤ) - (8487 / v.val : ℕ)) ^ 2 + 12 = 16 * (54523 : ℤ) ∨
      ((v.val : ℤ) - (8487 / v.val : ℕ)) ^ 2 + 12 = 16 * (7483 : ℤ) ∨
      ((v.val : ℤ) - (8487 / v.val : ℕ)) ^ 2 + 12 = 16 * (1723 : ℤ) ∨
      ((v.val : ℤ) - (8487 / v.val : ℕ)) ^ 2 + 12 = 16 * (183 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1061) ^ 1060 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair | hpair | hpair
  · exact reject_power (d := 4500763) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 4500763) hm hd hpair) hpow)
  · exact reject_power (d := 499143) (rem := 826) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 499143) hm hd hpair) hpow)
  · exact reject_power (d := 54523) (rem := 926) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 54523) hm hd hpair) hpow)
  · exact reject_power (d := 7483) (rem := 126) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 7483) hm hd hpair) hpow)
  · exact reject_power (d := 1723) (rem := 266) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1723) hm hd hpair) hpow)
  · exact reject_power (d := 183) (rem := 366) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 183) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1069 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1069) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1069)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 8551) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (8551 / v.val) = 8551 →
      ((v.val : ℤ) - (8551 / v.val : ℕ)) ^ 2 + 12 = 16 * (4568907 : ℤ) ∨
      ((v.val : ℤ) - (8551 / v.val : ℕ)) ^ 2 + 12 = 16 * (14763 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1069) ^ 356 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 4568907) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 4568907) hm hd hpair) hpow)
  · exact reject_power (d := 14763) (rem := 334) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 14763) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1093 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1093) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1093)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 8743) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (8743 / v.val) = 8743 →
      ((v.val : ℤ) - (8743 / v.val : ℕ)) ^ 2 + 12 = 16 * (4776411 : ℤ) ∨
      ((v.val : ℤ) - (8743 / v.val : ℕ)) ^ 2 + 12 = 16 * (96411 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1093) ^ 364 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 4776411) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 4776411) hm hd hpair) hpow)
  · exact reject_power (d := 96411) (rem := 266) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 96411) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1109 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1109) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1109)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 8871) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (8871 / v.val) = 8871 →
      ((v.val : ℤ) - (8871 / v.val : ℕ)) ^ 2 + 12 = 16 * (4917307 : ℤ) ∨
      ((v.val : ℤ) - (8871 / v.val : ℕ)) ^ 2 + 12 = 16 * (545383 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1109) ^ 1108 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 4917307) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 4917307) hm hd hpair) hpow)
  · exact reject_power (d := 545383) (rem := 494) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 545383) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1117 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1117) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1117)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 8935) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (8935 / v.val) = 8935 →
      ((v.val : ℤ) - (8935 / v.val : ℕ)) ^ 2 + 12 = 16 * (4988523 : ℤ) ∨
      ((v.val : ℤ) - (8935 / v.val : ℕ)) ^ 2 + 12 = 16 * (198471 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1117) ^ 1116 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 4988523) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 4988523) hm hd hpair) hpow)
  · exact reject_power (d := 198471) (rem := 762) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 198471) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1157 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1157) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1157)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 9255) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (9255 / v.val) = 9255 →
      ((v.val : ℤ) - (9255 / v.val : ℕ)) ^ 2 + 12 = 16 * (5352283 : ℤ) ∨
      ((v.val : ℤ) - (9255 / v.val : ℕ)) ^ 2 + 12 = 16 * (593671 : ℤ) ∨
      ((v.val : ℤ) - (9255 / v.val : ℕ)) ^ 2 + 12 = 16 * (212983 : ℤ) ∨
      ((v.val : ℤ) - (9255 / v.val : ℕ)) ^ 2 + 12 = 16 * (22651 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1157) ^ 132 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 5352283) (rem := 26) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 5352283) hm hd hpair) hpow)
  · exact reject_power (d := 593671) (rem := 2) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 593671) hm hd hpair) hpow)
  · exact reject_power (d := 212983) (rem := 2) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 212983) hm hd hpair) hpow)
  · exact reject_power (d := 22651) (rem := 26) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 22651) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1165 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1165) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1165)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 9319) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (9319 / v.val) = 9319 →
      ((v.val : ℤ) - (9319 / v.val : ℕ)) ^ 2 + 12 = 16 * (5426571 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1165) ^ 116 = 1 := by decide +kernel
  have hpair := ht
  exact reject_power (d := 5426571) (rem := 66) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 5426571) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1181 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1181) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1181)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 9447) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (9447 / v.val) = 9447 →
      ((v.val : ℤ) - (9447 / v.val : ℕ)) ^ 2 + 12 = 16 * (5576683 : ℤ) ∨
      ((v.val : ℤ) - (9447 / v.val : ℕ)) ^ 2 + 12 = 16 * (618583 : ℤ) ∨
      ((v.val : ℤ) - (9447 / v.val : ℕ)) ^ 2 + 12 = 16 * (1483 : ℤ) ∨
      ((v.val : ℤ) - (9447 / v.val : ℕ)) ^ 2 + 12 = 16 * (343 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1181) ^ 236 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 5576683) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 5576683) hm hd hpair) hpow)
  · exact reject_power (d := 618583) (rem := 54) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 618583) hm hd hpair) hpow)
  · exact reject_power (d := 1483) (rem := 134) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1483) hm hd hpair) hpow)
  · exact reject_power (d := 343) (rem := 214) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 343) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1189 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1189) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1189)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 9511) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (9511 / v.val) = 9511 →
      ((v.val : ℤ) - (9511 / v.val : ℕ)) ^ 2 + 12 = 16 * (5652507 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1189) ^ 140 = 1 := by decide +kernel
  have hpair := ht
  exact reject_power (d := 5652507) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 5652507) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1205 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1205) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1205)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 9639) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (9639 / v.val) = 9639 →
      ((v.val : ℤ) - (9639 / v.val : ℕ)) ^ 2 + 12 = 16 * (5805691 : ℤ) ∨
      ((v.val : ℤ) - (9639 / v.val : ℕ)) ^ 2 + 12 = 16 * (644007 : ℤ) ∨
      ((v.val : ℤ) - (9639 / v.val : ℕ)) ^ 2 + 12 = 16 * (117307 : ℤ) ∨
      ((v.val : ℤ) - (9639 / v.val : ℕ)) ^ 2 + 12 = 16 * (70491 : ℤ) ∨
      ((v.val : ℤ) - (9639 / v.val : ℕ)) ^ 2 + 12 = 16 * (18907 : ℤ) ∨
      ((v.val : ℤ) - (9639 / v.val : ℕ)) ^ 2 + 12 = 16 * (11991 : ℤ) ∨
      ((v.val : ℤ) - (9639 / v.val : ℕ)) ^ 2 + 12 = 16 * (6807 : ℤ) ∨
      ((v.val : ℤ) - (9639 / v.val : ℕ)) ^ 2 + 12 = 16 * (1191 : ℤ) ∨
      ((v.val : ℤ) - (9639 / v.val : ℕ)) ^ 2 + 12 = 16 * (507 : ℤ) ∨
      ((v.val : ℤ) - (9639 / v.val : ℕ)) ^ 2 + 12 = 16 * (91 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1205) ^ 24 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair | hpair | hpair | hpair | hpair | hpair | hpair
  · exact reject_power (d := 5805691) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 5805691) hm hd hpair) hpow)
  · exact reject_power (d := 644007) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 644007) hm hd hpair) hpow)
  · exact reject_power (d := 117307) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 117307) hm hd hpair) hpow)
  · exact reject_power (d := 70491) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 70491) hm hd hpair) hpow)
  · exact reject_power (d := 18907) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 18907) hm hd hpair) hpow)
  · exact reject_power (d := 11991) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 11991) hm hd hpair) hpow)
  · exact reject_power (d := 6807) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 6807) hm hd hpair) hpow)
  · exact reject_power (d := 1191) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1191) hm hd hpair) hpow)
  · exact reject_power (d := 507) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 507) hm hd hpair) hpow)
  · exact reject_power (d := 91) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 91) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1213 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1213) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1213)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 9703) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (9703 / v.val) = 9703 →
      ((v.val : ℤ) - (9703 / v.val : ℕ)) ^ 2 + 12 = 16 * (5883051 : ℤ) ∨
      ((v.val : ℤ) - (9703 / v.val : ℕ)) ^ 2 + 12 = 16 * (4971 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1213) ^ 1212 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 5883051) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 5883051) hm hd hpair) hpow)
  · exact reject_power (d := 4971) (rem := 246) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 4971) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1229 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1229) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1229)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 9831) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (9831 / v.val) = 9831 →
      ((v.val : ℤ) - (9831 / v.val : ℕ)) ^ 2 + 12 = 16 * (6039307 : ℤ) ∨
      ((v.val : ℤ) - (9831 / v.val : ℕ)) ^ 2 + 12 = 16 * (669943 : ℤ) ∨
      ((v.val : ℤ) - (9831 / v.val : ℕ)) ^ 2 + 12 = 16 * (6007 : ℤ) ∨
      ((v.val : ℤ) - (9831 / v.val : ℕ)) ^ 2 + 12 = 16 * (43 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1229) ^ 1228 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 6039307) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 6039307) hm hd hpair) hpow)
  · exact reject_power (d := 669943) (rem := 138) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 669943) hm hd hpair) hpow)
  · exact reject_power (d := 6007) (rem := 962) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 6007) hm hd hpair) hpow)
  · exact reject_power (d := 43) (rem := 86) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 43) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1237 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1237) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1237)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 9895) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (9895 / v.val) = 9895 →
      ((v.val : ℤ) - (9895 / v.val : ℕ)) ^ 2 + 12 = 16 * (6118203 : ℤ) ∨
      ((v.val : ℤ) - (9895 / v.val : ℕ)) ^ 2 + 12 = 16 * (243543 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1237) ^ 1236 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 6118203) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 6118203) hm hd hpair) hpow)
  · exact reject_power (d := 243543) (rem := 102) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 243543) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1261 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1261) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1261)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 10087) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (10087 / v.val) = 10087 →
      ((v.val : ℤ) - (10087 / v.val : ℕ)) ^ 2 + 12 = 16 * (6357963 : ℤ) ∨
      ((v.val : ℤ) - (10087 / v.val : ℕ)) ^ 2 + 12 = 16 * (128523 : ℤ) ∨
      ((v.val : ℤ) - (10087 / v.val : ℕ)) ^ 2 + 12 = 16 * (51303 : ℤ) ∨
      ((v.val : ℤ) - (10087 / v.val : ℕ)) ^ 2 + 12 = 16 * (183 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1261) ^ 48 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 6357963) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 6357963) hm hd hpair) hpow)
  · exact reject_power (d := 128523) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 128523) hm hd hpair) hpow)
  · exact reject_power (d := 51303) (rem := 30) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 51303) hm hd hpair) hpow)
  · exact reject_power (d := 183) (rem := 30) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 183) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1277 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1277) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1277)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 10215) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (10215 / v.val) = 10215 →
      ((v.val : ℤ) - (10215 / v.val : ℕ)) ^ 2 + 12 = 16 * (6520363 : ℤ) ∨
      ((v.val : ℤ) - (10215 / v.val : ℕ)) ^ 2 + 12 = 16 * (723351 : ℤ) ∨
      ((v.val : ℤ) - (10215 / v.val : ℕ)) ^ 2 + 12 = 16 * (259591 : ℤ) ∨
      ((v.val : ℤ) - (10215 / v.val : ℕ)) ^ 2 + 12 = 16 * (79243 : ℤ) ∨
      ((v.val : ℤ) - (10215 / v.val : ℕ)) ^ 2 + 12 = 16 * (27723 : ℤ) ∨
      ((v.val : ℤ) - (10215 / v.val : ℕ)) ^ 2 + 12 = 16 * (2071 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1277) ^ 1276 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair | hpair | hpair
  · exact reject_power (d := 6520363) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 6520363) hm hd hpair) hpow)
  · exact reject_power (d := 723351) (rem := 994) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 723351) hm hd hpair) hpow)
  · exact reject_power (d := 259591) (rem := 1126) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 259591) hm hd hpair) hpow)
  · exact reject_power (d := 79243) (rem := 262) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 79243) hm hd hpair) hpow)
  · exact reject_power (d := 27723) (rem := 578) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 27723) hm hd hpair) hpow)
  · exact reject_power (d := 2071) (rem := 314) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 2071) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1285 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1285) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1285)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 10279) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (10279 / v.val) = 10279 →
      ((v.val : ℤ) - (10279 / v.val : ℕ)) ^ 2 + 12 = 16 * (6602331 : ℤ) ∨
      ((v.val : ℤ) - (10279 / v.val : ℕ)) ^ 2 + 12 = 16 * (17031 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1285) ^ 16 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 6602331) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 6602331) hm hd hpair) hpow)
  · exact reject_power (d := 17031) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 17031) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1301 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1301) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1301)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 10407) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (10407 / v.val) = 10407 →
      ((v.val : ℤ) - (10407 / v.val : ℕ)) ^ 2 + 12 = 16 * (6767803 : ℤ) ∨
      ((v.val : ℤ) - (10407 / v.val : ℕ)) ^ 2 + 12 = 16 * (750823 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1301) ^ 1300 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 6767803) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 6767803) hm hd hpair) hpow)
  · exact reject_power (d := 750823) (rem := 146) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 750823) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1373 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1373) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1373)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 10983) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (10983 / v.val) = 10983 →
      ((v.val : ℤ) - (10983 / v.val : ℕ)) ^ 2 + 12 = 16 * (7537771 : ℤ) ∨
      ((v.val : ℤ) - (10983 / v.val : ℕ)) ^ 2 + 12 = 16 * (836311 : ℤ) ∨
      ((v.val : ℤ) - (10983 / v.val : ℕ)) ^ 2 + 12 = 16 * (152491 : ℤ) ∨
      ((v.val : ℤ) - (10983 / v.val : ℕ)) ^ 2 + 12 = 16 * (15751 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1373) ^ 1372 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 7537771) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 7537771) hm hd hpair) hpow)
  · exact reject_power (d := 836311) (rem := 154) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 836311) hm hd hpair) hpow)
  · exact reject_power (d := 152491) (rem := 398) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 152491) hm hd hpair) hpow)
  · exact reject_power (d := 15751) (rem := 1318) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 15751) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1381 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1381) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1381)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 11047) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (11047 / v.val) = 11047 →
      ((v.val : ℤ) - (11047 / v.val : ℕ)) ^ 2 + 12 = 16 * (7625883 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1381) ^ 1380 = 1 := by decide +kernel
  have hpair := ht
  exact reject_power (d := 7625883) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 7625883) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1405 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1405) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1405)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 11239) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (11239 / v.val) = 11239 →
      ((v.val : ℤ) - (11239 / v.val : ℕ)) ^ 2 + 12 = 16 * (7893291 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1405) ^ 140 = 1 := by decide +kernel
  have hpair := ht
  exact reject_power (d := 7893291) (rem := 42) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 7893291) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1429 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1429) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1429)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 11431) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (11431 / v.val) = 11431 →
      ((v.val : ℤ) - (11431 / v.val : ℕ)) ^ 2 + 12 = 16 * (8165307 : ℤ) ∨
      ((v.val : ℤ) - (11431 / v.val : ℕ)) ^ 2 + 12 = 16 * (165243 : ℤ) ∨
      ((v.val : ℤ) - (11431 / v.val : ℕ)) ^ 2 + 12 = 16 * (14043 : ℤ) ∨
      ((v.val : ℤ) - (11431 / v.val : ℕ)) ^ 2 + 12 = 16 * (507 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1429) ^ 84 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 8165307) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 8165307) hm hd hpair) hpow)
  · exact reject_power (d := 165243) (rem := 30) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 165243) hm hd hpair) hpow)
  · exact reject_power (d := 14043) (rem := 30) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 14043) hm hd hpair) hpow)
  · exact reject_power (d := 507) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 507) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1445 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1445) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1445)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 11559) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (11559 / v.val) = 11559 →
      ((v.val : ℤ) - (11559 / v.val : ℕ)) ^ 2 + 12 = 16 * (8349211 : ℤ) ∨
      ((v.val : ℤ) - (11559 / v.val : ℕ)) ^ 2 + 12 = 16 * (926407 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1445) ^ 136 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 8349211) (rem := 70) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 8349211) hm hd hpair) hpow)
  · exact reject_power (d := 926407) (rem := 86) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 926407) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1453 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1453) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1453)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 11623) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (11623 / v.val) = 11623 →
      ((v.val : ℤ) - (11623 / v.val : ℕ)) ^ 2 + 12 = 16 * (8441931 : ℤ) ∨
      ((v.val : ℤ) - (11623 / v.val : ℕ)) ^ 2 + 12 = 16 * (1191 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1453) ^ 1452 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 8441931) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 8441931) hm hd hpair) hpow)
  · exact reject_power (d := 1191) (rem := 930) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1191) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1469 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1469) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1469)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 11751) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (11751 / v.val) = 11751 →
      ((v.val : ℤ) - (11751 / v.val : ℕ)) ^ 2 + 12 = 16 * (8628907 : ℤ) ∨
      ((v.val : ℤ) - (11751 / v.val : ℕ)) ^ 2 + 12 = 16 * (957463 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1469) ^ 84 = 1 := by decide +kernel
  rcases ht with hpair | hpair
  · exact reject_power (d := 8628907) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 8628907) hm hd hpair) hpow)
  · exact reject_power (d := 957463) (rem := 62) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 957463) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1493 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1493) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1493)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 11943) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (11943 / v.val) = 11943 →
      ((v.val : ℤ) - (11943 / v.val : ℕ)) ^ 2 + 12 = 16 * (8913211 : ℤ) ∨
      ((v.val : ℤ) - (11943 / v.val : ℕ)) ^ 2 + 12 = 16 * (989031 : ℤ) ∨
      ((v.val : ℤ) - (11943 / v.val : ℕ)) ^ 2 + 12 = 16 * (108571 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1493) ^ 1492 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair
  · exact reject_power (d := 8913211) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 8913211) hm hd hpair) hpow)
  · exact reject_power (d := 989031) (rem := 1162) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 989031) hm hd hpair) hpow)
  · exact reject_power (d := 108571) (rem := 802) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 108571) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1517 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1517) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1517)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 12135) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (12135 / v.val) = 12135 →
      ((v.val : ℤ) - (12135 / v.val : ℕ)) ^ 2 + 12 = 16 * (9202123 : ℤ) ∨
      ((v.val : ℤ) - (12135 / v.val : ℕ)) ^ 2 + 12 = 16 * (1021111 : ℤ) ∨
      ((v.val : ℤ) - (12135 / v.val : ℕ)) ^ 2 + 12 = 16 * (366631 : ℤ) ∨
      ((v.val : ℤ) - (12135 / v.val : ℕ)) ^ 2 + 12 = 16 * (39403 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1517) ^ 180 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair
  · exact reject_power (d := 9202123) (rem := 146) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 9202123) hm hd hpair) hpow)
  · exact reject_power (d := 1021111) (rem := 122) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1021111) hm hd hpair) hpow)
  · exact reject_power (d := 366631) (rem := 122) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 366631) hm hd hpair) hpow)
  · exact reject_power (d := 39403) (rem := 146) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 39403) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1549 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1549) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1549)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 12391) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (12391 / v.val) = 12391 →
      ((v.val : ℤ) - (12391 / v.val : ℕ)) ^ 2 + 12 = 16 * (9594507 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1549) ^ 1548 = 1 := by decide +kernel
  have hpair := ht
  exact reject_power (d := 9594507) (rem := 6) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 9594507) hm hd hpair) hpow)

set_option maxRecDepth 8000 in
private theorem reject_1565 {m j k : ℕ} (hm : m % 2 = 1)
    (hpow : (2 : ZMod 1565) ^ (2 * m) = -1)
    (hjk : j * k + 1 = 8 * 1565)
    (hd : ((4 * m : ℕ) : ℤ) ∣ ((j : ℤ) - k) ^ 2 + 12) : False := by
  obtain ⟨v, hv, he⟩ := pair_normal (j := j) (k := k) (N := 12519) (by decide) (by decide) (by omega)
  have htable : ∀ v : Fin 114, v.val * (12519 / v.val) = 12519 →
      ((v.val : ℤ) - (12519 / v.val : ℕ)) ^ 2 + 12 = 16 * (9793771 : ℤ) ∨
      ((v.val : ℤ) - (12519 / v.val : ℕ)) ^ 2 + 12 = 16 * (1086807 : ℤ) ∨
      ((v.val : ℤ) - (12519 / v.val : ℕ)) ^ 2 + 12 = 16 * (119371 : ℤ) ∨
      ((v.val : ℤ) - (12519 / v.val : ℕ)) ^ 2 + 12 = 16 * (56407 : ℤ) ∨
      ((v.val : ℤ) - (12519 / v.val : ℕ)) ^ 2 + 12 = 16 * (4971 : ℤ) ∨
      ((v.val : ℤ) - (12519 / v.val : ℕ)) ^ 2 + 12 = 16 * (7 : ℤ) := by
    decide +kernel
  have ht := htable v hv
  rw [← he] at ht
  have hperiod : (2 : ZMod 1565) ^ 156 = 1 := by decide +kernel
  rcases ht with hpair | hpair | hpair | hpair | hpair | hpair
  · exact reject_power (d := 9793771) (rem := 26) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 9793771) hm hd hpair) hpow)
  · exact reject_power (d := 1086807) (rem := 66) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 1086807) hm hd hpair) hpow)
  · exact reject_power (d := 119371) (rem := 62) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 119371) hm hd hpair) hpow)
  · exact reject_power (d := 56407) (rem := 26) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 56407) hm hd hpair) hpow)
  · exact reject_power (d := 4971) (rem := 114) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 4971) hm hd hpair) hpow)
  · exact reject_power (d := 7) (rem := 14) hperiod (by decide +kernel)
      (by decide +kernel) (pow_transfer hm (by decide +kernel) (pair_difference (d := 7) hm hd hpair) hpow)

set_option maxHeartbeats 1200000 in
private theorem bounded_cofactor : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro m n c j k ε hmgt hm _hm9 hm3 hc8 hcl hcu hc25 hcr hε hB hjk hd
  have hct : ∃ t : ℕ, c = 53 + 8 * t ∧ t ≤ 192 := ⟨(c-53)/8, by omega, by omega⟩
  obtain ⟨t, rfl, ht⟩ := hct
  interval_cases t
  · exact reject_53 hmgt hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_61 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))
  · exact reject_85 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_101 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_109 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact hc25 (by decide)
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_149 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_157 hmgt hm hm3 hε hB hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_173 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_181 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_197 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_205 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_221 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_229 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))
  · exact (by decide : ¬ 11 % 4 = 1) (hcr 11 (by decide) (by decide))
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_269 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_277 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_293 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_317 hm (cofactor_pow hm hε hB) hjk hd
  · exact hc25 (by decide)
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 11 % 4 = 1) (hcr 11 (by decide) (by decide))
  · exact reject_349 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_365 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_373 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_389 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_397 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))
  · exact reject_421 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 19 % 4 = 1) (hcr 19 (by decide) (by decide))
  · exact reject_445 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_461 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_485 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_493 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_509 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 11 % 4 = 1) (hcr 11 (by decide) (by decide))
  · exact hc25 (by decide)
  · exact reject_533 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_541 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_557 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_565 hm hε hB hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))
  · exact (by decide : ¬ 19 % 4 = 1) (hcr 19 (by decide) (by decide))
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 11 % 4 = 1) (hcr 11 (by decide) (by decide))
  · exact reject_613 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_629 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_653 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_661 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_677 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_685 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_701 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_709 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact hc25 (by decide)
  · exact reject_733 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))
  · exact reject_757 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_773 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 11 % 4 = 1) (hcr 11 (by decide) (by decide))
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_797 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_821 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_829 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_845 hm hε hB hjk hd
  · exact reject_853 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 11 % 4 = 1) (hcr 11 (by decide) (by decide))
  · exact reject_877 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 19 % 4 = 1) (hcr 19 (by decide) (by decide))
  · exact reject_901 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))
  · exact hc25 (by decide)
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_941 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_949 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_965 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 23 % 4 = 1) (hcr 23 (by decide) (by decide))
  · exact reject_997 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_1013 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_1021 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_1037 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 11 % 4 = 1) (hcr 11 (by decide) (by decide))
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_1061 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_1069 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))
  · exact reject_1093 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_1109 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_1117 hm (cofactor_pow hm hε hB) hjk hd
  · exact hc25 (by decide)
  · exact (by decide : ¬ 11 % 4 = 1) (hcr 11 (by decide) (by decide))
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_1157 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_1165 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_1181 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_1189 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_1205 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_1213 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_1229 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_1237 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))
  · exact reject_1261 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_1277 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_1285 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_1301 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact hc25 (by decide)
  · exact (by decide : ¬ 31 % 4 = 1) (hcr 31 (by decide) (by decide))
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 19 % 4 = 1) (hcr 19 (by decide) (by decide))
  · exact (by decide : ¬ 23 % 4 = 1) (hcr 23 (by decide) (by decide))
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_1373 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_1381 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 11 % 4 = 1) (hcr 11 (by decide) (by decide))
  · exact reject_1405 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))
  · exact reject_1429 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_1445 hm (cofactor_pow hm hε hB) hjk hd
  · exact reject_1453 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_1469 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_1493 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 19 % 4 = 1) (hcr 19 (by decide) (by decide))
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_1517 hm (cofactor_pow hm hε hB) hjk hd
  · exact hc25 (by decide)
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 23 % 4 = 1) (hcr 23 (by decide) (by decide))
  · exact reject_1549 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact reject_1565 hm (cofactor_pow hm hε hB) hjk hd
  · exact (by decide : ¬ 11 % 4 = 1) (hcr 11 (by decide) (by decide))
  · exact (by decide : ¬ 3 % 4 = 1) (hcr 3 (by decide) (by decide))
  · exact (by decide : ¬ 7 % 4 = 1) (hcr 7 (by decide) (by decide))

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1.bounded_cofactor
