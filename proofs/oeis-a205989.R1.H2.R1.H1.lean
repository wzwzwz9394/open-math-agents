import OMAReductions.R_oeis_a205989_R1_H2_R1
import Mathlib

open OMA.S_oeis_a205989

private lemma pow_eq_one_of_dvd {M : Type*} [Monoid M] {x : M} {d m : ℕ}
    (hd : x ^ d = 1) (hdvd : d ∣ m) : x ^ m = 1 := by
  obtain ⟨c, rfl⟩ := hdvd
  rw [pow_mul, hd, one_pow]

private lemma order_eq_of_safe_prime {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hr_odd : 2 < r) (hq_eq : q - 1 = 2 * r)
    (h10_ne : (10 : ZMod q) ≠ 0)
    (h2 : (10 : ZMod q) ^ 2 ≠ 1) (hr_ne : (10 : ZMod q) ^ r ≠ 1) :
    orderOf (10 : ZMod q) = q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  set d := orderOf (10 : ZMod q)
  have hd1 : (10 : ZMod q) ^ d = 1 := pow_orderOf_eq_one (10 : ZMod q)
  have hdvd : d ∣ 2 * r := by
    rw [← hq_eq]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h10_ne)
  have hnd2 : ¬ d ∣ 2 := fun h => h2 (pow_eq_one_of_dvd hd1 h)
  have hndr : ¬ d ∣ r := fun h => hr_ne (pow_eq_one_of_dvd hd1 h)
  have hr_dvd_d : r ∣ d := by
    by_contra hnot
    have hcop_dr : Nat.Coprime d r := ((hr.coprime_iff_not_dvd).mpr hnot).symm
    exact hnd2 (hcop_dr.dvd_of_dvd_mul_right hdvd)
  obtain ⟨k, hk⟩ := hr_dvd_d
  have hdvd' : r * k ∣ r * 2 := by rw [← hk, mul_comm r 2]; exact hdvd
  have hk_dvd : k ∣ 2 := (mul_dvd_mul_iff_left hr.ne_zero).mp hdvd'
  have hk_le : k ≤ 2 := Nat.le_of_dvd (by decide) hk_dvd
  have hk_pos : 1 ≤ k := Nat.pos_of_dvd_of_pos hk_dvd (by decide)
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
  · exfalso; exact hndr ⟨1, by rw [hk]; ring⟩
  · omega

private lemma sq_step {M : Type*} [Monoid M] (x v : M) (m n : ℕ) (hmn : m * 2 = n) (hx : x ^ m = v) :
    x ^ n = v * v := by
  rw [← hmn, pow_mul, hx, sq]

private lemma p17_16 : (10 : ZMod 17) ^ 16 = 1 := by decide
private lemma p17_8 : (10 : ZMod 17) ^ 8 ≠ 1 := by decide

private lemma cand_17 : 17 ∈ Cands 1 := by
  have hq : Nat.Prime 17 := by norm_num
  have : Fact (Nat.Prime 17) := ⟨hq⟩
  refine ⟨hq, by norm_num, ?_⟩
  set d := orderOf (10 : ZMod 17)
  have hd1 : (10 : ZMod 17) ^ d = 1 := pow_orderOf_eq_one _
  have hdvd : d ∣ 16 := orderOf_dvd_of_pow_eq_one p17_16
  have hnd8 : ¬ d ∣ 8 := fun h => p17_8 (pow_eq_one_of_dvd hd1 h)
  have hd_le : d ≤ 16 := Nat.le_of_dvd (by decide) hdvd
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by decide)
  by_contra hne
  have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨
      d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] at hdvd hnd8 <;> omega

private lemma p109_all :
    (10 : ZMod 109) ^ 108 = 1 ∧ (10 : ZMod 109) ^ 54 ≠ 1 ∧ (10 : ZMod 109) ^ 36 ≠ 1 := by
  have a1 : (10 : ZMod 109) ^ 2 = 100 := by decide
  have a2 : (10 : ZMod 109) ^ 4 = 81 := by rw [sq_step _ _ 2 4 rfl a1]; decide
  have a3 : (10 : ZMod 109) ^ 8 = 21 := by rw [sq_step _ _ 4 8 rfl a2]; decide
  have a4 : (10 : ZMod 109) ^ 16 = 5 := by rw [sq_step _ _ 8 16 rfl a3]; decide
  have a5 : (10 : ZMod 109) ^ 32 = 25 := by rw [sq_step _ _ 16 32 rfl a4]; decide
  have a6 : (10 : ZMod 109) ^ 64 = 80 := by rw [sq_step _ _ 32 64 rfl a5]; decide
  have h36 : (10 : ZMod 109) ^ 36 = 63 := by
    rw [show (36 : ℕ) = 32 + 4 from rfl, pow_add, a5, a2]; decide
  have h54 : (10 : ZMod 109) ^ 54 = 108 := by
    rw [show (54 : ℕ) = 36 + 16 + 2 from rfl, pow_add, pow_add, h36, a4, a1]; decide
  have h108 : (10 : ZMod 109) ^ 108 = 1 := by
    rw [sq_step _ _ 54 108 rfl h54]; decide
  refine ⟨h108, ?_, ?_⟩
  · rw [h54]; decide
  · rw [h36]; decide

private lemma cand_109 : 109 ∈ Cands 2 := by
  have hq : Nat.Prime 109 := by norm_num
  have : Fact (Nat.Prime 109) := ⟨hq⟩
  refine ⟨hq, by norm_num, ?_⟩
  set d := orderOf (10 : ZMod 109)
  have hd1 : (10 : ZMod 109) ^ d = 1 := pow_orderOf_eq_one _
  obtain ⟨h108, h54, h36⟩ := p109_all
  have hdvd : d ∣ 108 := orderOf_dvd_of_pow_eq_one h108
  have hnd54 : ¬ d ∣ 54 := fun h => h54 (pow_eq_one_of_dvd hd1 h)
  have hnd36 : ¬ d ∣ 36 := fun h => h36 (pow_eq_one_of_dvd hd1 h)
  obtain ⟨k, hk⟩ := hdvd
  by_contra hne
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · omega
    · exact hpos
  have hk_gt1 : 1 < k := by
    by_contra hle1
    have hk1 : k = 1 := by omega
    rw [hk1, mul_one] at hk
    exact hne hk.symm
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpk : p ∣ k := Nat.minFac_dvd k
  have hp108 : p ∣ 4 * 27 := by
    have : p ∣ 108 := dvd_trans hpk ⟨d, by rw [hk, mul_comm]⟩
    simpa using this
  rcases hp.dvd_mul.mp hp108 with hp4 | hp27
  · have hp2 : p = 2 := by
      have hle4 := Nat.le_of_dvd (by decide) hp4
      have hge2 := hp.two_le
      rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with h | h | h
      · exact h
      · exfalso; rw [h] at hp4; omega
      · exfalso; rw [h] at hp; norm_num at hp
    rw [hp2] at hpk
    obtain ⟨m, hm⟩ := hpk
    have hmul : 108 = 2 * (d * m) := by rw [hk, hm]; ring
    exact hnd54 ⟨m, by omega⟩
  · have hp3 : p = 3 := by
      have : p ∣ 3 ^ 3 := by simpa using hp27
      have hp_dvd3 : p ∣ 3 := hp.dvd_of_dvd_pow this
      exact (Nat.dvd_prime Nat.prime_three).mp hp_dvd3 |>.resolve_left hp.ne_one
    rw [hp3] at hpk
    obtain ⟨m, hm⟩ := hpk
    have hmul : 108 = 3 * (d * m) := by rw [hk, hm]; ring
    exact hnd36 ⟨m, by omega⟩

private lemma p1019_509 : (10 : ZMod 1019) ^ 509 ≠ 1 := by
  have a1 : (10 : ZMod 1019) ^ 2 = 100 := by decide
  have a2 : (10 : ZMod 1019) ^ 4 = 829 := by rw [sq_step _ _ 2 4 rfl a1]; decide
  have a3 : (10 : ZMod 1019) ^ 8 = 435 := by rw [sq_step _ _ 4 8 rfl a2]; decide
  have a4 : (10 : ZMod 1019) ^ 16 = 710 := by rw [sq_step _ _ 8 16 rfl a3]; decide
  have a5 : (10 : ZMod 1019) ^ 32 = 714 := by rw [sq_step _ _ 16 32 rfl a4]; decide
  have a6 : (10 : ZMod 1019) ^ 64 = 296 := by rw [sq_step _ _ 32 64 rfl a5]; decide
  have a7 : (10 : ZMod 1019) ^ 128 = 1001 := by rw [sq_step _ _ 64 128 rfl a6]; decide
  have a8 : (10 : ZMod 1019) ^ 256 = 324 := by rw [sq_step _ _ 128 256 rfl a7]; decide
  have h509 : (10 : ZMod 1019) ^ 509 =
      (10 : ZMod 1019) ^ 256 * (10 : ZMod 1019) ^ 128 * (10 : ZMod 1019) ^ 64 *
      (10 : ZMod 1019) ^ 32 * (10 : ZMod 1019) ^ 16 * (10 : ZMod 1019) ^ 8 *
      (10 : ZMod 1019) ^ 4 * (10 : ZMod 1019) ^ 1 := by
    rw [show (509 : ℕ) = 256 + 128 + 64 + 32 + 16 + 8 + 4 + 1 from rfl]
    simp only [pow_add]
  rw [h509, pow_one, a8, a7, a6, a5, a4, a3, a2]
  decide

private lemma cand_1019 : 1019 ∈ Cands 3 :=
  ⟨by norm_num, by norm_num,
    order_eq_of_safe_prime (r := 509) (by norm_num) (by norm_num) (by omega)
      (by omega) (by decide) (by decide) p1019_509⟩

private lemma p10007_5003 : (10 : ZMod 10007) ^ 5003 ≠ 1 := by
  have a1 : (10 : ZMod 10007) ^ 2 = 100 := by decide
  have a2 : (10 : ZMod 10007) ^ 4 = 10000 := by rw [sq_step _ _ 2 4 rfl a1]; decide
  have a3 : (10 : ZMod 10007) ^ 8 = 49 := by rw [sq_step _ _ 4 8 rfl a2]; decide
  have a4 : (10 : ZMod 10007) ^ 16 = 2401 := by rw [sq_step _ _ 8 16 rfl a3]; decide
  have a5 : (10 : ZMod 10007) ^ 32 = 769 := by rw [sq_step _ _ 16 32 rfl a4]; decide
  have a6 : (10 : ZMod 10007) ^ 64 = 948 := by rw [sq_step _ _ 32 64 rfl a5]; decide
  have a7 : (10 : ZMod 10007) ^ 128 = 8081 := by rw [sq_step _ _ 64 128 rfl a6]; decide
  have a8 : (10 : ZMod 10007) ^ 256 = 6886 := by rw [sq_step _ _ 128 256 rfl a7]; decide
  have a9 : (10 : ZMod 10007) ^ 512 = 3830 := by rw [sq_step _ _ 256 512 rfl a8]; decide
  have a10 : (10 : ZMod 10007) ^ 1024 = 8645 := by rw [sq_step _ _ 512 1024 rfl a9]; decide
  have a11 : (10 : ZMod 10007) ^ 2048 = 3749 := by rw [sq_step _ _ 1024 2048 rfl a10]; decide
  have a12 : (10 : ZMod 10007) ^ 4096 = 5173 := by rw [sq_step _ _ 2048 4096 rfl a11]; decide
  have h5003 : (10 : ZMod 10007) ^ 5003 =
      (10 : ZMod 10007) ^ 4096 * (10 : ZMod 10007) ^ 512 * (10 : ZMod 10007) ^ 256 *
      (10 : ZMod 10007) ^ 128 * (10 : ZMod 10007) ^ 8 * (10 : ZMod 10007) ^ 2 *
      (10 : ZMod 10007) ^ 1 := by
    rw [show (5003 : ℕ) = 4096 + 512 + 256 + 128 + 8 + 2 + 1 from rfl]
    simp only [pow_add]
  rw [h5003, pow_one, a12, a9, a8, a7, a3, a1]
  decide

private lemma cand_10007 : 10007 ∈ Cands 4 :=
  ⟨by norm_num, by norm_num,
    order_eq_of_safe_prime (r := 5003) (by norm_num) (by norm_num) (by omega)
      (by omega) (by decide) (by decide) p10007_5003⟩

theorem OMA.solution : OMA.R_oeis_a205989_R1_H2_R1.H1 := by
  intro n p hn1 hle4 hp k hk hlt hcov
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl
  · have hp17 : p ≤ 17 := hp.2 cand_17
    rcases (by omega : k = 15 ∨ k = 16) with rfl | rfl
    · obtain ⟨i, hi⟩ := hcov 9 (by omega)
      rcases i with _ | i
      · norm_num at hi
      · have h5 : 5 ∣ 10 ^ (i + 1) % 15 := by
          have hd : 5 ∣ 10 ^ (i + 1) := dvd_pow (by decide : 5 ∣ 10) (by omega)
          obtain ⟨c, hc⟩ := hd
          omega
        have hlt15 : 10 ^ (i + 1) % 15 < 15 := Nat.mod_lt _ (by decide)
        omega
    · obtain ⟨i, hi⟩ := hcov 9 (by omega)
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with
        rfl | rfl | rfl | rfl | hi4
      · norm_num at hi
      · norm_num at hi
      · norm_num at hi
      · norm_num at hi
      · have h16 : 16 ∣ 10 ^ i := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi4
          rw [pow_add]
          exact dvd_mul_of_dvd_left (by norm_num : 16 ∣ 10 ^ 4) _
        rw [Nat.mod_eq_zero_of_dvd h16] at hi
        norm_num at hi
  · have hp109 : p ≤ 109 := hp.2 cand_109
    omega
  · have hp1019 : p ≤ 1019 := hp.2 cand_1019
    omega
  · have hp10007 : p ≤ 10007 := hp.2 cand_10007
    omega
