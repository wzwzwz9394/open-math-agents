import OMAReductions.R_oeis_a221903_R1_H1_R1
import Mathlib

private lemma sq_mod2 {e m r : ℕ} (h : (2 : ℕ) ^ e % m = r) :
    (2 : ℕ) ^ (2 * e) % m = (r * r) % m := by
  rw [mul_comm 2 e, pow_mul, Nat.pow_mod, h, sq]

private lemma mul2_mod {e m r : ℕ} (h : (2 : ℕ) ^ e % m = r) :
    (2 : ℕ) ^ (e + 1) % m = (r * (2 % m)) % m := by
  rw [pow_succ, Nat.mul_mod, h]

private lemma not_prime_mersenne {e q : ℕ} (hmod : (2 : ℕ) ^ e % q = 1)
    (hq1 : 1 < q) (hgt : q + 1 < (2 : ℕ) ^ e) : ¬ ((2 : ℕ) ^ e - 1).Prime := by
  intro hp
  have hdiv : (2 : ℕ) ^ e = q * ((2 : ℕ) ^ e / q) + 1 := by
    have h := Nat.div_add_mod ((2 : ℕ) ^ e) q
    omega
  have hdvd : q ∣ (2 : ℕ) ^ e - 1 := ⟨(2 : ℕ) ^ e / q, by omega⟩
  have heq : (2 : ℕ) ^ e - 1 = q := (hp.dvd_iff_eq (by omega)).mp hdvd
  omega


private lemma mod_163 : (2 : ℕ) ^ 163 % 150287 = 1 := by
  have e0 : (2 : ℕ) ^ 0 % 150287 = 1 := by norm_num
  have e1 : (2 : ℕ) ^ 1 % 150287 = 2 := by rw [show (1 : ℕ) = 0 + 1 by norm_num, mul2_mod e0]; try norm_num
  have e2 : (2 : ℕ) ^ 2 % 150287 = 4 := by rw [show (2 : ℕ) = 2 * 1 by norm_num, sq_mod2 e1]; try norm_num
  have e3 : (2 : ℕ) ^ 4 % 150287 = 16 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, sq_mod2 e2]; try norm_num
  have e4 : (2 : ℕ) ^ 5 % 150287 = 32 := by rw [show (5 : ℕ) = 4 + 1 by norm_num, mul2_mod e3]; try norm_num
  have e5 : (2 : ℕ) ^ 10 % 150287 = 1024 := by rw [show (10 : ℕ) = 2 * 5 by norm_num, sq_mod2 e4]; try norm_num
  have e6 : (2 : ℕ) ^ 20 % 150287 = 146854 := by rw [show (20 : ℕ) = 2 * 10 by norm_num, sq_mod2 e5]; try norm_num
  have e7 : (2 : ℕ) ^ 40 % 150287 = 63103 := by rw [show (40 : ℕ) = 2 * 20 by norm_num, sq_mod2 e6]; try norm_num
  have e8 : (2 : ℕ) ^ 80 % 150287 = 134544 := by rw [show (80 : ℕ) = 2 * 40 by norm_num, sq_mod2 e7]; try norm_num
  have e9 : (2 : ℕ) ^ 81 % 150287 = 118801 := by rw [show (81 : ℕ) = 80 + 1 by norm_num, mul2_mod e8]; try norm_num
  have e10 : (2 : ℕ) ^ 162 % 150287 = 75144 := by rw [show (162 : ℕ) = 2 * 81 by norm_num, sq_mod2 e9]; try norm_num
  have e11 : (2 : ℕ) ^ 163 % 150287 = 1 := by rw [show (163 : ℕ) = 162 + 1 by norm_num, mul2_mod e10]; try norm_num
  exact e11

private lemma mod_811 : (2 : ℕ) ^ 811 % 326023 = 1 := by
  have e0 : (2 : ℕ) ^ 0 % 326023 = 1 := by norm_num
  have e1 : (2 : ℕ) ^ 1 % 326023 = 2 := by rw [show (1 : ℕ) = 0 + 1 by norm_num, mul2_mod e0]; try norm_num
  have e2 : (2 : ℕ) ^ 2 % 326023 = 4 := by rw [show (2 : ℕ) = 2 * 1 by norm_num, sq_mod2 e1]; try norm_num
  have e3 : (2 : ℕ) ^ 3 % 326023 = 8 := by rw [show (3 : ℕ) = 2 + 1 by norm_num, mul2_mod e2]; try norm_num
  have e4 : (2 : ℕ) ^ 6 % 326023 = 64 := by rw [show (6 : ℕ) = 2 * 3 by norm_num, sq_mod2 e3]; try norm_num
  have e5 : (2 : ℕ) ^ 12 % 326023 = 4096 := by rw [show (12 : ℕ) = 2 * 6 by norm_num, sq_mod2 e4]; try norm_num
  have e6 : (2 : ℕ) ^ 24 % 326023 = 150043 := by rw [show (24 : ℕ) = 2 * 12 by norm_num, sq_mod2 e5]; try norm_num
  have e7 : (2 : ℕ) ^ 25 % 326023 = 300086 := by rw [show (25 : ℕ) = 24 + 1 by norm_num, mul2_mod e6]; try norm_num
  have e8 : (2 : ℕ) ^ 50 % 326023 = 142520 := by rw [show (50 : ℕ) = 2 * 25 by norm_num, sq_mod2 e7]; try norm_num
  have e9 : (2 : ℕ) ^ 100 % 326023 = 65454 := by rw [show (100 : ℕ) = 2 * 50 by norm_num, sq_mod2 e8]; try norm_num
  have e10 : (2 : ℕ) ^ 101 % 326023 = 130908 := by rw [show (101 : ℕ) = 100 + 1 by norm_num, mul2_mod e9]; try norm_num
  have e11 : (2 : ℕ) ^ 202 % 326023 = 157515 := by rw [show (202 : ℕ) = 2 * 101 by norm_num, sq_mod2 e10]; try norm_num
  have e12 : (2 : ℕ) ^ 404 % 326023 = 298902 := by rw [show (404 : ℕ) = 2 * 202 by norm_num, sq_mod2 e11]; try norm_num
  have e13 : (2 : ℕ) ^ 405 % 326023 = 271781 := by rw [show (405 : ℕ) = 404 + 1 by norm_num, mul2_mod e12]; try norm_num
  have e14 : (2 : ℕ) ^ 810 % 326023 = 163012 := by rw [show (810 : ℕ) = 2 * 405 by norm_num, sq_mod2 e13]; try norm_num
  have e15 : (2 : ℕ) ^ 811 % 326023 = 1 := by rw [show (811 : ℕ) = 810 + 1 by norm_num, mul2_mod e14]; try norm_num
  exact e15

private lemma mod_1423 : (2 : ℕ) ^ 1423 % 1699063 = 1 := by
  have e0 : (2 : ℕ) ^ 0 % 1699063 = 1 := by norm_num
  have e1 : (2 : ℕ) ^ 1 % 1699063 = 2 := by rw [show (1 : ℕ) = 0 + 1 by norm_num, mul2_mod e0]; try norm_num
  have e2 : (2 : ℕ) ^ 2 % 1699063 = 4 := by rw [show (2 : ℕ) = 2 * 1 by norm_num, sq_mod2 e1]; try norm_num
  have e3 : (2 : ℕ) ^ 4 % 1699063 = 16 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, sq_mod2 e2]; try norm_num
  have e4 : (2 : ℕ) ^ 5 % 1699063 = 32 := by rw [show (5 : ℕ) = 4 + 1 by norm_num, mul2_mod e3]; try norm_num
  have e5 : (2 : ℕ) ^ 10 % 1699063 = 1024 := by rw [show (10 : ℕ) = 2 * 5 by norm_num, sq_mod2 e4]; try norm_num
  have e6 : (2 : ℕ) ^ 11 % 1699063 = 2048 := by rw [show (11 : ℕ) = 10 + 1 by norm_num, mul2_mod e5]; try norm_num
  have e7 : (2 : ℕ) ^ 22 % 1699063 = 796178 := by rw [show (22 : ℕ) = 2 * 11 by norm_num, sq_mod2 e6]; try norm_num
  have e8 : (2 : ℕ) ^ 44 % 1699063 = 1090203 := by rw [show (44 : ℕ) = 2 * 22 by norm_num, sq_mod2 e7]; try norm_num
  have e9 : (2 : ℕ) ^ 88 % 1699063 = 438945 := by rw [show (88 : ℕ) = 2 * 44 by norm_num, sq_mod2 e8]; try norm_num
  have e10 : (2 : ℕ) ^ 176 % 1699063 = 667888 := by rw [show (176 : ℕ) = 2 * 88 by norm_num, sq_mod2 e9]; try norm_num
  have e11 : (2 : ℕ) ^ 177 % 1699063 = 1335776 := by rw [show (177 : ℕ) = 176 + 1 by norm_num, mul2_mod e10]; try norm_num
  have e12 : (2 : ℕ) ^ 354 % 1699063 = 1026781 := by rw [show (354 : ℕ) = 2 * 177 by norm_num, sq_mod2 e11]; try norm_num
  have e13 : (2 : ℕ) ^ 355 % 1699063 = 354499 := by rw [show (355 : ℕ) = 354 + 1 by norm_num, mul2_mod e12]; try norm_num
  have e14 : (2 : ℕ) ^ 710 % 1699063 = 45269 := by rw [show (710 : ℕ) = 2 * 355 by norm_num, sq_mod2 e13]; try norm_num
  have e15 : (2 : ℕ) ^ 711 % 1699063 = 90538 := by rw [show (711 : ℕ) = 710 + 1 by norm_num, mul2_mod e14]; try norm_num
  have e16 : (2 : ℕ) ^ 1422 % 1699063 = 849532 := by rw [show (1422 : ℕ) = 2 * 711 by norm_num, sq_mod2 e15]; try norm_num
  have e17 : (2 : ℕ) ^ 1423 % 1699063 = 1 := by rw [show (1423 : ℕ) = 1422 + 1 by norm_num, mul2_mod e16]; try norm_num
  exact e17

theorem OMA.solution : OMA.R_oeis_a221903_R1_H1_R1.H1 := by
  intro n hn1 hn19 hp hmod
  interval_cases n
  · unfold OMA.S_oeis_a221903.f at hmod; omega
  · unfold OMA.S_oeis_a221903.f at hmod; omega
  · rw [show OMA.S_oeis_a221903.f 3 = 163 by rfl]; exact not_prime_mersenne mod_163 (by decide) (lt_of_lt_of_le (by decide : 150288 < 2 ^ 20) (Nat.pow_le_pow_right (by decide) (by decide)))
  · unfold OMA.S_oeis_a221903.f at hmod; omega
  · unfold OMA.S_oeis_a221903.f at hmod; omega
  · unfold OMA.S_oeis_a221903.f at hp; exact absurd hp (by norm_num)
  · unfold OMA.S_oeis_a221903.f at hmod; omega
  · unfold OMA.S_oeis_a221903.f at hmod; omega
  · unfold OMA.S_oeis_a221903.f at hp; exact absurd hp (by norm_num)
  · unfold OMA.S_oeis_a221903.f at hmod; omega
  · unfold OMA.S_oeis_a221903.f at hmod; omega
  · rw [show OMA.S_oeis_a221903.f 12 = 811 by rfl]; exact not_prime_mersenne mod_811 (by decide) (lt_of_lt_of_le (by decide : 326024 < 2 ^ 20) (Nat.pow_le_pow_right (by decide) (by decide)))
  · unfold OMA.S_oeis_a221903.f at hmod; omega
  · unfold OMA.S_oeis_a221903.f at hmod; omega
  · unfold OMA.S_oeis_a221903.f at hp; exact absurd hp (by norm_num)
  · unfold OMA.S_oeis_a221903.f at hmod; omega
  · unfold OMA.S_oeis_a221903.f at hmod; omega
  · rw [show OMA.S_oeis_a221903.f 18 = 1423 by rfl]; exact not_prime_mersenne mod_1423 (by decide) (lt_of_lt_of_le (by decide : 1699064 < 2 ^ 22) (Nat.pow_le_pow_right (by decide) (by decide)))
  · unfold OMA.S_oeis_a221903.f at hmod; omega
