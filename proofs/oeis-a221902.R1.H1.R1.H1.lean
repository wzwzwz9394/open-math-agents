import OMAReductions.R_oeis_a221902_R1_H1_R1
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


private lemma mod_103 : (2 : ℕ) ^ 103 % 2550183799 = 1 := by
  have e0 : (2 : ℕ) ^ 0 % 2550183799 = 1 := by norm_num
  have e1 : (2 : ℕ) ^ 1 % 2550183799 = 2 := by rw [show (1 : ℕ) = 0 + 1 by norm_num, mul2_mod e0]; try norm_num
  have e2 : (2 : ℕ) ^ 2 % 2550183799 = 4 := by rw [show (2 : ℕ) = 2 * 1 by norm_num, sq_mod2 e1]; try norm_num
  have e3 : (2 : ℕ) ^ 3 % 2550183799 = 8 := by rw [show (3 : ℕ) = 2 + 1 by norm_num, mul2_mod e2]; try norm_num
  have e4 : (2 : ℕ) ^ 6 % 2550183799 = 64 := by rw [show (6 : ℕ) = 2 * 3 by norm_num, sq_mod2 e3]; try norm_num
  have e5 : (2 : ℕ) ^ 12 % 2550183799 = 4096 := by rw [show (12 : ℕ) = 2 * 6 by norm_num, sq_mod2 e4]; try norm_num
  have e6 : (2 : ℕ) ^ 24 % 2550183799 = 16777216 := by rw [show (24 : ℕ) = 2 * 12 by norm_num, sq_mod2 e5]; try norm_num
  have e7 : (2 : ℕ) ^ 25 % 2550183799 = 33554432 := by rw [show (25 : ℕ) = 24 + 1 by norm_num, mul2_mod e6]; try norm_num
  have e8 : (2 : ℕ) ^ 50 % 2550183799 = 1410135521 := by rw [show (50 : ℕ) = 2 * 25 by norm_num, sq_mod2 e7]; try norm_num
  have e9 : (2 : ℕ) ^ 51 % 2550183799 = 270087243 := by rw [show (51 : ℕ) = 50 + 1 by norm_num, mul2_mod e8]; try norm_num
  have e10 : (2 : ℕ) ^ 102 % 2550183799 = 1275091900 := by rw [show (102 : ℕ) = 2 * 51 by norm_num, sq_mod2 e9]; try norm_num
  have e11 : (2 : ℕ) ^ 103 % 2550183799 = 1 := by rw [show (103 : ℕ) = 102 + 1 by norm_num, mul2_mod e10]; try norm_num
  exact e11

private lemma mod_211 : (2 : ℕ) ^ 211 % 15193 = 1 := by
  have e0 : (2 : ℕ) ^ 0 % 15193 = 1 := by norm_num
  have e1 : (2 : ℕ) ^ 1 % 15193 = 2 := by rw [show (1 : ℕ) = 0 + 1 by norm_num, mul2_mod e0]; try norm_num
  have e2 : (2 : ℕ) ^ 2 % 15193 = 4 := by rw [show (2 : ℕ) = 2 * 1 by norm_num, sq_mod2 e1]; try norm_num
  have e3 : (2 : ℕ) ^ 3 % 15193 = 8 := by rw [show (3 : ℕ) = 2 + 1 by norm_num, mul2_mod e2]; try norm_num
  have e4 : (2 : ℕ) ^ 6 % 15193 = 64 := by rw [show (6 : ℕ) = 2 * 3 by norm_num, sq_mod2 e3]; try norm_num
  have e5 : (2 : ℕ) ^ 12 % 15193 = 4096 := by rw [show (12 : ℕ) = 2 * 6 by norm_num, sq_mod2 e4]; try norm_num
  have e6 : (2 : ℕ) ^ 13 % 15193 = 8192 := by rw [show (13 : ℕ) = 12 + 1 by norm_num, mul2_mod e5]; try norm_num
  have e7 : (2 : ℕ) ^ 26 % 15193 = 1383 := by rw [show (26 : ℕ) = 2 * 13 by norm_num, sq_mod2 e6]; try norm_num
  have e8 : (2 : ℕ) ^ 52 % 15193 = 13564 := by rw [show (52 : ℕ) = 2 * 26 by norm_num, sq_mod2 e7]; try norm_num
  have e9 : (2 : ℕ) ^ 104 % 15193 = 10059 := by rw [show (104 : ℕ) = 2 * 52 by norm_num, sq_mod2 e8]; try norm_num
  have e10 : (2 : ℕ) ^ 105 % 15193 = 4925 := by rw [show (105 : ℕ) = 104 + 1 by norm_num, mul2_mod e9]; try norm_num
  have e11 : (2 : ℕ) ^ 210 % 15193 = 7597 := by rw [show (210 : ℕ) = 2 * 105 by norm_num, sq_mod2 e10]; try norm_num
  have e12 : (2 : ℕ) ^ 211 % 15193 = 1 := by rw [show (211 : ℕ) = 210 + 1 by norm_num, mul2_mod e11]; try norm_num
  exact e12

theorem OMA.solution : OMA.R_oeis_a221902_R1_H1_R1.H1 := by
  intro n hn1 hn16 hp hne hmod
  interval_cases n
  · unfold OMA.S_oeis_a221902.f at hmod; omega
  · exact absurd (by decide) hne
  · unfold OMA.S_oeis_a221902.f at hmod; omega
  · unfold OMA.S_oeis_a221902.f at hmod; omega
  · rw [show OMA.S_oeis_a221902.f 5 = 103 by rfl]; exact not_prime_mersenne mod_103 (by decide) (lt_of_lt_of_le (by decide : 2550183800 < 2 ^ 35) (Nat.pow_le_pow_right (by decide) (by decide)))
  · unfold OMA.S_oeis_a221902.f at hmod; omega
  · unfold OMA.S_oeis_a221902.f at hmod; omega
  · rw [show OMA.S_oeis_a221902.f 8 = 211 by rfl]; exact not_prime_mersenne mod_211 (by decide) (lt_of_lt_of_le (by decide : 15194 < 2 ^ 15) (Nat.pow_le_pow_right (by decide) (by decide)))
  · unfold OMA.S_oeis_a221902.f at hmod; omega
  · unfold OMA.S_oeis_a221902.f at hmod; omega
  · unfold OMA.S_oeis_a221902.f at hp; exact absurd hp (by norm_num)
  · unfold OMA.S_oeis_a221902.f at hmod; omega
  · unfold OMA.S_oeis_a221902.f at hmod; omega
  · unfold OMA.S_oeis_a221902.f at hp; exact absurd hp (by norm_num)
  · unfold OMA.S_oeis_a221902.f at hmod; omega
  · unfold OMA.S_oeis_a221902.f at hmod; omega
