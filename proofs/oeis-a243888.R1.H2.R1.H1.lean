import OMAReductions.R_oeis_a243888_R1_H2_R1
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


private lemma mod_71 : (2 : ℕ) ^ 71 % 228479 = 1 := by
  have e0 : (2 : ℕ) ^ 0 % 228479 = 1 := by norm_num
  have e1 : (2 : ℕ) ^ 1 % 228479 = 2 := by rw [show (1 : ℕ) = 0 + 1 by norm_num, mul2_mod e0]; try norm_num
  have e2 : (2 : ℕ) ^ 2 % 228479 = 4 := by rw [show (2 : ℕ) = 2 * 1 by norm_num, sq_mod2 e1]; try norm_num
  have e3 : (2 : ℕ) ^ 4 % 228479 = 16 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, sq_mod2 e2]; try norm_num
  have e4 : (2 : ℕ) ^ 8 % 228479 = 256 := by rw [show (8 : ℕ) = 2 * 4 by norm_num, sq_mod2 e3]; try norm_num
  have e5 : (2 : ℕ) ^ 16 % 228479 = 65536 := by rw [show (16 : ℕ) = 2 * 8 by norm_num, sq_mod2 e4]; try norm_num
  have e6 : (2 : ℕ) ^ 17 % 228479 = 131072 := by rw [show (17 : ℕ) = 16 + 1 by norm_num, mul2_mod e5]; try norm_num
  have e7 : (2 : ℕ) ^ 34 % 228479 = 76216 := by rw [show (34 : ℕ) = 2 * 17 by norm_num, sq_mod2 e6]; try norm_num
  have e8 : (2 : ℕ) ^ 35 % 228479 = 152432 := by rw [show (35 : ℕ) = 34 + 1 by norm_num, mul2_mod e7]; try norm_num
  have e9 : (2 : ℕ) ^ 70 % 228479 = 114240 := by rw [show (70 : ℕ) = 2 * 35 by norm_num, sq_mod2 e8]; try norm_num
  have e10 : (2 : ℕ) ^ 71 % 228479 = 1 := by rw [show (71 : ℕ) = 70 + 1 by norm_num, mul2_mod e9]; try norm_num
  exact e10

theorem OMA.solution : OMA.R_oeis_a243888_R1_H2_R1.H1 := by
  intro n hn1 hn7 hp hne hmod hnsg
  interval_cases n
  · unfold OMA.S_oeis_a243888.f at hmod; omega
  · rw [show OMA.S_oeis_a243888.f 2 = 71 by rfl]; exact not_prime_mersenne mod_71 (by decide) (lt_of_lt_of_le (by decide : 228480 < 2 ^ 20) (Nat.pow_le_pow_right (by decide) (by decide)))
  · exact absurd (by decide) hne
  · unfold OMA.S_oeis_a243888.f at hmod; omega
  · unfold OMA.S_oeis_a243888.f at hp hnsg; norm_num at hp hnsg
  · unfold OMA.S_oeis_a243888.f at hp hnsg; norm_num at hp hnsg
  · unfold OMA.S_oeis_a243888.f at hmod; omega
