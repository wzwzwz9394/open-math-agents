-- Source: https://oeis.org/A376337
-- Credit: Sudharsan Rajendiran
import OMAReductions.R_oeis_a376337_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

namespace OeisA376337D5

open Finset

private lemma dvd_add_one_pow_odd (a k : ℕ) : a + 1 ∣ a ^ (2 * k + 1) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    refine ⟨a ^ 2 * m - a + 1, ?_⟩
    have hpow : a ^ (2 * (k + 1) + 1) = a ^ 2 * a ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, pow_add]
    have h1 : (a + 1) * (a ^ 2 * m) = a ^ 2 * (a ^ (2 * k + 1) + 1) := by
      rw [hm]; ring
    have hge : a ≤ a ^ 2 * m := by
      by_cases ha : a = 0
      · subst ha; simp
      · have hm1 : 1 ≤ m := by
          by_contra hm0
          have : m = 0 := by omega
          rw [this, mul_zero] at hm
          omega
        calc a ≤ a * a := Nat.le_mul_self a
          _ = a ^ 2 := (sq a).symm
          _ ≤ a ^ 2 * m := Nat.le_mul_of_pos_right _ hm1
    zify [hge]
    have h1Z : ((a : ℤ) + 1) * ((a : ℤ) ^ 2 * (m : ℤ)) =
        (a : ℤ) ^ 2 * ((a : ℤ) ^ (2 * k + 1) + 1) := by exact_mod_cast h1
    have hpowZ : (a : ℤ) ^ (2 * (k + 1) + 1) = (a : ℤ) ^ 2 * (a : ℤ) ^ (2 * k + 1) := by
      exact_mod_cast hpow
    rw [hpowZ]
    linarith

private lemma prime_769 : Nat.Prime 769 := by norm_num
private lemma prime_617 : Nat.Prime 617 := by norm_num

private def powMod (a : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m => (powMod a e m * a) % m

private lemma powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e with
  | zero => simp [powMod]
  | succ e ih => simp only [powMod, ih, pow_succ, Nat.mod_mul_mod]

private lemma pow_two_pow_mod (a m : ℕ) : ∀ k, a ^ (2 ^ k) % m = (Nat.iterate (fun x => x * x % m) k (a % m)) % m
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_mul, Nat.pow_mod, pow_two_pow_mod a m k, Function.iterate_succ_apply',
      sq, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_mod]

private lemma per_43 : 43 ^ 1024 % 4096 = 1 := by
  have h := pow_two_pow_mod 43 4096 10
  simpa only [show 2 ^ 10 = 1024 by decide] using h.trans (by decide)

private lemma per_139 : 139 ^ 1024 % 4096 = 1 := by
  have h := pow_two_pow_mod 139 4096 10
  simpa only [show 2 ^ 10 = 1024 by decide] using h.trans (by decide)

private lemma per_283 : 283 ^ 1024 % 4096 = 1 := by
  have h := pow_two_pow_mod 283 4096 10
  simpa only [show 2 ^ 10 = 1024 by decide] using h.trans (by decide)

private lemma pow_mod_4096_period (p : ℕ) (hper : p ^ 1024 % 4096 = 1) (b : ℕ) :
    p ^ (2 * b + 1) % 4096 = p ^ (2 * (b % 512) + 1) % 4096 := by
  have hb : 2 * b + 1 = 1024 * (b / 512) + (2 * (b % 512) + 1) := by omega
  rw [hb, pow_add, Nat.mul_mod, pow_mul, Nat.pow_mod, hper, one_pow, Nat.one_mod, one_mul,
    Nat.mod_mod]

private lemma check_283 :
    (List.range 512).all (fun r => r % 2 != 1 || (powMod 283 (2 * r + 1) 4096 * 141 + 1) % 4096 != 0) = true := by
  decide +kernel

private lemma check_43 :
    (List.range 512).all (fun r => r % 2 != 1 || (powMod 43 (2 * r + 1) 4096 * 21 + 1) % 4096 != 0 || r == 7) = true := by
  decide +kernel

private lemma check_139 :
    (List.range 512).all (fun r => r % 2 != 1 || (powMod 139 (2 * r + 1) 4096 * 69 + 1) % 4096 != 0 || r == 473) = true := by
  decide +kernel

private lemma p_cases (p : ℕ) (hp300 : p ≤ 300) (hp : p.Prime) (hmod : p % 48 = 43) :
    p = 43 ∨ p = 139 ∨ p = 283 := by
  have hlist : p = 43 ∨ p = 91 ∨ p = 139 ∨ p = 187 ∨ p = 235 ∨ p = 283 := by omega
  rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd hp (by norm_num)
  · exact Or.inr (Or.inl rfl)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact Or.inr (Or.inr rfl)

private lemma mod7_139_odd (b : ℕ) : (139 ^ (2 * b + 1) * 138 + 2) % 7 = 4 := by
  have h2 : 139 ^ 2 % 7 = 1 := by decide
  have hodd : 139 ^ (2 * b + 1) % 7 = 6 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h2, one_pow]
    decide
  rw [Nat.add_mod, Nat.mul_mod, hodd]

end OeisA376337D5

theorem OMA.solution : OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p b hp300 hp hmod48 hb2 h4 h3 h8192 _ heq
  have hbodd : b % 2 = 1 := by omega
  have hrlt : b % 512 < 512 := Nat.mod_lt b (by decide)
  have hrodd : (b % 512) % 2 = 1 := by omega
  have hmem : b % 512 ∈ List.range 512 := List.mem_range.mpr hrlt
  rcases OeisA376337D5.p_cases p hp300 hp hmod48 with rfl | rfl | rfl
  · -- p = 43
    have hper : 43 ^ 1024 % 4096 = 1 := OeisA376337D5.per_43
    have h4096 : 4096 ∣ 43 ^ (2 * b + 1) * 21 + 1 := by
      rcases h8192 with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hrem0 : (OeisA376337D5.powMod 43 (2 * (b % 512) + 1) 4096 * 21 + 1) % 4096 = 0 := by
      have h0 : (43 ^ (2 * b + 1) * 21 + 1) % 4096 = 0 := Nat.mod_eq_zero_of_dvd h4096
      rw [OeisA376337D5.powMod_eq, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
      rw [Nat.add_mod, Nat.mul_mod, OeisA376337D5.pow_mod_4096_period 43 hper b,
        ← Nat.mul_mod, ← Nat.add_mod] at h0
      exact h0
    have hchk := (List.all_eq_true.mp OeisA376337D5.check_43) (b % 512) hmem
    simp only [hrodd, hrem0, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hchk
    have hexp : 2 * b + 2 = 16 * (2 * (32 * (b / 512)) + 1) := by omega
    have hdvd16 : 43 ^ 16 + 1 ∣ 43 ^ (2 * b + 2) + 1 := by
      rw [hexp, pow_mul]
      exact OeisA376337D5.dvd_add_one_pow_odd (43 ^ 16) (32 * (b / 512))
    have hdvd769 : 769 ∣ 43 ^ (2 * b + 2) + 1 :=
      (show 769 ∣ 43 ^ 16 + 1 by decide +kernel).trans hdvd16
    have hmem769 : 769 ∈ (43 ^ (2 * b + 2) + 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨OeisA376337D5.prime_769, hdvd769, by positivity⟩
    have h3rhs : 3 ∣ 2 * ∏ q ∈ (43 ^ (2 * b + 2) + 1).primeFactors, (q - 1) :=
      dvd_mul_of_dvd_right ((show 3 ∣ 769 - 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun q => q - 1) hmem769)) 2
    rw [← heq] at h3rhs
    have h3lhs : (43 ^ (2 * b + 1) * (43 - 1) + 2) % 3 = 2 := by
      rw [show 43 ^ (2 * b + 1) * (43 - 1) + 2 = 3 * (43 ^ (2 * b + 1) * 14) + 2 by ring,
        Nat.mul_add_mod]
    have h0 := Nat.mod_eq_zero_of_dvd h3rhs
    exact absurd (h3lhs.symm.trans h0) (by decide)
  · -- p = 139
    have hper : 139 ^ 1024 % 4096 = 1 := OeisA376337D5.per_139
    have h4096 : 4096 ∣ 139 ^ (2 * b + 1) * 69 + 1 := by
      rcases h8192 with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hrem0 : (OeisA376337D5.powMod 139 (2 * (b % 512) + 1) 4096 * 69 + 1) % 4096 = 0 := by
      have h0 : (139 ^ (2 * b + 1) * 69 + 1) % 4096 = 0 := Nat.mod_eq_zero_of_dvd h4096
      rw [OeisA376337D5.powMod_eq, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
      rw [Nat.add_mod, Nat.mul_mod, OeisA376337D5.pow_mod_4096_period 139 hper b,
        ← Nat.mul_mod, ← Nat.add_mod] at h0
      exact h0
    have hchk := (List.all_eq_true.mp OeisA376337D5.check_139) (b % 512) hmem
    simp only [hrodd, hrem0, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hchk
    have hexp : 2 * b + 2 = 4 * (2 * (128 * (b / 512) + 118) + 1) := by omega
    have hdvd4 : 139 ^ 4 + 1 ∣ 139 ^ (2 * b + 2) + 1 := by
      rw [hexp, pow_mul]
      exact OeisA376337D5.dvd_add_one_pow_odd (139 ^ 4) (128 * (b / 512) + 118)
    have hdvd617 : 617 ∣ 139 ^ (2 * b + 2) + 1 :=
      (show 617 ∣ 139 ^ 4 + 1 by decide +kernel).trans hdvd4
    have hmem617 : 617 ∈ (139 ^ (2 * b + 2) + 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨OeisA376337D5.prime_617, hdvd617, by positivity⟩
    have h7rhs : 7 ∣ 2 * ∏ q ∈ (139 ^ (2 * b + 2) + 1).primeFactors, (q - 1) :=
      dvd_mul_of_dvd_right ((show 7 ∣ 617 - 1 by decide).trans
        (Finset.dvd_prod_of_mem (fun q => q - 1) hmem617)) 2
    rw [← heq] at h7rhs
    have h7lhs := OeisA376337D5.mod7_139_odd b
    have h0 : (139 ^ (2 * b + 1) * 138 + 2) % 7 = 0 := Nat.mod_eq_zero_of_dvd h7rhs
    exact absurd (h7lhs.symm.trans h0) (by decide)
  · -- p = 283
    have hper : 283 ^ 1024 % 4096 = 1 := OeisA376337D5.per_283
    have h4096 : 4096 ∣ 283 ^ (2 * b + 1) * 141 + 1 := by
      rcases h8192 with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hrem0 : (OeisA376337D5.powMod 283 (2 * (b % 512) + 1) 4096 * 141 + 1) % 4096 = 0 := by
      have h0 : (283 ^ (2 * b + 1) * 141 + 1) % 4096 = 0 := Nat.mod_eq_zero_of_dvd h4096
      rw [OeisA376337D5.powMod_eq, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
      rw [Nat.add_mod, Nat.mul_mod, OeisA376337D5.pow_mod_4096_period 283 hper b,
        ← Nat.mul_mod, ← Nat.add_mod] at h0
      exact h0
    have hchk := (List.all_eq_true.mp OeisA376337D5.check_283) (b % 512) hmem
    simp only [hrodd, hrem0, bne_self_eq_false, Bool.false_or] at hchk
    exact Bool.false_ne_true hchk
