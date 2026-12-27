import OMAReductions.R_oeis_a372707_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace A372707OddFamily

private theorem witness (p : ℕ) (hp : p.Prime) (hlarge : 16 < p) (h : p % 20 = 7) :
    ∃ x : ℕ, 1 ≤ x ∧ 2 ^ x % x = 3 * p + 32 := by
  have h4 : p % 4 = 3 := by
    rw [← Nat.mod_mod_of_dvd p (by decide : 4 ∣ 20), h]
  have h5 : p % 5 = 2 := by
    rw [← Nat.mod_mod_of_dvd p (by decide : 5 ∣ 20), h]
  have hbase : 2 ^ p ≡ 8 [MOD 5] := by
    have he : p = 3 + 4 * (p / 4) := by omega
    calc
      2 ^ p = 2 ^ 3 * (2 ^ 4) ^ (p / 4) := by conv_lhs => rw [he, pow_add, pow_mul]
      _ ≡ 8 [MOD 5] := by
        simpa using (((by decide : 2 ^ 4 ≡ 1 [MOD 5]).pow (p / 4)).mul_left 8)
  have hp5 : p ≡ 2 [MOD 5] := h5
  have hm : 2 ^ (5 * p) ≡ 3 * p + 32 [MOD 5] := calc
    2 ^ (5 * p) = (2 ^ 5) ^ p := pow_mul 2 5 p
    _ ≡ 2 ^ p [MOD 5] := (by decide : 2 ^ 5 ≡ 2 [MOD 5]).pow p
    _ ≡ 8 [MOD 5] := hbase
    _ ≡ 3 * 2 + 32 [MOD 5] := by decide
    _ ≡ 3 * p + 32 [MOD 5] := (hp5.symm.mul_left 3).add_right 32
  have hcop := (Nat.coprime_primes (by decide : Nat.Prime 5) hp).2 (by omega)
  refine ⟨5 * p, by omega, OMA.R_oeis_a372707_R1.core 5 p _ hp hcop hm ?_ (by omega)⟩
  change 32 % p = (3 * p + 32) % p
  simp [Nat.add_mod, Nat.mul_mod]

private theorem noFive {m : ℕ} (hm : m % 3 = 2) :
    ¬ ∃ p : ℕ, p.Prime ∧ p % 20 = 11 ∧ m = p + 32 := by
  rintro ⟨p, hp, hmod, he⟩
  have hd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  rcases hp.eq_one_or_self_of_dvd 3 hd with hb | hb <;> omega

private theorem noSeven {m : ℕ} (hm : m % 3 = 2) :
    ¬ ∃ p : ℕ, p.Prime ∧ p % 42 = 23 ∧ m = p + 128 := by
  rintro ⟨p, hp, hmod, he⟩
  have hd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  rcases hp.eq_one_or_self_of_dvd 3 hd with hb | hb <;> omega

private theorem two_pow_odd_mod_three {q : ℕ} (hq : q % 2 = 1) : 2 ^ q % 3 = 2 := by
  have he : q = 2 * (q / 2) + 1 := by omega
  have h : 2 ^ q ≡ 2 [MOD 3] := calc
    2 ^ q = (2 ^ 2) ^ (q / 2) * 2 := by conv_lhs => rw [he, pow_succ, pow_mul]
    _ ≡ 2 [MOD 3] := by
      simpa using (((by decide : 2 ^ 2 ≡ 1 [MOD 3]).pow (q / 2)).mul_right 2)
  exact h

private theorem noGeneral {m : ℕ} (hm : m % 3 = 2) :
    ¬ ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ Nat.Coprime q p ∧
      2 ^ p ≡ p + 2 [MOD q] ∧ p + 2 ^ q < q * p ∧ m = p + 2 ^ q := by
  rintro ⟨q, p, hq, hp, hcop, hcong, hlt, he⟩
  have hqodd := hq.eq_two_or_odd.resolve_left (by
    intro eq
    subst q
    have hpodd := hp.eq_two_or_odd.resolve_left (by omega : p ≠ 2)
    have hzero : (2 ^ p) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (Nat.ne_of_gt hp.pos))
    change (2 ^ p) % 2 = (p + 2) % 2 at hcong
    omega)
  have hpow := two_pow_odd_mod_three hqodd
  have hd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have heq : p = 3 := by
    rcases hp.eq_one_or_self_of_dvd 3 hd with hb | hb <;> omega
  subst p
  have hdiv : q ∣ 3 := (Nat.modEq_iff_dvd' (by decide : 5 ≤ 8)).mp hcong.symm
  rcases (Nat.dvd_prime Nat.prime_three).1 hdiv with hb | hb
  · exact hq.ne_one hb
  · subst q
    exact (by decide : ¬ Nat.Coprime 3 3) hcop

end A372707OddFamily

theorem OMA.solution : OMA.R_oeis_a372707_R1_H1_R1_H1_R1.H1 := by
  constructor
  · rintro m ⟨p, hp, hlarge, h, rfl⟩
    have hm : (3 * p + 32) % 3 = 2 := by omega
    exact ⟨A372707OddFamily.witness p hp hlarge h, A372707OddFamily.noFive hm,
      A372707OddFamily.noSeven hm, A372707OddFamily.noGeneral hm⟩
  · intro N
    obtain ⟨p, hlarge, hp, h⟩ := Nat.forall_exists_prime_gt_and_modEq (max N 16)
      (q := 20) (a := 7) (by decide) (by decide)
    exact ⟨3 * p + 32, by omega, p, hp, by omega, h, rfl⟩
