import OMAReductions.R_mse_1416221_R1
import Mathlib

-- Reduction mse-1416221.R1.H2.R3 of step mse-1416221.R1.H2
-- Credit: @MonMothma1ABY

/-!
# Converse of Reix's test: the Fermat part and a local part

Proved here: with u = 9 as a unit of ZMod (2^q-1), S q i = u^(2^i) + u^(-2^i); a return
S q (q-1) = S q 0 gives (x - 9)(9x - 1) = 0 for x = 3^(M+1), M = 2^q-1; hence
M divides (3^(M-1)-1)(3^(M+3)-1).  If no prime factor of a composite M divides 3^(M+3)-1,
then M is coprime to that factor and M divides 3^(M-1)-1.

* H1 is the base-3 Fermat question for Mersenne numbers (same statement as step
  mse-1416221.R1.H2.R1.H1): no composite M_q with q an odd prime is a base-3 Fermat pseudoprime.
* H2 is local: for composite M_q, no prime factor p of M_q satisfies 3^(2^q+2) = 1 mod p.
  For p = 2kq+1 this says the order of 3 mod p does not divide 2 gcd(k, 2^(q-1)+1), a small
  number. Checked numerically for every prime p < 4000000 whose order of 2 is an odd prime q
  (12138 primes, no exception), and for all 95 known factors p < 4*10^6 q of M_q, q < 400.
-/

namespace OMA.R_mse_1416221_R1_H2_R3
lemma three_coprime {q : ℕ} (hq : Odd q) : Nat.Coprime 3 (mersenne q) := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  obtain ⟨k, rfl⟩ := hq
  have h4 : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ, pow_mul]; norm_num; ring
  unfold mersenne
  rw [this]
  omega

lemma nine_coprime {q : ℕ} (hq : Odd q) : Nat.Coprime 9 (mersenne q) := by
  have := (three_coprime hq).pow_left 2
  simpa using this

lemma unit_step {R : Type*} [CommRing R] (v : Rˣ) :
    ((v : R) + ↑v⁻¹) ^ 2 - 2 = ↑(v ^ 2) + ↑(v ^ 2)⁻¹ := by
  have h := Units.mul_inv v
  push_cast
  linear_combination 2 * h

lemma S_closed {q : ℕ} (hq : Odd q) (i : ℕ) :
    OMA.S_mse_1416221.S q i = ↑((ZMod.unitOfCoprime 9 (nine_coprime hq)) ^ (2 ^ i)) +
      ↑((ZMod.unitOfCoprime 9 (nine_coprime hq)) ^ (2 ^ i))⁻¹ := by
  set u := ZMod.unitOfCoprime 9 (nine_coprime hq) with hu
  have hu9 : (u : ZMod (mersenne q)) = 9 := by
    rw [hu, ZMod.coe_unitOfCoprime]; norm_num
  induction i with
  | zero =>
    simp only [pow_zero, pow_one, OMA.S_mse_1416221.S]
    rw [← hu9, ZMod.inv_coe_unit]
  | succ i ih =>
    rw [OMA.S_mse_1416221.S, ih, unit_step, ← pow_mul, ← pow_succ]

lemma return_product {q : ℕ} (hq : Odd q) (hq1 : 1 ≤ q) (h : OMA.S_mse_1416221.S q (q - 1) = OMA.S_mse_1416221.S q 0) :
    ((3 : ZMod (mersenne q)) ^ (mersenne q + 1) - 9) *
      (9 * (3 : ZMod (mersenne q)) ^ (mersenne q + 1) - 1) = 0 := by
  set u := ZMod.unitOfCoprime 9 (nine_coprime hq) with hu
  have hu9 : (u : ZMod (mersenne q)) = 9 := by
    rw [hu, ZMod.coe_unitOfCoprime]; norm_num
  rw [S_closed hq, S_closed hq] at h
  set x := u ^ (2 ^ (q - 1)) with hx
  have hx3 : (x : ZMod (mersenne q)) = 3 ^ (mersenne q + 1) := by
    rw [hx, Units.val_pow_eq_pow_val, hu9]
    have : mersenne q + 1 = 2 * 2 ^ (q - 1) := by
      unfold mersenne
      have h2 : 2 ^ q = 2 * 2 ^ (q - 1) := by
        rw [← pow_succ']; congr 1; omega
      have : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      omega
    rw [this, pow_mul]; norm_num
  have h1 := Units.mul_inv x
  have h2 := Units.mul_inv u
  simp only [pow_zero, pow_one] at h
  have key : ((x : ZMod (mersenne q)) - u) * (x * u - 1) = 0 := by
    linear_combination ((x : ZMod (mersenne q)) * u) * h - (u : ZMod (mersenne q)) * h1 +
      (x : ZMod (mersenne q)) * h2
  rw [hx3, hu9] at key
  linear_combination key

lemma return_dvd {q : ℕ} (hq : Odd q) (hq1 : 1 ≤ q) (h : OMA.S_mse_1416221.S q (q - 1) = OMA.S_mse_1416221.S q 0) :
    mersenne q ∣ (3 ^ (mersenne q - 1) - 1) * (3 ^ (mersenne q + 3) - 1) := by
  have hM : 1 ≤ mersenne q := by
    unfold mersenne
    have : 2 ≤ 2 ^ q := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq1
    omega
  have hp := return_product hq hq1 h
  set u := ZMod.unitOfCoprime 9 (nine_coprime hq) with hu
  have hu9 : (u : ZMod (mersenne q)) = 9 := by
    rw [hu, ZMod.coe_unitOfCoprime]; norm_num
  rw [← CharP.cast_eq_zero_iff (ZMod (mersenne q)) (mersenne q)]
  push_cast [Nat.cast_sub (Nat.one_le_pow _ 3 (by norm_num))]
  have e1 : (3 : ZMod (mersenne q)) ^ (mersenne q + 1) = 9 * 3 ^ (mersenne q - 1) := by
    rw [show mersenne q + 1 = (mersenne q - 1) + 2 by omega, pow_add]; norm_num; ring
  have e2 : (3 : ZMod (mersenne q)) ^ (mersenne q + 3) = 9 * 3 ^ (mersenne q + 1) := by
    rw [show mersenne q + 3 = (mersenne q + 1) + 2 by omega, pow_add]; ring
  rw [e1] at hp
  rw [e2, e1]
  have h2 := Units.inv_mul u
  rw [hu9] at h2
  linear_combination (((u⁻¹ : (ZMod (mersenne q))ˣ) : ZMod (mersenne q))) * hp -
    ((3 : ZMod (mersenne q)) ^ (mersenne q - 1) - 1) *
      (9 * (9 * (3 : ZMod (mersenne q)) ^ (mersenne q - 1)) - 1) * h2

/-- No composite Mersenne number with odd prime exponent is a base-3 Fermat pseudoprime. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 2 < q → mersenne q ∣ 3 ^ (mersenne q - 1) - 1 → (mersenne q).Prime

/-- For composite M_q, no prime factor p of M_q divides 3^(M_q+3) - 1. -/
def H2 : Prop :=
  ∀ q p : ℕ, q.Prime → 2 < q → ¬ (mersenne q).Prime → p.Prime → p ∣ mersenne q →
    ¬ p ∣ 3 ^ (mersenne q + 3) - 1

theorem main : H1 → H2 → OMA.R_mse_1416221_R1.H2 := by
  intro ha hb
  unfold OMA.R_mse_1416221_R1.H2
  intro q hq hq2 h
  by_cases hM : (mersenne q).Prime
  · exact hM
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  have hd := return_dvd hodd (by omega) h
  have hc : Nat.Coprime (mersenne q) (3 ^ (mersenne q + 3) - 1) :=
    Nat.coprime_of_dvd (fun p hp h1 h2 => hb q p hq hq2 hM hp h1 h2)
  exact ha q hq hq2 (hc.dvd_of_dvd_mul_right hd)

end OMA.R_mse_1416221_R1_H2_R3
