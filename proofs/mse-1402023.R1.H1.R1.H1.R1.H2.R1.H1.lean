import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @remuonageru

open ArithmeticFunction
open scoped ArithmeticFunction.sigma
open OMA.R_mse_1402023_R1_H1_R1_H1_R1

-- Parity approach suggested by J. A. B. Dris in the partial answer to
-- https://math.stackexchange.com/questions/1402023
-- For a positive square, each odd prime contributes an odd number of
-- odd powers to the divisor sum. For 2 only the constant term is odd.
private lemma sigma_square (x : ℕ) (hx : x ≠ 0) : Odd (σ 1 (x ^ 2)) := by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hab.pow 2 2)]
    exact (iha (by omega)).mul (ihb (by omega))
  | prime_pow p e hp he =>
    rw [← pow_mul, sigma_one_apply_prime_pow hp, Finset.odd_sum_iff_odd_card_odd]
    rcases hp.eq_two_or_odd with rfl | ho
    · have heq : (Finset.range (e * 2 + 1)).filter (fun i => Odd (2 ^ i : ℕ)) = {0} := by
        ext i
        by_cases hi : i = 0
        · simp [hi]
        · have hev : Even (2 ^ i : ℕ) := Nat.even_pow.mpr ⟨by decide, hi⟩
          simp [hi, Nat.not_odd_iff_even.mpr hev]
      rw [heq]
      simp
    · rw [Finset.filter_true_of_mem (fun i _ => (Nat.odd_iff.mpr ho).pow), Finset.card_range]
      exact ⟨e, by omega⟩

-- Only the small divisor sets of n itself are computed.
set_option maxRecDepth 8000 in
private lemma table (x : ℕ) (hx : 1 ≤ x) (hu : x ≤ 8) :
    let n := (2 * x) ^ 2
    Odd (σ 1 n) ∧ ¬ IsSquare ((σ 1 n) ^ σ 0 n) := by
  dsimp only
  simp only [sigma_one_apply, sigma_zero_apply]
  interval_cases x <;> decide +kernel

theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n a r hn ha hea hr he hid
  obtain ⟨b, hb⟩ := hea
  have hs : n = (2 ^ b * r) ^ 2 := by rw [he, hb, pow_add, mul_pow, sq (2 ^ b)]
  obtain ⟨x, hx⟩ : 2 ∣ 2 ^ b * r := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : b ≠ 0)) _
  rw [hx] at hs
  have hpos : 0 < n := by
    have : 0 < r := hr.pos
    rw [he]
    positivity
  have h1 : 1 ≤ x := by
    by_contra! h
    have : x = 0 := by omega
    simp [this] at hs
    omega
  have h8 : x ≤ 8 := by
    by_contra! h
    nlinarith
  have ht := table x h1 h8
  dsimp only at ht
  rw [← hs] at ht
  have hright : Odd (σ 1 (n ^ σ 0 n)) := by
    have hz : 2 * x ≠ 0 := by positivity
    have hs' : n ^ σ 0 n = ((2 * x) ^ σ 0 n) ^ 2 := by
      nth_rw 1 [hs]
      rw [← pow_mul, mul_comm 2 (σ 0 n), pow_mul]
    rw [hs']
    exact sigma_square _ (pow_ne_zero _ hz)
  have hodd : Odd (2 ^ (σ 0 n + 1) - 1 : ℕ) := by
    have heven : Even (2 ^ (σ 0 n + 1) : ℕ) := Nat.even_pow.mpr ⟨by decide, by omega⟩
    have hp : 1 ≤ (2 ^ (σ 0 n + 1) : ℕ) := Nat.one_le_pow _ _ (by decide)
    apply Nat.not_even_iff_odd.mp
    rw [Nat.even_sub hp]
    simp [heven]
  apply ht.2
  apply isSquare_of_odd_sigma _ ht.1.pow
  rw [hid]
  exact hodd.mul hright
