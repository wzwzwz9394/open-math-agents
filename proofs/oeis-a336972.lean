import OMAStatements.S_oeis_a336972
import Mathlib

open OMA.S_oeis_a336972 Finset PowerSeries

def E (n m k : ℤ) := (m + 1) * m * (2 * n + 1 - 2 * m) - 2 * k ^ 2

theorem A (n m : ℕ) (h : n / 2 ≤ m) (_ : 3 * m ≤ 2 * n) : 4 * ∑ s ∈ Ioc (n / 2) m, ∑ k ∈ Icc (2 * s - n) (s / 2), (s : ℤ) = E n m ((m + 1) / 2) - E n (n / 2) ((n / 2 + 1) / 2) := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m _ h =>
    rw [sum_Ioc_succ_top (by omega), mul_add, h (by omega)]
    clear h
    simp
    grind [E, (by omega : (m + 1 + 1 : ℤ) / 2 = m + 1 - (m + 1) / 2)]

theorem Q {n q r : ℕ} (h : n = 12 * q + r) : 4 * a n = E n (8 * q + 2 * r / 3) (4 * q + (2 * r / 3 + 1) / 2) - E n (6 * q + r / 2) (3 * q + (r / 2 + 1) / 2) := by
  have : a n = ∑ k ∈ Icc 1 (n / 3), ∑ s ∈ Icc (k + k) ((n - k) / 2 + k) with n < 2 * s, (s : ℤ) := sum_congr rfl fun k _ => by
    rw [sum_filter, ← map_add_right_Icc, sum_map]
    exact sum_congr rfl fun i h => by grind [@Nat.div_eq_zero_iff (i + k) (n - i - k + 1), Int.sign_natCast_of_ne_zero]
  grind [(congrArg (4 * ·) (this.trans (sum_comm' (by simp; grind)))).trans (A n (2 * n / 3) (by omega) (by omega))]

theorem OMA.solution : type_of% @OMA.S_oeis_a336972.main := by
  refine (and_iff_right_of_imp fun g => ?_).2 fun n h => ?_
  ring_nf
  ext (_ | n) <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_succ_mul_X, -eq_intCast, ← map_ofNat C]
  · decide
  by_cases h : 14 < n
  grind [g (n + 1)]
  interval_cases n <;> decide
  obtain ⟨q, r, _, _, rfl⟩ : ∃ q r, 15 < r ∧ r < 28 ∧ n = 12 * q + r := ⟨(n - 16) / 12, (n - 16) % 12 + 16, by omega⟩
  interval_cases r <;> grind [E, fun r => @Q _ q r rfl]
