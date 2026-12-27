import OMAStatements.S_oeis_a308034
import Mathlib

open OMA.S_oeis_a308034 Finset PowerSeries

theorem L {d n : ℕ} : d ∣ n → n ≤ 4 * d → d < n → n = 2 * d ∨ n = 3 * d ∨ n = 4 * d := by
  rintro ⟨k, rfl⟩ _ _
  have : k ≤ 4 := by nlinarith
  interval_cases k <;> grind

theorem P (n : ℕ) : #(parts n) = #((Finset.range (n / 3)).sigma fun i => Finset.range ((n % 3 + i) / 2 + i + 1)) := by
  refine card_nbij' (fun t => ⟨n / 3 - t.1, t.2.1 - t.1⟩) (fun s => (n / 3 - s.1, n / 3 - s.1 + s.2, n - 2 * (n / 3 - s.1) - s.2)) ?_ ?_ ?_ ?_ <;> intro <;> simp [parts] <;> grind

theorem Q (n : ℕ) : #(parts n) = (n ^ 2 + 6) / 12 := by
  obtain h | h := lt_or_ge n 12
  revert n
  decide +kernel
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  have := Q n
  simp [P, show (n + 12) / 3 = n / 3 + 4 by omega, sum_range_succ] at *
  grind

theorem A (n : ℕ) (_ : 0 < n) : (a n : ℤ) = ((n ^ 2 + 6) / 12 : ℕ) - (if n % 3 = 0 then 1 else 0) - (if n % 4 = 0 then 1 else 0) - if n % 6 = 0 then 1 else 0 := by
  have := sum_congr rfl fun t (h : t ∈ parts n) => show 1 = (if ¬ t.1 ∣ n ∨ ¬ t.2.1 ∣ n ∨ ¬ t.2.2 ∣ n then 1 else 0) + (if t = (n / 3, n / 3, n / 3) then 1 else 0) + (if t = (n / 4, n / 4, n / 2) then 1 else 0) + if t = (n / 6, n / 3, n / 2) then 1 else 0 by
    simp [parts] at h
    by_cases h : t.1 ∣ n ∧ t.2.1 ∣ n ∧ t.2.2 ∣ n
    · have := L h.2.1
      have := L h.2.2
      grind
    · grind [Nat.div_dvd_of_dvd]
  rw [← Q]
  simp [sum_add_distrib, -not_and_or, a, parts] at *
  grind (splits := 30)

theorem OMA.solution : type_of% @OMA.S_oeis_a308034.main := by
  refine (and_iff_right_of_imp fun g => (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).2 ?_).2 fun n h => ?_
  rw [gf]
  ring_nf
  ext (_ | n) <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_succ_mul_X, -eq_intCast, ← map_ofNat C]
  decide
  by_cases h : 9 < n
  have := g (n + 1) (by omega)
  qify at this
  grind
  interval_cases n <;> decide +kernel
  obtain ⟨q, r, _, _, rfl⟩ : ∃ q r, 10 < r ∧ r < 23 ∧ n = 12 * q + r := ⟨(n - 11) / 12, (n - 11) % 12 + 11, by omega⟩
  interval_cases r <;> grind (splits := 40) [A]
