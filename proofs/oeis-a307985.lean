import OMAStatements.S_oeis_a307985

namespace OMA.P_oeis_a307985

open OMA.S_oeis_a307985 PowerSeries

lemma key (n x b c : ℕ) : (x ≤ b ∧ b ≤ c ∧ x + b + c = n ∧ c < x + b ∧ b ∣ n) ↔
    (n % 3 = 0 ∧ b = n / 3 ∧ b / 2 < x ∧ x ≤ b ∧ c = 2 * b - x) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have := Nat.eq_of_dvd_of_lt_two_mul (show n - 2 * b ≠ 0 by omega) (Nat.dvd_sub h5 (dvd_mul_left b 2)) (by omega)
    omega
  · rintro ⟨h1, rfl, h3, h4, rfl⟩
    exact ⟨by omega, by omega, by omega, by omega, ⟨3, by omega⟩⟩

lemma closed (n : ℕ) : a n = if n % 3 = 0 then (n / 3 + 1) / 2 else 0 := by
  unfold a
  split_ifs with h
  · rw [show (n / 3 + 1) / 2 = (Finset.Ioc (n / 3 / 2) (n / 3)).card by simp; omega]
    refine Finset.card_nbij (·.1) (fun ⟨x, b, c⟩ ht => ?_) (fun ⟨x, b, c⟩ ht ⟨x', b', c'⟩ ht' e => ?_) fun x hx => ?_
    · have := (key n x b c).1 (Finset.mem_filter.1 ht).2
      simp only [Finset.mem_coe, Finset.mem_Ioc]
      omega
    · have := (key n x b c).1 (Finset.mem_filter.1 ht).2
      have := (key n x' b' c').1 (Finset.mem_filter.1 ht').2
      simp only [Prod.mk.injEq]
      dsimp only at e
      omega
    · simp only [Finset.mem_coe, Finset.mem_Ioc] at hx
      exact ⟨(x, n / 3, 2 * (n / 3) - x), Finset.mem_filter.2 ⟨by simp only [Finset.mem_product, Finset.mem_Icc]; omega,
        (key n x (n / 3) (2 * (n / 3) - x)).2 (by omega)⟩, rfl⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, b, c⟩ _ hp
    exact h ((key n x b c).1 hp).1

lemma rec_int (n : ℕ) (hn : 9 < n) : (a n : ℤ) = a (n - 3) + a (n - 6) - a (n - 9) := by
  simp only [closed]
  split_ifs <;> omega

lemma gf_eq : PowerSeries.mk (fun n => (a n : ℚ)) =
    X ^ 3 * ((1 - X) ^ 2 * (1 + X) * (1 - X + X ^ 2) * (1 + X + X ^ 2) ^ 2)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  set F := PowerSeries.mk (fun n => (a n : ℚ))
  have h : F - X ^ 3 * F - X ^ 6 * F + X ^ 9 * F = X ^ 3 := by
    ext n
    simp only [F, map_sub, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow]
    by_cases hn : n ≤ 9
    · interval_cases n <;> norm_num [closed]
    · have q : (a n : ℚ) = a (n - 3) + a (n - 6) - a (n - 9) := by exact_mod_cast rec_int n (by omega)
      simp [show 3 ≤ n by omega, show 6 ≤ n by omega, show 9 ≤ n by omega, show n ≠ 3 by omega]
      linarith
  linear_combination h

end OMA.P_oeis_a307985

theorem OMA.solution : type_of% @OMA.S_oeis_a307985.main := ⟨OMA.P_oeis_a307985.gf_eq, OMA.P_oeis_a307985.rec_int⟩
