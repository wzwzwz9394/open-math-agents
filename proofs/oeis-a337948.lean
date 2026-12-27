import OMAStatements.S_oeis_a337948
import Mathlib.Tactic
open PowerSeries Finset Nat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/59d08b3af3ca1eb04aacd30409a3b28dbebafe09/proofs/oeis-a337950.lean (induction on the coefficients of the product)
theorem OMA.solution : type_of% @OMA.S_oeis_a337948.main := by
  intro A S h0 hS h n
  have t j (d : ¬4 ∣ j) : 3 ∣ coeff j S := by
    rw [hS _ (by omega)]
    apply dvd_sum
    intro m _
    split
    next hm =>
      have ho : Odd m := not_even_iff_odd.1 fun ⟨q,c⟩ => d ⟨q^2, by rw [←hm,c]; ring⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simpa using ho.add_dvd_pow_add_pow (2 : ℤ) 1) _) _
    exact dvd_zero _
  have aux (m : ℕ) (d : ¬4 ∣ m) : 3 ∣ coeff m A := by
    induction' m using Nat.strongRec with m ih
    obtain _|m := m
    · simp at d
    have e : 3 ∣ coeff (m+1) (S*A) := by
      rw [mul_comm, h, neg_mul, map_neg, coeff_succ_X_mul, coeff_derivative]
      simpa [mul_comm] using (t _ d).mul_left ((m:ℤ)+1)
    rw [coeff_mul, sum_antidiagonal_succ, dvd_add_left] at e
    · simpa [h0] using e
    exact dvd_sum fun p q => by
      simp at q
      exact if c : 4 ∣ p.1+1 then (ih _ (by omega) (by omega)).mul_left _ else (t _ c).mul_right _
  exact ⟨aux _ (by omega),aux _ (by omega),aux _ (by omega)⟩
