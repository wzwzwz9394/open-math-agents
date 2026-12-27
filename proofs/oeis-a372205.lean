import OMAStatements.S_oeis_a372205

namespace OMA.P_oeis_a372205

open OMA.S_oeis_a372205 Nat PowerSeries

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a217924.lean (odd-index calculation and exponential-series induction)
private lemma oddStep (r k : ℕ) : a372205 (2 ^ r * (2 * k + 1)) = (-1) ^ (2 ^ r * (2 * k + 1)) * a372205 (2 ^ r * k) + a372205 (2 ^ r * (4 * k + 1) / 2) := by
  obtain ⟨n, h⟩ := exists_eq_add_one.2 (by positivity : 0 < 2 ^ r * (2 * k + 1))
  rw [h, a372205.eq_2, ← h]
  simp [padicValNat.mul, padicValNat.eq_zero_of_not_dvd]
  congr 3 <;> ring_nf <;> omega
private lemma oddTerm (r k : ℕ) : a372205 (2 ^ r * (2 * k + 1)) = (r - 1) * a372205 (2 ^ r * k) + a372205 (2 ^ (r + 1) * k) := by
  induction r generalizing k with
  | zero => rw [oddStep]; simp [pow_succ]; congr 1; omega
  | succ r ih =>
    rw [oddStep, show 2 ^ (r + 1) * (4 * k + 1) / 2 = 2 ^ r * (2 * (2 * k) + 1) by ring_nf; omega, ih]
    simp [pow_succ', pow_mul]
    ring_nf
private def U (n r : ℕ) : ℤ :=
  a372205 (2 ^ r * (2 ^ n - 1))

private lemma U_zero (r : ℕ) : U 0 r = 1 := by
  simp [U, a372205]

private lemma U_succ (n r : ℕ) :
    U (n + 1) r = U n (r + 1) + ((r : ℤ) - 1) * U n r := by
  simp only [U]
  have h2n : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ']; omega
  rw [h2n, oddTerm]
  ring

end OMA.P_oeis_a372205

open OMA.P_oeis_a372205 OMA.S_oeis_a372205 PowerSeries Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a372205.main := by
  intro A h0 hd n
  rw [show expSeries = exp ℚ by ext; simp [expSeries]] at hd
  have : ∀ n r, (n ! : ℚ) * coeff n (exp ℚ ^ r * A) = U n r := by
    intro n
    induction n with
    | zero => simpa [U, a372205] using h0
    | succ n ih =>
      intro r
      have hc := congr_arg (coeff n) (show d⁄dX ℚ (exp ℚ ^ r * A) = (exp ℚ ^ (r + 1) * A) + C (r - 1 : ℚ) * (exp ℚ ^ r * A) by
        rw [Derivation.leibniz, derivative_pow, derivative_exp, hd]
        rcases r with _ | r <;> simp [pow_succ] <;> ring)
      rw [coeff_derivative, map_add, coeff_C_mul] at hc
      rw [U_succ,factorial_succ]
      push_cast [← ih]
      linear_combination ↑n ! * hc
  simpa [U] using this n 0
