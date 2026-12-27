import OMAReductions.R_oeis_a338790_R1_H1_R1_H1_R1_H1_R1

/-!
Prove `OMA.R_oeis_a338790_R1_H1_R1_H1_R1_H1_R1.H1`:
no integer `0 < n ≤ 300` with `n % 4 = 2` and a prime square factor satisfies `rad n ^ 2 = sigma 1 n`.
A prime `q` with `q ^ 2 ∣ n ≤ 300` is below 18; for each prime `q < 18` the conditions leave only
the 14 candidates below (none for `q = 2, 13, 17`), and computing `rad` and `sigma` rules each out.
-/

theorem OMA.solution : OMA.R_oeis_a338790_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro n h0 _ _ ⟨q, _, hd⟩ h
  have : q < 18 := by nlinarith [Nat.le_of_dvd h0 hd]
  have : n ∈ [18, 50, 54, 90, 98, 126, 150, 162, 198, 234, 242, 250, 270, 294] := by
    interval_cases q <;> norm_num at * <;> omega
  fin_cases this <;>
    simp [OMA.S_oeis_a338790.rad, Nat.primeFactors, ArithmeticFunction.sigma, Nat.divisors_ofNat] at h
