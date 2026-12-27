import OMAReductions.R_oeis_a072868_R1_H1_R1_H2_R1

-- Step oeis-a072868.R1.H1.R1.H2.R1.H1: substitute sigma k - k for 2 ^ a * s ^ 2. For every odd
-- k ≤ 300 the kernel checks directly that sigma (sigma k - k) ≠ k.

private theorem key : ∀ k < 301, k % 2 = 1 →
    ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 k - k) ≠ k := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a072868_R1_H1_R1_H2_R1.H1 := by
  intro k a s hk _ hodd _ _ h
  rw [← h]
  exact key k (by omega) (Nat.odd_iff.mp hodd)
