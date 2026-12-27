import OMAReductions.R_oeis_a386703_R1_H3_R1_H3_R1

-- Step oeis-a386703.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a386703.R1.H3.R1.H3.R1
-- Credit: @huurou
-- H1 := ∀ n l s : ℕ, n ≤ 300 → 4096 < n → l.Prime → l % 24 = 1 → 24*n+1 = l*s^2 →     (24*n+1).factorization l % 4 = 1 →     (∃ u j : ℕ, 0 < j ∧ 24*n+1 = u^2+24*j^2) → Odd (p n) → q n % 4 = 2 →     ¬ (q n/2) ∣ ((p n-1)/2)

theorem OMA.solution : OMA.R_oeis_a386703_R1_H3_R1_H3_R1.H1 := by
  intro n l s hSmall hLarge
  omega
