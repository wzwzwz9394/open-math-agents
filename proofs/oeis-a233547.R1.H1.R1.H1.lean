import OMAReductions.R_oeis_a233547_R1_H1_R1

-- Step oeis-a233547.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a233547.R1.H1.R1
-- Credit: @amp2600
-- H1 := ∀ n k p : ℕ, 0 < k → 2*k < n →     p^2 ≤ Nat.totient k * Nat.totient (n-k) + 1 → 2*p ≤ n

theorem OMA.solution : OMA.R_oeis_a233547_R1_H1_R1.H1 := by
  intro n k p hk hkn hp
  have hlt := Nat.totient_lt (n-k) (by omega)
  have bound : p^2 ≤ k * (n-k) := by
    have h := Nat.mul_le_mul (Nat.totient_le k) (show Nat.totient (n-k) + 1 ≤ n-k from hlt)
    rw [Nat.mul_add, Nat.mul_one] at h
    have hpos := Nat.totient_pos.mpr hk
    omega
  have hsum : k + (n-k) = n := by omega
  have ham : 4*k*(n-k) ≤ n^2 := by
    have aux (x y : ℕ) : 4*x*y ≤ (x+y)^2 := by
      have h : 4*(x:ℤ)*y ≤ ((x:ℤ)+y)^2 := by nlinarith [sq_nonneg ((x:ℤ)-y)]
      exact_mod_cast h
    have h := aux k (n-k)
    rwa [hsum] at h
  nlinarith
