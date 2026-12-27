import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R2_H2_R1

-- Step Goormaghtigh.goormaghtigh_conjecture.R1.H1.R2.H2.R1.H1: repunit y n ≥ y ^ (n - 1), and x ^ 2 + x + 1 ≤ 90301, so y ≤ 17 and n ≤ 11.
-- The kernel then checks every x ≤ 300, 3 ≤ y ≤ 17, 5 ≤ n ≤ 11 directly: no equality holds.

private theorem key : ∀ y < 18, ∀ n < 12, ∀ x < 301,
    (3 ≤ y ∧ 5 ≤ n ∧ x ^ 2 + x + 1 = Goormaghtigh.repunit y n) →
      (x ^ 2 + x + 1 = 31 ∨ x ^ 2 + x + 1 = 8191) := by
  decide +kernel

theorem OMA.solution : OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R2_H2_R1.H1 := by
  intro x y n hx hy hyx hn _ _ h
  have hge : y ^ (n - 1) ≤ Goormaghtigh.repunit y n := by
    unfold Goormaghtigh.repunit
    exact Finset.single_le_sum (f := fun i => y ^ i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hN : x ^ 2 + x + 1 ≤ 90301 := by nlinarith
  have hy17 : y < 18 := by
    by_contra hc
    have h1 : 18 ^ (n - 1) ≤ y ^ (n - 1) := Nat.pow_le_pow_left (by omega) _
    have h2 : 18 ^ 4 ≤ 18 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (18 : ℕ) ^ 4 = 104976 := by norm_num
    omega
  have hn11 : n < 12 := by
    by_contra hc
    have h1 : 3 ^ (n - 1) ≤ y ^ (n - 1) := Nat.pow_le_pow_left (by omega) _
    have h2 : 3 ^ 11 ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (3 : ℕ) ^ 11 = 177147 := by norm_num
    omega
  exact key y hy17 n hn11 x (by omega) ⟨hy, hn, h⟩
