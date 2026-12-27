import OMAReductions.R_oeis_a352148_R1_H2_R1_H1_R1

-- Step oeis-a352148.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a352148.R1.H2.R1.H1.R1
-- Credit: @huurou
-- H2 := ∀ d M root : ℕ, 300 < d → 1 ≤ d → d ≤ 9 →     (∀ z ∈ Nat.digits 10 M, z = 0 ∨ z = 1) → 10^14 ≤ d*M →     root % 4 = 3 → root^2 ≠ 1+8*d*M

theorem OMA.solution : OMA.R_oeis_a352148_R1_H2_R1_H1_R1.H2 := by
  intro d M root hd300 _ hd9 _ _ _ _
  omega
