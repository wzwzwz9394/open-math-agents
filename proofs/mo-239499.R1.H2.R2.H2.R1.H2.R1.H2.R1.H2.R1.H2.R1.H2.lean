import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step mo-239499.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction mo-239499.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Stewasev

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n s k e z hn hs hk hne he hz heq
  have hsn : 0 < s * n := by nlinarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : k ≤ s * n - 1 := by omega
    have h2 : k ^ 2 ≤ (s * n - 1) ^ 2 := by nlinarith
    rcases he with rfl | rfl <;> rcases hz with rfl | rfl <;> nlinarith
  · have h1 : s * n + 1 ≤ k := by omega
    have h2 : (s * n + 1) ^ 2 ≤ k ^ 2 := by nlinarith
    by_contra h
    have h3 : 2 * s + 2 ≤ n := by omega
    have h4 : (2 * s - 1) * (2 * s + 2) ≤ (2 * s - 1) * n := by nlinarith
    rcases he with rfl | rfl <;> rcases hz with rfl | rfl <;> nlinarith
