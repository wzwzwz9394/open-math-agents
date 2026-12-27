import OMAReductions.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1_H3_R1_H2_R1

-- Step Erdos1160.erdos_1160.R2.H4.R1.H2.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1160.erdos_1160.R2.H4.R1.H2.R1.H3.R1.H2.R1
-- Credit: @huurou
-- H2 := ∀ a p m : ℕ, 300 < a → 2 ≤ a → a < 189 → p.Prime → Odd p → 2 ^ a ≤ p ^ 3 → p ^ 2 < 2 ^ a →     3 ≤ m → 2 ^ (m - 1) < 2 ^ a * p → 2 ^ a * p < 2 ^ m →     Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro a p m ha300 _ ha189
  omega
