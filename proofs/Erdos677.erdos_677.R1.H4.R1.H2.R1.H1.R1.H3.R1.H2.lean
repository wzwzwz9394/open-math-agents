import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H3_R1

-- Step Erdos677.erdos_677.R1.H4.R1.H2.R1.H1.R1.H3.R1.H2: hypothesis H2 of reduction Erdos677.erdos_677.R1.H4.R1.H2.R1.H1.R1.H3.R1
-- Credit: @huurou
-- H2 := ∀ k m n : ℕ, 300 < k → 7 ≤ k → k ≤ 8 → n + k ≤ m →     ¬ (Finset.lcmInterval 0 (k - 1) ∣ (m - n)) →     Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro k m n hLarge _ hSmall
  have hImpossible : False := by omega
  exact hImpossible.elim
