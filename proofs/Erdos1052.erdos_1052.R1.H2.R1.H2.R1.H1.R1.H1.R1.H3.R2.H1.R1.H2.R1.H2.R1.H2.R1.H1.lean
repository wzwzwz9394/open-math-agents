import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @damred
-- The lower bound from the product over S is proved in the merged
-- reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (adm_ge_2100)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro r hsmall
  refine ⟨0, ?_⟩
  intro n _ _ S hmem hsize hprod
  intro _ _ _ _ _ _
  intro _ _ _ _
  intro _ _ _ _ _ _ hr
  -- The product constraint excludes all small r before the valuation at 274177 enters.
  have hadm : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hmem z).mp hz).1, hsize z hz⟩
  have hmin : 2100 ≤ r := adm_ge_2100 hadm hprod r hr
  exact False.elim ((by decide : ¬ (2100 : ℕ) ≤ 300) (Nat.le_trans hmin hsmall))
