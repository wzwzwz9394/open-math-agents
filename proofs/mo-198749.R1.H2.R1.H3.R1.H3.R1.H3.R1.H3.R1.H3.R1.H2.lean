import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Credit: @xterLeVrai
-- Original proof: @SultanovIlnur

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n a c depth par _ step i hi
  induction i using (measure depth).wf.induction with
  | h i ih =>
    by_cases h : i = 0
    · exact ⟨[], h.symm⟩
    obtain ⟨hp, hd, he⟩ := step i hi h
    obtain ⟨w, hw⟩ := ih (par i) hd hp
    rcases he with he | he
    · exact ⟨false :: w, (congrArg a hw).trans he⟩
    · exact ⟨true :: w, (congrArg c hw).trans he⟩
