import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA253187_conjecture_1_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro d hd _ _ hp hm h
  have hd' : d = 7 ∨ d = 55 ∨ d = 103 ∨ d = 151 ∨ d = 199 ∨ d = 247 ∨ d = 295 := by omega
  rcases hd' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (hm (by simp)).elim
  · exact ⟨5, 1, 1, by decide, by decide, by decide⟩
  · exact (hm (by simp)).elim
  · exact (hp (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact ⟨11, 1, 1, by decide, by decide, by decide⟩
  · exact ⟨5, 7, 7, by decide, by decide, by decide⟩
