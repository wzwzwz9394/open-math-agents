import OMAReductions.R_oeis_a161460_R2

-- Credit: @Faisven22

theorem OMA.solution : OMA.R_oeis_a161460_R2.H1 := by
  intro a b ha hb ha2 hb2 ha8 hb8 hab
  have ha' : a = 2 ∨ a = 4 ∨ a = 6 ∨ a = 8 := by
    obtain ⟨k, hk⟩ := ha
    omega
  have hb' : b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8 := by
    obtain ⟨k, hk⟩ := hb
    omega
  rcases ha' with rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl
  · exact (hab ⟨rfl, rfl⟩).elim
  · exact ⟨5, 7, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨11, 17, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨23, 29, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨6, 10, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨14, 21, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨27, 51, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨39, 55, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨12, 18, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨20, 32, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨44, 75, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨153, 164, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨30, 40, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨54, 56, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨152, 170, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨104, 135, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
