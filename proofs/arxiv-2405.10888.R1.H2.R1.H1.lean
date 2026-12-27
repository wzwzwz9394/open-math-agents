import OMAReductions.R_arxiv_2405_10888_R1_H2_R1


theorem OMA.solution : OMA.R_arxiv_2405_10888_R1_H2_R1.H1 := by
  intro α hα1 hirr halg
  have hne1 : α ≠ 1 := by
    intro h1
    rw [h1] at hirr
    exact hirr ⟨1, by norm_num⟩
  have hint : IsIntegral ℚ α := halg.isIntegral
  exact ⟨lt_of_le_of_ne hα1 hne1, minpoly.monic hint, minpoly.irreducible hint⟩
