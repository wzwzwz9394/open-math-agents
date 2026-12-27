import OMAReductions.R_arxiv_2610_37334_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_arxiv_2610_37334_R1_H2_R1.H1 := by
  intro G _ comm _ hn
  apply False.elim
  apply hn
  refine ⟨⊤, inferInstance, ?_⟩
  intro a b
  exact Subtype.ext (comm a.val b.val)
