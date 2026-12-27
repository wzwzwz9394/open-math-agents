import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem OMA.solution : OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
  constructor
  · intro block
    fin_cases block <;> (as_aux_lemma => decide +kernel)
  · intro block
    fin_cases block <;> (as_aux_lemma => decide +kernel)
