import OMAReductions.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1_H1_R1_H2_R1
import Mathlib

set_option maxRecDepth 200000 in
theorem OMA.solution :
    OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro b c hbc
  have hb : b ≤ 11 := by omega
  interval_cases b <;>
    (have hc : c ≤ 11 := by omega
     interval_cases c <;> (try omega) <;> decide +kernel)
