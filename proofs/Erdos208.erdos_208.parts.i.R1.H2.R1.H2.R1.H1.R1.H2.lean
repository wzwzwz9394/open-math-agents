import OMAReductions.R_Erdos208_erdos_208_parts_i_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos208.erdos_208.parts.i.R1.H2.R1.H2.R1.H1.R1.H2: vacuous. The first two hypotheses bound k from both sides inconsistently.

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro k h1 h2
  exfalso
  omega
