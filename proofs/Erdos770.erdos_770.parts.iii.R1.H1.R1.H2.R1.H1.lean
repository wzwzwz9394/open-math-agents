-- Credit: @kumagi (reduced-fraction argument, note #437119)
-- Source: https://www.erdosproblems.com/770
import OMAReductions.R_Erdos770_erdos_770_parts_iii_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_iii_R1_H1_R1_H2_R1.H1 := by
  intro q _ hsmall hlarge
  exact (by omega : False).elim
