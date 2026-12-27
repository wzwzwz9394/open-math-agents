import OMAReductions.R_Kourovka_1_40_kourovka_1_40_R3_H1_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_Kourovka_1_40_kourovka_1_40_R3_H1_R1.H1 := by
  intro I inst hcomm _ _ _
  letI : CommGroup I := { inst with mul_comm := hcomm }
  infer_instance
