import OMAReductions.R_oeis_a168568_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a168568_R1_H1_R1.H1 := by
  intro B hB
  exact ⟨4373, hB, by norm_num, by norm_num, by norm_num⟩
