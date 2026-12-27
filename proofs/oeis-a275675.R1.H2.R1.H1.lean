import OMAReductions.R_oeis_a275675_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a275675_R1_H2_R1.H1 := by
  intro t hlo hhi ⟨b, hb⟩
  subst hb
  have hb_lo : 31250 ≤ b := by omega
  have hb_hi : b ≤ 31269 := by omega
  interval_cases b
  · exact ⟨1, 500, 0, by norm_num⟩
  · exact ⟨3, 500, 0, by norm_num⟩
  · exact ⟨159, 474, 3, by norm_num⟩
  · exact ⟨5, 500, 0, by norm_num⟩
  · exact ⟨162, 473, 3, by norm_num⟩
  · exact ⟨66, 495, 11, by norm_num⟩
  · exact ⟨7, 500, 0, by norm_num⟩
  · exact ⟨216, 451, 0, by norm_num⟩
  · exact ⟨168, 471, 0, by norm_num⟩
  · exact ⟨232, 443, 0, by norm_num⟩
  · exact ⟨9, 500, 0, by norm_num⟩
  · exact ⟨45, 498, 3, by norm_num⟩
  · exact ⟨346, 361, 3, by norm_num⟩
  · exact ⟨84, 493, 0, by norm_num⟩
  · exact ⟨133, 482, 4, by norm_num⟩
  · exact ⟨11, 500, 0, by norm_num⟩
  · exact ⟨313, 390, 3, by norm_num⟩
  · exact ⟨324, 381, 0, by norm_num⟩
  · exact ⟨56, 497, 0, by norm_num⟩
  · exact ⟨212, 453, 0, by norm_num⟩
