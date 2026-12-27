import OMAReductions.R_oeis_a177900_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a177900_R1_H1_R1.H1 := by
  intro p hp h11 h109 hnot
  interval_cases p
  · exact absurd ⟨3, 7, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd ⟨5, 7, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd ⟨3, 13, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd ⟨5, 13, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd ⟨3, 19, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd ⟨5, 23, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd ⟨7, 23, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd ⟨5, 31, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd ⟨3, 37, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd ⟨5, 37, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd ⟨3, 43, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd ⟨5, 47, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd ⟨5, 53, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd ⟨7, 53, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd ⟨5, 61, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd ⟨3, 67, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd ⟨5, 67, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd ⟨5, 73, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd ⟨3, 79, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd ⟨5, 83, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd ⟨7, 89, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd ⟨3, 97, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd ⟨5, 97, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd ⟨3, 103, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
  · exact absurd hp (by norm_num)
  · exact absurd ⟨5, 103, by norm_num, by norm_num, by decide, by norm_num⟩ hnot
