import OMAReductions.R_oeis_a271724_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a271724_R1_H2_R1.H1 := by
  intro n hle hmod hnot
  set q := n / 8
  have hq : q ≤ 20 := by omega
  have hn_eq : n = 8 * q + 7 := by omega
  rw [hn_eq] at hnot ⊢
  interval_cases q
  · exact absurd (by decide) hnot
  · exact absurd (by decide) hnot
  · exact absurd (by decide) hnot
  · exact ⟨(2, 18, 3, (3 : ℤ)), (2, 18, 5, (1 : ℤ)), ⟨⟨by decide, ⟨3, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, ⟨⟨by decide, ⟨3, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, by decide⟩
  · exact ⟨(1, 16, 1, (-4 : ℤ)), (3, 12, 1, (8 : ℤ)), ⟨⟨by decide, ⟨4, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, ⟨⟨by decide, ⟨2, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, by decide⟩
  · exact absurd (by decide) hnot
  · exact ⟨(1, 25, 7, (3 : ℤ)), (2, 18, 1, (-5 : ℤ)), ⟨⟨by decide, ⟨5, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, ⟨⟨by decide, ⟨3, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, by decide⟩
  · exact ⟨(1, 25, 3, (-3 : ℤ)), (1, 25, 6, (9 : ℤ)), ⟨⟨by decide, ⟨5, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, ⟨⟨by decide, ⟨5, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, by decide⟩
  · exact absurd (by decide) hnot
  · exact ⟨(1, 25, 2, (3 : ℤ)), (2, 32, 7, (-3 : ℤ)), ⟨⟨by decide, ⟨5, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, ⟨⟨by decide, ⟨4, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, by decide⟩
  · exact ⟨(1, 16, 1, (16 : ℤ)), (1, 25, 2, (-7 : ℤ)), ⟨⟨by decide, ⟨4, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, ⟨⟨by decide, ⟨5, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, by decide⟩
  · exact ⟨(1, 36, 7, (0 : ℤ)), (2, 18, 1, (15 : ℤ)), ⟨⟨by decide, ⟨6, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, ⟨⟨by decide, ⟨3, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, by decide⟩
  · exact ⟨(2, 32, 5, (9 : ℤ)), (3, 27, 2, (-3 : ℤ)), ⟨⟨by decide, ⟨4, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, ⟨⟨by decide, ⟨3, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, by decide⟩
  · exact ⟨(1, 25, 2, (13 : ℤ)), (1, 36, 9, (8 : ℤ)), ⟨⟨by decide, ⟨5, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, ⟨⟨by decide, ⟨6, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, by decide⟩
  · exact ⟨(1, 25, 3, (17 : ℤ)), (2, 32, 3, (1 : ℤ)), ⟨⟨by decide, ⟨5, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, ⟨⟨by decide, ⟨4, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, by decide⟩
  · exact ⟨(1, 36, 5, (-8 : ℤ)), (3, 27, 1, (3 : ℤ)), ⟨⟨by decide, ⟨6, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, ⟨⟨by decide, ⟨3, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, by decide⟩
  · exact ⟨(2, 32, 3, (-9 : ℤ)), (2, 32, 7, (17 : ℤ)), ⟨⟨by decide, ⟨4, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, ⟨⟨by decide, ⟨4, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, by decide⟩
  · exact ⟨(1, 36, 5, (12 : ℤ)), (2, 32, 3, (11 : ℤ)), ⟨⟨by decide, ⟨6, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, ⟨⟨by decide, ⟨4, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, by decide⟩
  · exact absurd (by decide) hnot
  · exact ⟨(1, 36, 3, (4 : ℤ)), (2, 32, 5, (19 : ℤ)), ⟨⟨by decide, ⟨6, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, ⟨⟨by decide, ⟨4, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, by decide⟩
  · exact ⟨(9, 16, 1, (16 : ℤ)), (9, 25, 2, (-7 : ℤ)), ⟨⟨by decide, ⟨4, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, ⟨⟨by decide, ⟨5, by decide⟩⟩, by norm_num, by omega, by omega, by omega, by omega⟩, by decide⟩
