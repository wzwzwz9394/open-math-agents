import OMAStatements.S_arxiv_2509_06152
import Mathlib
open Real Complex

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06152.main := by
  constructor
  · intro s
    have h := Complex.Gamma_mul_Gamma_add_half (s / 2)
    rw [show s / 2 + 1 / 2 = (s + 1) / 2 by ring, show 2 * (s / 2) = s by ring] at h
    have h2 : (2 * (π : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (π : ℂ) ^ (-s) := by
      have := mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) pi_pos.le (-s)
      simpa using this
    have h3 : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, cpow_add _ _ (by norm_num), cpow_one]
    rw [mul_assoc, h, h2, h3]
    ring
  · have h := Real.Gamma_mul_Gamma_one_sub (1 / 3)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show π * (1 / 3) = π / 3 by ring,
      sin_pi_div_three] at h
    rw [mul_comm, h]
    have : √ 3 ≠ 0 := by positivity
    field_simp
