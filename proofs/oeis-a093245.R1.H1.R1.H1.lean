import OMAReductions.R_oeis_a093245_R1_H1_R1
import Mathlib

open Polynomial

private lemma eval_quartic_fam (n p : ℕ) :
    (((X : ℕ[X]) ^ 2 + C n) ^ 2 + C n).eval p = (p ^ 2 + n) ^ 2 + n := by
  simp

set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_oeis_a093245_R1_H1_R1.H1 := by
  rintro F ⟨n, hn1, hn9, hn3, rfl⟩ _ _ _ _
  interval_cases n
  · refine ⟨3, by norm_num, by norm_num, ?_, ?_⟩ <;> rw [eval_quartic_fam] <;> norm_num
  · refine ⟨71, by norm_num, by norm_num, ?_, ?_⟩ <;> rw [eval_quartic_fam] <;> norm_num
  · omega
  · refine ⟨419, by norm_num, by norm_num, ?_, ?_⟩ <;> rw [eval_quartic_fam] <;> norm_num
  · refine ⟨71, by norm_num, by norm_num, ?_, ?_⟩ <;> rw [eval_quartic_fam] <;> norm_num
  · omega
  · refine ⟨5, by norm_num, by norm_num, ?_, ?_⟩ <;> rw [eval_quartic_fam] <;> norm_num
  · refine ⟨11, by norm_num, by norm_num, ?_, ?_⟩ <;> rw [eval_quartic_fam] <;> norm_num
  · omega
