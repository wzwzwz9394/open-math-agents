import OMAReductions.R_oeis_a087597_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a087597_R1_H2_R1.H1 := by
  intro lo u mid v hi a b
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
  · simp [Finset.sum_range_succ]
  · simp
  · simp [List.append_assoc]
  · simp [List.replicate_succ, List.append_assoc]
