import OMAReductions.R_oeis_a248008_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a248008_R2_H3_R1.H1 := by
  intro n hn1 hn30
  interval_cases n
  · refine ⟨2, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨1, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨1, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨3, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨1, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨4, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨1, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨7, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨4, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨14, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨1, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨18, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨1, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨10, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨9, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨15, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨1, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨12, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨1, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨1, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨11, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨5, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨1, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨4, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨6, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨4, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨6, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨2, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨1, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
  · refine ⟨18, by decide, ?_⟩; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel
