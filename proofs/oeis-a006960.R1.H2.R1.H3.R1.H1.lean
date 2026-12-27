import OMAReductions.R_oeis_a006960_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
open OMA.S_oeis_a006960

/-- The 201st iterate begins with 1 and ends with 7. -/
private def value : ℕ :=
  17109001934725313106065495936212581646024255105514206472753115406935696113134185291998027

set_option maxRecDepth 16000 in
private theorem reached : (revAdd^[201]) 196 = value := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a006960_R1_H2_R1_H3_R1.H1 := by
  intro k _ _ hk
  rw [hk, reached]
  unfold IsPalindrome
  decide +kernel
