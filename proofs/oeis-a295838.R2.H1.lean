import OMAReductions.R_oeis_a295838_R2
import Mathlib

-- Credit: @jmillertasirio
open OMA.S_oeis_a295838

-- Every base-256 digit is 126. The entire repdigit is a multiple of 126.
private lemma digit_dvd (n : ℕ) : 126 ∣ a n := by
  induction n with
  | zero => exact dvd_zero _
  | succ n ih => exact dvd_add (dvd_mul_of_dvd_right ih 256) (dvd_refl 126)

theorem OMA.solution : OMA.R_oeis_a295838_R2.H1 := by
  intro n _
  exact dvd_trans (by decide : 6 ∣ 126) (digit_dvd n)
