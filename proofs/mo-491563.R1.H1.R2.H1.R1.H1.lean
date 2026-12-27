import OMAReductions.R_mo_491563_R1_H1_R2_H1_R1

/-!
Vacuous proof of `OMA.R_mo_491563_R1_H1_R2_H1_R1.H1`: no natural number `n`
satisfies both `n ≤ 300` and `2187 < n`.
-/

theorem OMA.solution : OMA.R_mo_491563_R1_H1_R2_H1_R1.H1 := by
  intro n _ hle hgt
  omega
