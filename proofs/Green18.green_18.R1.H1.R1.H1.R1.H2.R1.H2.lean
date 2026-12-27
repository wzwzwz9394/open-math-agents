-- Credit: @goncalomsdias (initial reduction)
-- Source: Ben Green, Open Problem 18
import OMAReductions.R_Green18_green_18_R1_H1_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Green18_green_18_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro α _ hlarge hsmall
  exfalso
  linarith
