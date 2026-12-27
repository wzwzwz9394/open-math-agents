import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro bound cap fiber
  let rare : ℕ → Set ℕ := fun j => if (fiber j).ncard ≤ cap then fiber j else ∅
  change (⋃ j ∈ Finset.Icc 1 bound, rare j).ncard ≤ bound * cap
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 bound, (rare j).ncard :=
      Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _j ∈ Finset.Icc 1 bound, cap := by
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp [rare]
      split_ifs with h
      · exact h
      · simp
    _ = _ := by simp [Nat.card_Icc]

