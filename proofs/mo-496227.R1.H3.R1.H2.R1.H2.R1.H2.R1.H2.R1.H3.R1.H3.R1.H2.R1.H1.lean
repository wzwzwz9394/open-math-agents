import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MatrixGroups Filter OMA.S_mo_496227 OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

private noncomputable def realCoeff {k : ℕ} (f : LevelOneCuspForm k) (n : ℕ) : ℝ :=
  (fourierCoefficient f (n + 1)).re

theorem OMA.solution : OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro k f
  change ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, |realCoeff f n| ≤ A * ((n + 1 : ℕ) : ℝ) ^ k
  have h := ModularFormClass.qExpansion_isBigO (Nat.cast_nonneg k : (0 : ℤ) ≤ k) f
  rw [Subgroup.strictWidthInfty_SL2Z] at h
  obtain ⟨C, hC, hbound⟩ := h.exists_pos
  obtain ⟨L, hL⟩ := eventually_atTop.mp hbound.bound
  let V := ∑ i ∈ Finset.range L, |realCoeff f i|
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨C + V, add_pos_of_pos_of_nonneg hC hV, fun n ↦ ?_⟩
  have hp : 1 ≤ ((n + 1 : ℕ) : ℝ) ^ k := by
    apply one_le_pow₀
    exact_mod_cast (show 1 ≤ n + 1 by omega)
  by_cases hn : L ≤ n
  · have hlarge := hL (n + 1) (by omega)
    change ‖fourierCoefficient f (n + 1)‖ ≤ C * ‖((n + 1 : ℕ) : ℝ) ^ (k : ℤ)‖ at hlarge
    rw [zpow_natCast, Real.norm_of_nonneg (by positivity)] at hlarge
    exact (Complex.abs_re_le_norm _).trans (hlarge.trans (by gcongr; linarith))
  · have hsmall : |realCoeff f n| ≤ V :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (realCoeff f i))
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
    calc
      _ ≤ V := hsmall
      _ ≤ C + V := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by linarith) hp
