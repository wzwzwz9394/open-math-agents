import OMAReductions.R_oeis_a139772_R1_H2_R1
import Mathlib

open OMA.S_oeis_a139772

theorem OMA.solution : OMA.R_oeis_a139772_R1_H2_R1.H1 := by
  dsimp only [OMA.R_oeis_a139772_R1_H2_R1.H1]
  rintro ⟨m₀, hm₀, hlo⟩ ⟨u, hu1, huhi, hub⟩
  let S : Set ℝ := (fun m : ℕ => Real.log (a m) / (m : ℝ) ^ 2) '' Set.Ioi 0
  have hu_pos : (0 : ℝ) < u := by linarith
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu1
  have hupper_S : ∀ x ∈ S, x ≤ Real.log u := by
    rintro _ ⟨m, hm, rfl⟩
    dsimp only []
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      positivity
    rcases eq_or_lt_of_le (Nat.zero_le (a m)) with ha0 | hapos
    · rw [← ha0, Nat.cast_zero, Real.log_zero, zero_div]
      exact le_of_lt hlogu_pos
    · have haR : (0 : ℝ) < (a m : ℝ) := Nat.cast_pos.mpr hapos
      have hlog_le : Real.log (a m : ℝ) ≤ Real.log (u ^ (m ^ 2)) :=
        Real.log_le_log haR (hub m hm)
      rw [Real.log_pow, Nat.cast_pow] at hlog_le
      exact (div_le_iff₀ hm_pos).mpr (by linarith)
  have hbdd : BddAbove S := ⟨Real.log u, hupper_S⟩
  have hm₀_mem : Real.log (a m₀ : ℝ) / (m₀ : ℝ) ^ 2 ∈ S := ⟨m₀, hm₀, rfl⟩
  have hc_pos : (0 : ℝ) < (4.1691 : ℝ) ^ (m₀ ^ 2) := by positivity
  have ha₀_pos : (0 : ℝ) < (a m₀ : ℝ) := lt_trans hc_pos hlo
  have hm₀_sq_pos : (0 : ℝ) < (m₀ : ℝ) ^ 2 := by
    have : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
    positivity
  have hlog_lo : Real.log 4.1691 < Real.log (a m₀ : ℝ) / (m₀ : ℝ) ^ 2 := by
    have hlt := Real.log_lt_log hc_pos hlo
    rw [Real.log_pow, Nat.cast_pow] at hlt
    exact (lt_div_iff₀ hm₀_sq_pos).mpr (by linarith)
  have hbulk_gt : Real.log 4.1691 < sSup S := lt_of_lt_of_le hlog_lo (le_csSup hbdd hm₀_mem)
  have hbulk_le : sSup S ≤ Real.log u := csSup_le ⟨_, hm₀_mem⟩ hupper_S
  constructor
  · calc
      (4.1691 : ℝ) = Real.exp (Real.log 4.1691) := (Real.exp_log (by norm_num)).symm
      _ < Real.exp (sSup S) := Real.exp_lt_exp.mpr hbulk_gt
  · calc
      Real.exp (sSup S) ≤ Real.exp (Real.log u) := Real.exp_le_exp.mpr hbulk_le
      _ = u := Real.exp_log hu_pos
      _ < 4.1739 := huhi
