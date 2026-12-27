import OMAReductions.R_oeis_a284187_R1_H2_R1_H1_R1

-- Credit: @damred
-- Source: https://oeis.org/A284187 (Anton Mosunov)
open Finset

theorem OMA.solution : OMA.R_oeis_a284187_R1_H2_R1_H1_R1.H1 := by
  intro w x t ht
  have bound (m : ℕ) :
      |(if 0 < w m then (1 : ℝ) else 0) - (w m : ℝ) / (w m + t)| ≤ t := by
    by_cases hw : 0 < w m
    · have h1 : (1 : ℝ) ≤ (w m : ℝ) := by exact_mod_cast (show 1 ≤ w m from hw)
      have hd : (0 : ℝ) < (w m : ℝ) + t := by positivity
      have he : 1 - (w m : ℝ) / (w m + t) = t / (w m + t) := by
        field_simp <;> ring
      rw [if_pos hw, he, abs_of_pos (div_pos ht hd)]
      exact div_le_self ht.le (by linarith)
    · have hz : w m = 0 := by omega
      simpa [hz] using ht.le
  have hc : (((range (x+1)).filter (fun m => 0 < w m)).card : ℝ) =
      ∑ m ∈ range (x+1), if 0 < w m then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp
  rw [hc, ← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ range (x+1), t := sum_le_sum (fun m _ => bound m)
    _ = _ := by simp
