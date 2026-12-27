import OMAReductions.R_mo_156301_R1_H1_R1

open Filter

theorem OMA.solution : OMA.R_mo_156301_R1_H1_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro cell t x hx
    refine Eventually.of_forall (fun N => lt_of_lt_of_le hx ?_)
    positivity
  · intro B t x hB1 hxt hx0
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have ht1 : 1 ≤ t := by
      by_contra ht0
      have htz : t = 0 := by omega
      rw [htz] at hxt
      simp at hxt
      linarith
    have hgap : 0 < (t : ℝ) / (B : ℝ) - x := sub_pos.mpr hxt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hgap
    refine ⟨ht1, k + 1, by omega, ?_⟩
    intro c N hN1 hineq
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hm_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcast : ((((k + 1) * t * N : ℕ)) : ℝ) <
        ((((k + 1) * B * c + B * N : ℕ)) : ℝ) := by exact_mod_cast hineq
    push_cast at hcast hk
    have hdiv1 : (t : ℝ) / (B : ℝ) - 1 / ((k : ℝ) + 1) < (c : ℝ) / (N : ℝ) := by
      rw [div_sub_div _ _ (ne_of_gt hB_pos) (ne_of_gt hm_pos), div_lt_div_iff₀ (mul_pos hB_pos hm_pos) hN_pos]
      nlinarith
    linarith
