import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Credit: @damred
-- Source: https://mathoverflow.net/questions/198749
theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  constructor
  · intro p hp
    simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, List.mem_range]
    refine ⟨hp.two_le, ?_⟩
    intro d hd
    by_cases h : d < 2
    · exact Or.inl h
    · refine Or.inr ?_
      intro he
      have hlt : Nat.sqrt p < p := Nat.sqrt_lt.mpr (by nlinarith [hp.two_le])
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he) with h1 | h2 <;> omega
  · intro n k hk tc tc3 i hi
    by_cases h : i < 7 * k
    · have step (r : ℕ) (hr : r < 7) :
          tc (7 * (i / 7) + r) = 7 * (i / 7) + (r + 1) % 7 := by
        dsimp only [tc]
        split_ifs <;> omega
      have iter (u : ℕ) : tc^[u] i = 7 * (i / 7) + (i % 7 + u) % 7 := by
        induction u with
        | zero =>
          rw [Function.iterate_zero_apply]
          omega
        | succ u ih =>
          rw [Function.iterate_succ_apply', ih, step _ (Nat.mod_lt _ (by decide : 0 < 7))]
          omega
      change tc^[1] i < n ∧ tc^[7] i = i ∧ tc^[3] i = tc3 i
      rw [iter 1, iter 7, iter 3]
      simp only [tc3, if_pos h]
      omega
    · have fixed : tc i = i := by simp [tc, h]
      simp [Function.iterate_fixed fixed, fixed, tc3, h, hi]
