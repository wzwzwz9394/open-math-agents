import OMAReductions.R_oeis_a084761_R1

-- Step oeis-a084761.R1.H2: hypothesis H2 of reduction oeis-a084761.R1
-- Credit: @taylorcjensen
-- Greedy formulation by @prbuckley; reduction and seed observation by @TheBeems.

open OMA.S_oeis_a084761

theorem OMA.solution : OMA.R_oeis_a084761_R1.H2 := by
  intro a ha r hr n hn hp
  by_cases used : ∃ k, 3 ≤ k ∧ k < n ∧ gapRatio a k = r
  · exact Or.inr used
  left
  obtain ⟨h₁, h₂, h₃, _, inc, ratios, _, greedy⟩ := ha
  obtain ⟨_, hdvd, hd⟩ := ratios n hn
  have hinc := inc (n - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hinc
  refine ⟨Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hinc) hdvd) hd, ?_⟩
  rcases eq_or_lt_of_le hn with h | h
  · -- The seed has ratio two. The only smaller positive multiplier gives four.
    subst n
    change (a 3 - a 2) / (a 2 - a 1) ≤ r
    rw [h₃, h₂, h₁]
    change 2 ≤ r
    by_contra hlt
    have hr1 : r = 1 := by omega
    change (a 2 + r * (a 2 - a 1)).Prime at hp
    rw [hr1, h₂, h₁] at hp
    exact (by decide : ¬ Nat.Prime 4) hp
  · -- An unused multiplier gives an admissible candidate, so it cannot come earlier.
    have bound : a n ≤ a (n - 1) + r * (a (n - 1) - a (n - 2)) := by
      apply le_of_not_gt
      intro smaller
      apply greedy n _ h hp (Nat.lt_add_of_pos_right (Nat.mul_pos hr hd)) smaller
      rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel r hd]
      refine ⟨Nat.dvd_mul_left _ _, hd, ?_⟩
      intro k hk hkn heq
      exact used ⟨k, hk, hkn, heq.symm⟩
    unfold gapRatio
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm]
    exact Nat.sub_le_iff_le_add'.mpr bound
