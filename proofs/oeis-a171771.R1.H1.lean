import OMAReductions.R_oeis_a171771_R1

open OMA.S_oeis_a171771

private lemma mod5_dvd (n : ℕ) (h : n % 5 = 3) :
    (5 : ℤ) ∣ (n : ℤ) ^ 6 - ((n : ℤ) + 1) ^ 5 := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, n = 5 * q + 3 := ⟨n / 5, by have := Nat.div_add_mod n 5; omega⟩
  subst hq
  push_cast
  exact ⟨3125 * (q : ℤ) ^ 6 + 10625 * (q : ℤ) ^ 5 + 14375 * (q : ℤ) ^ 4 +
    9500 * (q : ℤ) ^ 3 + 2875 * (q : ℤ) ^ 2 + 178 * (q : ℤ) - 59, by ring⟩

theorem OMA.solution : OMA.R_oeis_a171771_R1.H1 := by
  refine ⟨fun n hn3 => ?_, mod5_dvd, ⟨by norm_num, 4, by norm_num⟩,
    fun hunb => Set.infinite_of_forall_exists_gt (fun N => ?_)⟩
  · have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num
  · obtain ⟨n, p, hgt, _, hp, heq⟩ := hunb (max N 8) (Nat.le_max_right N 8)
    have hNn : N < n := lt_of_le_of_lt (Nat.le_max_left N 8) hgt
    have hn8 : 8 < n := lt_of_le_of_lt (Nat.le_max_right N 8) hgt
    have hp_gt : (N : ℤ) < (p : ℤ) := by
      rw [heq]
      set x : ℤ := (n : ℤ) - 9
      have hx : 0 ≤ x := by simp [x]; omega
      have hpoly : (n : ℤ) ^ 6 - ((n : ℤ) + 1) ^ 5 =
          x ^ 6 + 53 * x ^ 5 + 1165 * x ^ 4 + 13580 * x ^ 3 + 88415 * x ^ 2 + 304294 * x + 431441 := by
        simp only [x]; ring
      have hpos_x : 0 ≤ x ^ 6 + 53 * x ^ 5 + 1165 * x ^ 4 + 13580 * x ^ 3 + 88415 * x ^ 2 + 304293 * x := by
        positivity
      have hNx : (N : ℤ) < x + 431441 := by simp [x]; omega
      linarith
    exact ⟨p, ⟨hp, n, heq⟩, by exact_mod_cast hp_gt⟩
