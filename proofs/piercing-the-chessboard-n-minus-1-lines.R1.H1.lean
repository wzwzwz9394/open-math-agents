import OMAReductions.R_piercing_the_chessboard_n_minus_1_lines_R1

-- Step piercing-the-chessboard-n-minus-1-lines.R1.H1: hypothesis H1 of reduction piercing-the-chessboard-n-minus-1-lines.R1
-- Credit: @Nyovelt

theorem OMA.solution : OMA.R_piercing_the_chessboard_n_minus_1_lines_R1.H1 := by
  intro n hn
  let board : Finset (ℕ × ℕ) := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
  let strip (k : ℕ) : Finset (ℕ × ℕ) :=
    board.filter fun p =>
      4 - (n : ℤ) + 3 * (k : ℤ) ≤ 2 * (p.1 : ℤ) - (p.2 : ℤ) ∧
      2 * (p.1 : ℤ) - (p.2 : ℤ) ≤ 6 - (n : ℤ) + 3 * (k : ℤ)
  let corner : Finset (ℕ × ℕ) := {(1, n - 1), (1, n), (n, 1), (n, 2)}
  let F : Finset (Finset (ℕ × ℕ)) := insert corner ((Finset.range (n - 2)).image strip)
  refine ⟨F, ?_, ?_, ?_⟩
  · calc
      F.card ≤ ((Finset.range (n - 2)).image strip).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.range (n - 2)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = n - 2 + 1 := by rw [Finset.card_range]
      _ ≤ n - 1 := by omega
  · rintro ⟨i, j⟩ hp
    have hij : (1 ≤ i ∧ i ≤ n) ∧ (1 ≤ j ∧ j ≤ n) := by
      simpa only [Finset.mem_product, Finset.mem_Icc] using hp
    by_cases h1 : i = 1 ∧ n - 1 ≤ j
    · refine ⟨corner, Finset.mem_insert_self _ _, ?_⟩
      have hj : j = n - 1 ∨ j = n := by omega
      rcases hj with rfl | rfl <;> simp [corner, h1.1]
    · by_cases h2 : i = n ∧ j ≤ 2
      · refine ⟨corner, Finset.mem_insert_self _ _, ?_⟩
        have hj : j = 1 ∨ j = 2 := by omega
        rcases hj with rfl | rfl <;> simp [corner, h2.1]
      · have hlo : 4 - (n : ℤ) ≤ 2 * (i : ℤ) - (j : ℤ) := by omega
        have hhi : 2 * (i : ℤ) - (j : ℤ) ≤ 2 * (n : ℤ) - 3 := by omega
        let m : ℕ := (2 * (i : ℤ) - (j : ℤ) - (4 - (n : ℤ))).toNat
        have hm : (m : ℤ) = 2 * (i : ℤ) - (j : ℤ) - (4 - (n : ℤ)) :=
          Int.toNat_of_nonneg (by omega)
        let k : ℕ := m / 3
        have hk : k < n - 2 := by dsimp only [k]; omega
        refine ⟨strip k,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem strip (Finset.mem_range.mpr hk)), ?_⟩
        refine Finset.mem_filter.mpr ⟨hp, ?_, ?_⟩ <;> (dsimp only [k]; omega)
  · intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS'
    · refine ⟨?_, (n : ℤ) - 2, (n : ℤ) - 1, ?_, ?_, ?_⟩
      · intro p hp
        simp only [corner, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;>
          simp only [Finset.mem_product, Finset.mem_Icc] <;> omega
      · have hA : |(n : ℤ) - 2| = (n : ℤ) - 2 := abs_of_nonneg (by omega)
        have hB : |(n : ℤ) - 1| = (n : ℤ) - 1 := abs_of_nonneg (by omega)
        omega
      · have hA : |(n : ℤ) - 2| = (n : ℤ) - 2 := abs_of_nonneg (by omega)
        have hB : |(n : ℤ) - 1| = (n : ℤ) - 1 := abs_of_nonneg (by omega)
        omega
      · have hA : |(n : ℤ) - 2| = (n : ℤ) - 2 := abs_of_nonneg (by omega)
        have hB : |(n : ℤ) - 1| = (n : ℤ) - 1 := abs_of_nonneg (by omega)
        have hval : ∀ p ∈ corner,
            ((n : ℤ) - 2) * (p.1 : ℤ) + ((n : ℤ) - 1) * (p.2 : ℤ) = (n : ℤ) ^ 2 - (n : ℤ) - 1 ∨
            ((n : ℤ) - 2) * (p.1 : ℤ) + ((n : ℤ) - 1) * (p.2 : ℤ) = (n : ℤ) ^ 2 - 2 := by
          intro p hp
          simp only [corner, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · left
            have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
            simp only [Nat.cast_one, hn1]
            ring
          · right
            simp only [Nat.cast_one]
            ring
          · left
            simp only [Nat.cast_one]
            ring
          · right
            simp only [Nat.cast_ofNat]
            ring
        intro p hp q hq
        rw [hA, hB]
        rcases hval p hp with hpv | hpv <;> rcases hval q hq with hqv | hqv <;> linarith
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hS'
      refine ⟨Finset.filter_subset _ _, 2, -1, ?_, ?_, ?_⟩
      · norm_num
      · norm_num; omega
      · intro p hp q hq
        have hp' := (Finset.mem_filter.mp hp).2
        have hq' := (Finset.mem_filter.mp hq).2
        norm_num
        omega
