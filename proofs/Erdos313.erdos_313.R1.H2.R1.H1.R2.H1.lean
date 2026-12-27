import OMAReductions.R_Erdos313_erdos_313_R1_H2_R1_H1_R2

-- Step: the witness P = {2, 3, 7, 43}. Each prime divides the product of the other three plus one
-- (3 * 7 * 43 + 1 = 904, 2 * 7 * 43 + 1 = 603 = 3 * 201, 2 * 3 * 43 + 1 = 259 = 7 * 37,
-- 2 * 3 * 7 + 1 = 43), and 1/2 + 1/3 + 1/7 + 1/43 = 1805/1806 < 3/2.

theorem OMA.solution : OMA.R_Erdos313_erdos_313_R1_H2_R1_H1_R2.H1 := by
  refine ⟨{2, 3, 7, 43}, by decide, ?_, by decide, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  · norm_num [Finset.sum_insert]
