import OMAReductions.R_oeis_a070831_R1

open OMA.S_oeis_a070831

theorem OMA.solution : OMA.R_oeis_a070831_R1.H1 := by
  have hlt100 : ∀ p ∈ Finset.range 100, ¬ ((Nat.digits 10 p).reverse = Nat.digits 10 p ∧ (Nat.digits 10 p).sum = 11) := by
    decide
  refine ⟨fun p hp hmem => hlt100 p (Finset.mem_range.mpr hp) ⟨hmem.2.1, hmem.2.2⟩,
    ⟨⟨by norm_num, by decide, by decide⟩,
     ⟨by norm_num, by decide, by decide⟩,
     ⟨by norm_num, by decide, by decide⟩⟩,
    fun hunb ⟨B, hB⟩ => ?_⟩
  obtain ⟨p, hgt, hp⟩ := hunb (max B 13331) (Nat.le_max_right B 13331)
  have hBp : B < p := lt_of_le_of_lt (Nat.le_max_left B 13331) hgt
  have hle : p ≤ B := hB hp
  omega
