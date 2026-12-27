import OMAReductions.R_Erdos722_erdos_722_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos722_erdos_722_R1_H1_R1.H3 := by
  intro n k r U ID BD a b hab
  obtain ⟨hsize, hcover, honce⟩ := hab
  refine ⟨fun B ↦ if B ∈ b then 1 else 0, ?_⟩
  intro A hA
  have hcard : A.card = r := (mem_powersetCard.mp hA).2
  have heq : ((U k).filter fun B ↦ A ⊆ B).filter (fun B ↦ B ∈ b) =
      b.filter (fun B ↦ A ∈ B.powersetCard r) := by
    ext B
    by_cases hb : B ∈ b
    · simp [U, mem_powersetCard, hb, hsize B hb, hcard]
    · simp [hb]
  rw [← sum_filter, ← sum_filter, heq, sum_const, nsmul_eq_mul, mul_one]
  by_cases ha : A ∈ a
  · rw [honce A ha, if_pos ha, Nat.cast_one]
  · have hempty : (b.filter fun B ↦ A ∈ B.powersetCard r) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro B hB
      obtain ⟨hb, hAB⟩ := mem_filter.mp hB
      exact ha (hcover B hb hAB)
    rw [hempty, card_empty, Nat.cast_zero, if_neg ha]
