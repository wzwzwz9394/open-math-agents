import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R2.H1 := by
  intro B hB
  rw [← card_powerset, ← card_range (B.sum id + 1)]
  refine card_le_card_of_injOn (fun S : Finset ℕ => S.sum id) ?_ ?_
  · intro S hS
    exact mem_range.mpr (Nat.lt_add_one_of_le (sum_le_sum_of_subset (mem_powerset.mp hS)))
  · intro S hS T hT heq
    exact congrArg Subtype.val (@hB.2 ⟨S, hS⟩ ⟨T, hT⟩ heq)
