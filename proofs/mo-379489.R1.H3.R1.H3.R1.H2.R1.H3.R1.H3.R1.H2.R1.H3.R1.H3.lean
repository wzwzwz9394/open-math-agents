import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
  classical
  intro α R hrefl hsym _ T D hD
  induction T using Finset.strongInductionOn
  rename_i T ih
  intro hbound
  rcases T.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨∅, by simp⟩
  let U := T.filter fun q => ¬ R p q
  have hlt : U ⊂ T := Finset.filter_ssubset.mpr ⟨p, hp, not_not.mpr (hrefl p)⟩
  obtain ⟨S, hS, hsize, hind⟩ := ih U hlt fun q hq =>
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hlt.1))).trans
      (hbound q (hlt.1 hq))
  have hnot (q) (hq : q ∈ S) := (Finset.mem_filter.mp (hS hq)).2
  refine ⟨insert p S, Finset.insert_subset_iff.mpr ⟨hp, hS.trans hlt.1⟩, ?_, ?_⟩
  · have heq : ((T.filter (R p)).card : ℝ) + U.card = T.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := T) (R p)
    rw [Finset.card_insert_of_notMem (fun h => hnot p h (hrefl p))]
    push_cast
    linarith [hbound p hp]
  · intro q hq r hr hne
    rcases Finset.mem_insert.mp hq with rfl | hqS <;>
      rcases Finset.mem_insert.mp hr with rfl | hrS
    · exact (hne rfl).elim
    · exact hnot _ hrS
    · exact fun h => hnot _ hqS (hsym h)
    · exact hind _ hqS _ hrS hne
