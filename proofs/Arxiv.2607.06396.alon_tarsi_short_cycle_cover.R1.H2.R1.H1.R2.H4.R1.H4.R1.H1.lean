import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1

-- Credit: @benfavre

/-! Apply the even-set cycle decomposition to each of the five covering edge sets. -/

-- Credit: @bigdegenenergy

open Finset SimpleGraph Arxiv.«2607.06396»
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1.H1 := by
  intro V _ _ G _ h
  classical
  obtain ⟨S, hS, hev, hcov, hbudget⟩ := h
  have combine (I : Finset (Fin 5)) :
      ∃ C : Multiset (Cycle G), (∀ i ∈ I, ∀ e ∈ S i, ∃ c ∈ C, e ∈ c.edges) ∧
        totalLength C ≤ ∑ i ∈ I, (S i).card := by
    induction I using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | @insert i I hi ih =>
      obtain ⟨D, hD, hDlen⟩ := ih
      obtain ⟨A, hA, hAlen⟩ := even_set_cover G (S i) (hS i) (hev i)
      refine ⟨A + D, ?_, ?_⟩
      · intro j hj e he
        rcases Finset.mem_insert.mp hj with rfl | hj
        · obtain ⟨c, hc, hce⟩ := hA e he
          exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hce⟩
        · obtain ⟨c, hc, hce⟩ := hD j hj e he
          exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hce⟩
      · rw [totalLength_add, Finset.sum_insert hi]
        exact Nat.add_le_add hAlen hDlen
  obtain ⟨C, hC, hlen⟩ := combine Finset.univ
  refine ⟨C, ?_, (totalLength_le_seven_fifths_iff G C).mpr (by omega)⟩
  intro e he
  obtain ⟨i, hi⟩ := hcov e he
  exact hC i (Finset.mem_univ i) e hi
