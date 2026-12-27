import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Credit: @bigdegenenergy

open Finset SimpleGraph Arxiv.«2607.06396»
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
open scoped Classical

section

variable {V : Type} [DecidableEq V]

private def EvenAt (S : Finset (Sym2 V)) : Prop :=
  ∀ v, Even (S.filter (v ∈ ·)).card

end

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro V _ _ G _ α F S hsets hcov hbudget
  classical
  have lift (I : Finset α) (hI : ∀ i ∈ I, S i ⊆ G.edgeFinset ∧ EvenAt (S i)) :
      ∃ C : Multiset (Cycle G),
        (∀ i ∈ I, ∀ e ∈ S i, ∃ c ∈ C, e ∈ c.edges) ∧
        totalLength C ≤ ∑ i ∈ I, (S i).card := by
    induction I using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | @insert a I ha ih =>
      obtain ⟨hsub, hev⟩ := hI a (mem_insert_self _ _)
      obtain ⟨A, hA, hAlen⟩ :=
        OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover
          G (S a) hsub hev
      obtain ⟨C, hC, hClen⟩ := ih (fun i hi => hI i (mem_insert_of_mem hi))
      refine ⟨A + C, ?_, ?_⟩
      · intro i hi e he
        rcases mem_insert.mp hi with rfl | hi
        · obtain ⟨c, hc, hed⟩ := hA e he
          exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hed⟩
        · obtain ⟨c, hc, hed⟩ := hC i hi e he
          exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hed⟩
      · rw [totalLength_add, sum_insert ha]
        exact Nat.add_le_add hAlen hClen
  obtain ⟨C, hC, hlen⟩ := lift F hsets
  refine ⟨C, ?_, (Nat.mul_le_mul_left 5 hlen).trans hbudget⟩
  intro e he
  obtain ⟨i, hi, hes⟩ := hcov e he
  exact hC i hi e hes
