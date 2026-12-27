import OMAReductions.R_Erdos567_erdos_567_parts_i_R1_H2_R1

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_i_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos567_erdos_567_parts_i_R1_H2_R1.H1
  intro edges n H hi
  let E := univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)
  have cover : univ ⊆ E.image Prod.fst ∪ E.image Prod.snd := by
    intro v _
    obtain ⟨w, hvw⟩ := hi v
    rcases lt_or_gt_of_ne hvw.ne with h | h
    · exact mem_union.mpr (.inl (mem_image.mpr
        ⟨(v, w), mem_filter.mpr ⟨mem_univ _, h, hvw⟩, rfl⟩))
    · exact mem_union.mpr (.inr (mem_image.mpr
        ⟨(w, v), mem_filter.mpr ⟨mem_univ _, h, hvw.symm⟩, rfl⟩))
  calc
    n = (univ : Finset (Fin n)).card := by simp
    _ ≤ (E.image Prod.fst ∪ E.image Prod.snd).card := card_le_card cover
    _ ≤ (E.image Prod.fst).card + (E.image Prod.snd).card := card_union_le _ _
    _ ≤ E.card + E.card := Nat.add_le_add card_image_le card_image_le
    _ = 2 * E.card := (two_mul _).symm
