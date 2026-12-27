import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1_H3_R1
import Mathlib

theorem OMA.solution :
    OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1_H3_R1.H1 := by
  classical
  intro K _ _ s hcard _ h0 _ ⟨hnot_nodup, a, ha, b, hb, c, hc, ha0, hb0, hc0, hab, hac, hbc⟩
  let F : Finset K := {0, a, b, c}
  have hF_sub : F ⊆ s.toFinset := by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Multiset.mem_toFinset]
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hF_card : F.card = 4 := by
    dsimp [F]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
    · simp [ha0.symm, hb0.symm, hc0.symm]
  have h4_le : 4 ≤ s.toFinset.card := by
    rw [← hF_card]
    exact Finset.card_le_card hF_sub
  have hdedup_lt : s.toFinset.card < s.card := by
    change s.dedup.card < s.card
    have hle : s.dedup.card ≤ s.card := Multiset.card_le_card (Multiset.dedup_le s)
    by_contra hge
    have heq_card : s.dedup.card = s.card := by omega
    have heq : s.dedup = s := Multiset.eq_of_le_of_card_le (Multiset.dedup_le s) (by omega)
    rw [← heq] at hnot_nodup
    exact hnot_nodup (Multiset.nodup_dedup s)
  omega
