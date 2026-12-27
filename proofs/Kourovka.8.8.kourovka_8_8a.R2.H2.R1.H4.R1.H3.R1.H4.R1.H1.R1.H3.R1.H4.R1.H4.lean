import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/-! Assemble a word filling from oriented conjugates of face words. -/

open private SignedWord invWord cyclicWords from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1
open private evalG from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
open private shortWords Fills fillsElement from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
  (fills_of_eval_eq)
open private FaceAllowed faceFactor from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1

-- Credit: @bigdegenenergy

private theorem fill_rotated {A : Type} (base : Set (SignedWord A))
    {r s : SignedWord A} (hs : s ∈ cyclicWords r) : Fills base {r} s 1 := by
  obtain ⟨u, v, h, rfl⟩ := hs
  have hr : Fills base {r} r 1 := Fills.newFace (Set.mem_singleton r)
  have hw : Fills base {r} (u ++ v) 1 := by
    rcases h with h | h
    · simpa only [h] using hr
    · rw [h]
      simpa only [FreeGroup.invRev, invWord, List.map_reverse] using Fills.inverse hr
  have hc := Fills.conjugate (FreeGroup.invRev u) hw
  have hmk :
      FreeGroup.mk (FreeGroup.invRev u ++ (u ++ v) ++
        FreeGroup.invRev (FreeGroup.invRev u)) = FreeGroup.mk (v ++ u) := by
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  change fillsElement base {r} 1 (FreeGroup.mk (v ++ u))
  rw [← hmk]
  exact hc

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro A G inst X B r l terms hker hall hl
  have hex : ∃ w, Fills (shortWords X B) {r} w (terms.countP fun t => t.2.1) ∧
      FreeGroup.mk w = (terms.map faceFactor).prod := by
    clear hl
    induction terms with
    | nil => exact ⟨[], Fills.empty, rfl⟩
    | cons t ts ih =>
      obtain ⟨w, hw, hprod⟩ := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      have ht := hall t (List.mem_cons_self)
      have hf : Fills (shortWords X B) {r} t.2.2 (if t.2.1 then 1 else 0) := by
        cases hb : t.2.1 with
        | false =>
          simp only [FaceAllowed, hb, Bool.false_eq_true, ↓reduceIte] at ht ⊢
          exact fills_of_eval_eq X B hker (Fills.empty (added := {r}))
            (by simpa [evalG] using ht.symm)
        | true =>
          simp only [FaceAllowed, hb, ↓reduceIte] at ht ⊢
          exact fill_rotated _ ht
      refine ⟨(t.1 ++ FreeGroup.invRev t.2.2 ++ FreeGroup.invRev t.1) ++ w,
        ?_, ?_⟩
      · have hj := Fills.join (Fills.conjugate t.1 (Fills.inverse hf)) hw
        cases hb : t.2.1 <;> simpa [hb, Nat.add_comm] using hj
      · simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, hprod,
          List.map_cons, List.prod_cons, faceFactor]
  obtain ⟨w, hw, hprod⟩ := hex
  change fillsElement (shortWords X B) {r} (terms.countP fun t => t.2.1) (FreeGroup.mk l)
  rw [hl.trans hprod.symm]
  exact hw
