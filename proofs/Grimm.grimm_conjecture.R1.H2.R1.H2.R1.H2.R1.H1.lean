import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @para1lel



/- # A rooted certificate for the minimal Hall obstructions in Grimm's problem -/

namespace GrimmRootedHall
open Finset
variable {V : Type*} [DecidableEq V] (A : V → Finset ℕ)

/-- Each vertex other than the root owns a separate label. From any proper root-containing
set one can reach a new owner via a label held inside the set. -/
def Rooted (T : Finset V) (r : V) (f : V → ℕ) : Prop :=
  Set.InjOn f (T.erase r) ∧ (∀ i ∈ T.erase r, f i ∈ A i) ∧
  (T.erase r).image f = T.biUnion A ∧
  ∀ Y ⊂ T, r ∈ Y → ∃ j ∈ T \ Y, f j ∈ Y.biUnion A

theorem characterization {T : Finset V} {r : V} (hr : r ∈ T) :
    ((T.biUnion A).card < T.card ∧ ∀ Y ⊂ T, Y.card ≤ (Y.biUnion A).card) ↔
      ∃ f, Rooted A T r f := by
  classical
  let B := T.erase r
  have hBT : B ⊂ T := erase_ssubset hr
  have hbc : B.card+1 = T.card := card_erase_add_one hr
  constructor
  · rintro ⟨hbad,hprop⟩
    have hhall (s : Finset B) : s.card ≤ (s.biUnion fun i => A i.val).card := by
      let Y := s.image Subtype.val
      have hsub : Y ⊆ B := by intro i hi; obtain ⟨j,_,rfl⟩ := mem_image.mp hi; exact j.property
      have h := hprop Y (Finset.ssubset_of_subset_of_ssubset hsub hBT)
      have he : Y.biUnion A = s.biUnion (fun i => A i.val) := by ext p; simp [Y]
      rw [he] at h
      simpa only [Y,card_image_of_injective _ Subtype.val_injective] using h
    obtain ⟨g,hg,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' (fun i : B => A i.val)).mp hhall
    let f (v : V) := if hv : v ∈ B then g ⟨v,hv⟩ else 0
    have hfinj : Set.InjOn f B := by
      intro i hi j hj he
      have hi' : i ∈ B := hi
      have hj' : j ∈ B := hj
      have he' : g ⟨i,hi'⟩ = g ⟨j,hj'⟩ := by simpa only [f,dif_pos hi',dif_pos hj'] using he
      exact congrArg Subtype.val (hg he')
    have hfmem (i : V) (hi : i ∈ B) : f i ∈ A i := by simpa [f,hi] using hmem ⟨i,hi⟩
    have hsub : B.image f ⊆ T.biUnion A := by
      intro p hp; obtain ⟨i,hi,rfl⟩ := mem_image.mp hp; exact mem_biUnion.mpr ⟨i,hBT.subset hi,hfmem i hi⟩
    have heq : B.image f = T.biUnion A := eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hfinj]; omega)
    refine ⟨f,hfinj,hfmem,heq,?_⟩
    intro Y hY hrY
    by_contra! hf
    have hstay : Y.biUnion A ⊆ (Y.erase r).image f := by
      intro p hp
      obtain ⟨i,hi,hip⟩ := mem_biUnion.mp hp
      have hpT : p ∈ T.biUnion A := mem_biUnion.mpr ⟨i,hY.subset hi,hip⟩
      rw [← heq] at hpT; obtain ⟨j,hj,rfl⟩ := mem_image.mp hpT
      have hjY : j ∈ Y := by by_contra hn; exact hf j (mem_sdiff.mpr ⟨hBT.subset hj,hn⟩) hp
      exact mem_image.mpr ⟨j,mem_erase.mpr ⟨(mem_erase.mp hj).1,hjY⟩,rfl⟩
    have h1 := hprop Y hY
    have h2 := (card_le_card hstay).trans card_image_le
    have h3 := card_erase_add_one hrY
    omega
  · rintro ⟨f,hinj,hm,heq,hreach⟩
    refine ⟨by rw [← heq,card_image_of_injOn hinj]; change B.card < T.card; omega,?_⟩
    intro Y hYT
    have hsub : Y.erase r ⊆ B := erase_subset_erase _ hYT.subset
    have hlabel : (Y.erase r).image f ⊆ Y.biUnion A := by
      intro p hp; obtain ⟨i,hi,rfl⟩ := mem_image.mp hp; exact mem_biUnion.mpr ⟨i,mem_of_mem_erase hi,hm i (hsub hi)⟩
    have hcard := card_image_of_injOn (hinj.mono (show (Y.erase r : Set V) ⊆ B from hsub))
    by_cases hrY : r ∈ Y
    · obtain ⟨j,hj,hpj⟩ := hreach Y hYT hrY
      obtain ⟨hjT,hjY⟩ := mem_sdiff.mp hj
      have hjB : j ∈ B := mem_erase.mpr ⟨fun he => hjY (he ▸ hrY),hjT⟩
      have hstrict : (Y.erase r).image f ⊂ Y.biUnion A := ssubset_of_subset_of_ne hlabel (by
        intro he; rw [← he] at hpj; obtain ⟨i,hi,he'⟩ := mem_image.mp hpj
        exact hjY (hinj (hsub hi) hjB he' ▸ mem_of_mem_erase hi))
      have hlt := card_lt_card hstrict
      have h := card_erase_add_one hrY
      omega
    · have h := card_le_card hlabel
      rw [hcard,erase_eq_of_notMem hrY] at h
      exact h

end GrimmRootedHall


namespace OMA.GrimmTreeOrder

/-- Each proper rooted subset can accept a new vertex whose label occurs at an earlier vertex. -/
theorem exists_rank_of_cut_growth {V : Type*} [DecidableEq V]
    (T : Finset V) (r : V) (f : V → ℕ) (A : V → Finset ℕ) (hr : r ∈ T)
    (hgrow : ∀ Y : Finset V, Y ⊂ T → r ∈ Y → ∃ j ∈ T \ Y, f j ∈ Y.biUnion A) :
    ∃ rank : V → ℕ, ∀ j ∈ T.erase r, ∃ i ∈ T, rank i < rank j ∧ f j ∈ A i := by
  let ordered (Y : Finset V) (rank : V → ℕ) : Prop :=
    ∀ j ∈ Y.erase r, ∃ i ∈ Y, rank i < rank j ∧ f j ∈ A i
  change ∃ rank, ordered T rank
  have extend : ∀ (d : ℕ) (Y : Finset V), T.card - Y.card = d → Y ⊆ T → r ∈ Y →
      (∃ rank : V → ℕ, (∀ j ∈ Y, rank j < Y.card) ∧ ordered Y rank) →
      ∃ rank, ordered T rank := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro Y hd hsub hroot ⟨rank, hbound, hordered⟩
      by_cases heq : Y = T
      · subst Y
        exact ⟨rank, hordered⟩
      have hproper := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩
      obtain ⟨j, hj, hlabel⟩ := hgrow Y hproper hroot
      obtain ⟨hjT, hjY⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨i, hiY, hlabel⟩ := Finset.mem_biUnion.mp hlabel
      let next := Function.update rank j Y.card
      have hnext : next j = Y.card := Function.update_self _ _ _
      have hkeep (k : V) (hk : k ∈ Y) : next k = rank k :=
        Function.update_of_ne (show k ≠ j from fun h => hjY (h ▸ hk)) _ _
      have hcard := Finset.card_insert_of_notMem hjY
      have hlt := Finset.card_lt_card hproper
      refine ih (T.card - (insert j Y).card) (by rw [hcard, ← hd]; omega)
        (insert j Y) rfl (Finset.insert_subset_iff.mpr ⟨hjT, hsub⟩)
        (Finset.mem_insert_of_mem hroot) ⟨next, ?_, ?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hkY
        · rw [hnext, hcard]
          omega
        · rw [hkeep k hkY, hcard]
          exact (hbound k hkY).trans (Nat.lt_succ_self _)
      · intro k hk
        obtain ⟨hkr, hk⟩ := Finset.mem_erase.mp hk
        rcases Finset.mem_insert.mp hk with rfl | hkY
        · exact ⟨i, Finset.mem_insert_of_mem hiY, by rw [hkeep i hiY, hnext]; exact hbound i hiY, hlabel⟩
        · obtain ⟨p, hpY, hlt, hlabel⟩ := hordered k (Finset.mem_erase.mpr ⟨hkr, hkY⟩)
          exact ⟨p, Finset.mem_insert_of_mem hpY, by rwa [hkeep p hpY, hkeep k hkY], hlabel⟩
  refine extend _ {r} rfl (by simpa using hr) (by simp) ⟨fun _ => 0, by simp, ?_⟩
  simp [ordered]

end OMA.GrimmTreeOrder


theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro k A T r hr hbad hproper
  obtain ⟨f,hinj,hm,heq,hgrow⟩ := (GrimmRootedHall.characterization A hr).mp ⟨hbad,hproper⟩
  obtain ⟨rank,hparents⟩ := OMA.GrimmTreeOrder.exists_rank_of_cut_growth T r f A hr hgrow
  exact ⟨f,rank,hinj,heq,fun j hj => ⟨hm j hj,hparents j hj⟩⟩
