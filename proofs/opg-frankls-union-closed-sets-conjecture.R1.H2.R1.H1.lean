import OMAReductions.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1
import Mathlib
open Finset

/-!
Frankl's conjecture for union- and intersection-closed families (`H1` of
`opg-frankls-union-closed-sets-conjecture.R1.H2.R1`).

Pick a nonempty member `A ∈ F` of minimum cardinality and any `x ∈ A`. Every
`S ∈ F` with `x ∉ S` is disjoint from `A` (otherwise `S ∩ A` would be a
nonempty member of `F` strictly contained in `A`, contradicting minimality),
so `S ↦ S ∪ A` injects `{S ∈ F | x ∉ S}` into `{S ∈ F | x ∈ S}`.
-/

theorem OMA.solution : OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1.H1 := by
  intro α _ F hne huc _ hinter
  let Fne := F.filter Finset.Nonempty
  have hFne : Fne.Nonempty := by
    rcases hne with ⟨A, hAF, hAne⟩
    exact ⟨A, mem_filter.mpr ⟨hAF, hAne⟩⟩
  obtain ⟨A, hAFne, hAmin⟩ := exists_min_image Fne card hFne
  rw [mem_filter] at hAFne
  rcases hAFne with ⟨hAF, hAne⟩
  rcases hAne with ⟨x, hxA⟩
  refine ⟨x, ?_⟩
  have hsum := card_filter_add_card_filter_not (s := F) (x ∈ ·)
  have hdisj : ∀ S ∈ F, x ∉ S → Disjoint S A := by
    intro S hSF hxS
    by_contra hnd
    rw [not_disjoint_iff] at hnd
    rcases hnd with ⟨y, hyS, hyA⟩
    have hinter_mem : S ∩ A ∈ Fne :=
      mem_filter.mpr ⟨hinter S hSF A hAF, ⟨y, mem_inter.mpr ⟨hyS, hyA⟩⟩⟩
    have hle := hAmin (S ∩ A) hinter_mem
    have hsub : S ∩ A ⊆ A.erase x :=
      subset_erase.mpr ⟨inter_subset_right, fun h => hxS (mem_inter.mp h).1⟩
    have hlt := card_le_card hsub
    have her : (A.erase x).card = A.card - 1 := card_erase_of_mem hxA
    have hpos : 0 < A.card := card_pos.mpr ⟨x, hxA⟩
    omega
  have hle : (F.filter (x ∉ ·)).card ≤ (F.filter (x ∈ ·)).card := by
    refine card_le_card_of_injOn (· ∪ A) (fun S hS => ?_) fun S hS T hT h => ?_
    · rw [mem_coe, mem_filter] at hS ⊢
      exact ⟨huc S hS.1 A hAF, mem_union_right S hxA⟩
    · rw [mem_coe, mem_filter] at hS hT
      have hs := hdisj S hS.1 hS.2
      have ht := hdisj T hT.1 hT.2
      rw [← union_sdiff_cancel_right (s := S) (t := A) hs,
        ← union_sdiff_cancel_right (s := T) (t := A) ht]
      exact congrArg (· \ A) h
  omega
