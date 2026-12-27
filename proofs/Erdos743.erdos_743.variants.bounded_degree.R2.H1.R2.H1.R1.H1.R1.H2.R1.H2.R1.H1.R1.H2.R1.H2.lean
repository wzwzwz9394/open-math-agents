import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
/-! Match the removed leaves to distinct eligible residual edges. -/

-- Credit: @bigdegenenergy

open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro n ι _ R r available h
  let candidates (j : ι) : Finset (Sym2 (Fin n)) :=
    (univ.filter (fun y => R.Adj (r j) y ∧ available j y)).image (fun y => s(r j, y))
  change ∀ X : Finset ι, X.card ≤ (X.biUnion candidates).card at h
  obtain ⟨e, hei, he⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' candidates).mp h
  have hex (j : ι) : ∃ y, (R.Adj (r j) y ∧ available j y) ∧ s(r j, y) = e j := by
    obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp (he j)
    exact ⟨y, (Finset.mem_filter.mp hy).2, hyEq⟩
  choose y hy hyEq using hex
  exact ⟨y, hy, fun a b hab => hei ((hyEq a).symm.trans (hab.trans (hyEq b)))⟩
