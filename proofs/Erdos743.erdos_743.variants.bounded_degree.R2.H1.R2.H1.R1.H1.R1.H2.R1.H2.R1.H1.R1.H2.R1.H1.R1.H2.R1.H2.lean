import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro J E _ _ L w hw0 hs hr hc
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp
  intro X
  let U := X.biUnion L
  have row (j : J) (hj : j ∈ X) : ∑ e ∈ U, w j e = 1 := by
    rw [← hr j]
    apply sum_subset (subset_univ U)
    intro e _ he
    exact hs j e (fun h => he (mem_biUnion.mpr ⟨j, hj, h⟩))
  have col (e : E) : ∑ j ∈ X, w j e ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun j _ _ => hw0 j e)).trans (hc e)
  have hcard : (X.card : ℚ) ≤ U.card := by
    calc
      (X.card : ℚ) = ∑ j ∈ X, (1 : ℚ) := by simp
      _ = ∑ j ∈ X, ∑ e ∈ U, w j e :=
        sum_congr rfl (fun j hj => (row j hj).symm)
      _ = ∑ e ∈ U, ∑ j ∈ X, w j e := sum_comm
      _ ≤ ∑ e ∈ U, (1 : ℚ) := sum_le_sum (fun e _ => col e)
      _ = U.card := by simp
  exact_mod_cast hcard
