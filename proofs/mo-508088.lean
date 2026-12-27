import OMAStatements.S_mo_508088
import Mathlib

open OMA.S_mo_508088 in
theorem OMA.solution : type_of% @OMA.S_mo_508088.main := by
  intro n
  refine ⟨⟨rfl, (if_neg ·)⟩, fun h => if_neg (by omega), rfl,
    by unfold piTOPPLOrder piPLOOrder; aesop, ?_, by norm_num, by decide, by decide, ?_⟩ <;>
  norm_num [bPOrder, piPLOOrder, bernQ, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Nat.choose]
