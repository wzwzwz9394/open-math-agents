import OMAStatements.S_mo_479825
open Finset Matrix
-- Expand the product with prod_add and regroup the count exponents with prod_fiberwise, termwise.

open OMA.S_mo_479825

theorem OMA.solution : type_of% @OMA.S_mo_479825.main := by
  classical
  intro K _ n t x lam hx
  unfold hallLittlewood weyl
  congr 2
  simp_rw [sub_eq_neg_add, prod_add, det_apply', mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A hA => sum_congr rfl fun σ _ => ?_
  simp only [of_apply, zpow_add₀ (hx _), zpow_natCast, prod_mul_distrib, count, ← prod_const,
    prod_fiberwise', apply_ite, prod_ite, filter_mem_eq_inter,
    inter_eq_right.2 (mem_powerset.1 hA), filter_notMem_eq_sdiff, ← neg_mul]
  ring
