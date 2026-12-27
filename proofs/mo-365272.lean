import OMAStatements.S_mo_365272
import Mathlib

open OMA.S_mo_365272 in
theorem OMA.solution : type_of% @OMA.S_mo_365272.main := by
  refine ⟨fun n A dA B dB h => ?_, ?_, ?_, ?_,
    fun c k => Complex.exp_eq_exp_iff_exists_int.2 ⟨k, by simp; ring⟩⟩
  · -- (1) expand the cubic in t, differentiate termwise at 0, then identify the cyclic traces
    simp (disch := fun_prop) [csPoly, add_mul, mul_add, h, ← mul_assoc, Matrix.trace_mul_cycle A]
    ring
  -- (2)-(4) the su(2) identities, checked entry by entry
  and_intros
  all_goals (try ext i j; fin_cases i, j) <;>
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> simp [su2T1, su2T2, su2T3] <;> ring
