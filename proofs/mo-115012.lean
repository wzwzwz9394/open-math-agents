import OMAStatements.S_mo_115012
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_115012.main := by
  refine ⟨fun k _ α b δ h => ?_, fun k _ α b P Q hb e f => hb ?_, fun k _ α b δ x y w h e => ?_⟩
  · have := sub_ne_zero.2 h
    refine ⟨by simp [Matrix.det_fin_two], ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply] <;> field_simp <;> ring
  · have := congrFun (congrFun f 0) 1
    rw [show !![α, 0; 0, α] = α • (1 : Matrix (Fin 2) (Fin 2) k) by ext i j; fin_cases i <;> fin_cases j <;> simp,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, e] at this
    simpa using this.symm
  · have := sub_ne_zero.2 h
    have := congrFun (congrFun e 0) 1
    simp [Matrix.mul_apply] at this
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    field_simp
    linear_combination this
