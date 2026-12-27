import OMAStatements.S_mo_304014
import Mathlib

open OMA.S_mo_304014

private def e0 : BeilinsonKoszulDual ℂ 1 :=
  ⟨!![1, 0; 0, 0], fun i j => by
    fin_cases i <;> fin_cases j <;> simp [exteriorPiece, Submodule.one_eq_span]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304014.main) := by
  intro h
  obtain ⟨e, he⟩ := h 1 le_rfl
  have := he 0 e0 fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [e0]
  simp [exteriorPiece, Submodule.one_eq_span, Submodule.mem_span_singleton] at this
  obtain ⟨c, hc⟩ := this
  rw [← Algebra.algebraMap_eq_smul_one] at hc
  have hcc : c * c = c := (ExteriorAlgebra.algebraMap_leftInverse (Fin 2 → ℂ)).injective (by
    rw [map_mul, hc, ← map_mul]
    congr 1
    exact Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [e0, Matrix.mul_apply]))
  have h01 : c = 0 ∨ c = 1 := by
    simpa [sub_eq_zero] using mul_eq_zero.1 (show c * (c - 1) = 0 by linear_combination hcc)
  rcases h01 with rfl | rfl <;> simp at hc
  · simpa [e0] using congr_arg (fun M : BeilinsonKoszulDual ℂ 1 => M.1 0 0) ((map_eq_zero_iff e e.injective).1 hc.symm)
  · simpa [e0] using congr_arg (fun M : BeilinsonKoszulDual ℂ 1 => M.1 1 1) ((map_eq_one_iff e e.injective).1 hc.symm)
