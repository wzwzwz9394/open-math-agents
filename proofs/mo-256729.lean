import OMAStatements.S_mo_256729

open Finset

-- Shortens the clamp argument in #88819, following Genbox's solution in #27146.
theorem OMA.solution : type_of% @OMA.S_mo_256729.main := by
  intro m n A b
  rw [OMA.S_mo_256729.hasSolution, decide_eq_true_eq, iff_comm, and_self]
  refine ⟨fun ⟨x, h⟩ => ⟨_, h⟩, fun ⟨x, h⟩ => ⟨fun j => Fin.clamp (x j) _, fun i =>
    (sum_congr rfl fun j _ => ?_).trans (h i)⟩⟩
  -- Every summand is bounded by its row sum, and every row sum by the total.
  have L {k} (f : Fin k → ℕ) j := single_le_sum (f := f) (by simp) (mem_univ j)
  have := L (fun j => A i j * x j) j
  have := L b i
  -- A successor coefficient contributes at least x j, so only zero terms can change inputs.
  simp
  cases H : A i j <;> grind
