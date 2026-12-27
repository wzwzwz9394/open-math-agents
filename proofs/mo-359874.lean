import OMAStatements.S_mo_359874
import Mathlib
open OMA.S_mo_359874

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359874.main) := by
  intro h
  have s (c : ℝ) : Scale fun x => Real.exp (c * Real.sin x) :=
    ⟨by fun_prop, fun x => by simp, fun x => Real.exp_pos _⟩
  have hd := h _ _ _ (s 0) (s 1) (s (-1)) (fun x => by simpa [← Real.exp_add] using hasDerivAt_const x (1 : ℝ)) 0
  simp at hd
  have := hd.unique (Real.hasDerivAt_sin 0).exp
  simp at this
