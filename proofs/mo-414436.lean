import OMAStatements.S_mo_414436
import Mathlib

-- Credit: @maymeridian
-- Source: https://mathoverflow.net/a/414469
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/447152b4aa91eab81d9c0c4500b5966fdbc4d8f8/proofs/mo-414436.lean

open OMA.S_mo_414436

theorem OMA.solution : type_of% @OMA.S_mo_414436.main := by
  intro K _ s a q x ha h _ _ hx
  have := sub_ne_zero.mpr h
  have := sub_ne_zero.mpr h.symm
  constructor
  · intro f
    simp only [hecke, map_mul, map_inv₀]
    field_simp
    ring
  · intro u v w e
    specialize e 1
    simp [hecke, show 1 - a⁻¹ = (a - 1) / a by field_simp] at e
    field_simp at e
    grind
