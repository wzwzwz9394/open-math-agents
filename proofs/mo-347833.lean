import OMAStatements.S_mo_347833
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347833.main := by
  intro ε hε hε1 φ₁ φ₂ K hsum hz1 hz2 hL
  have hm : -ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hp : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hd := hL.dist_le_mul _ hm _ hp
  have : φ₁ (-ε) = 1 := by linarith [hsum _ hm, hz2 _ hm le_rfl]
  rw [Real.dist_eq, Real.dist_eq, hz1 ε hp le_rfl, this, abs_of_neg (by linarith : -ε - ε < 0)] at hd
  rw [div_le_iff₀ (by positivity)]
  norm_num at hd
  linarith
