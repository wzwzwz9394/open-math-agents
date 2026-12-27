import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1
-- Credit: @bigdegenenergy
import Mathlib

-- Credit: @xterLeVrai
-- Original proof: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1.H2 := by
  intro d m b hd _ h
  have hb : b % 2 = 1 := by
    by_contra hn
    have h₁ : d ^ 3 % 2 = 1 := by rw [Nat.pow_mod, show d % 2 = 1 by omega]
    have h₂ : b ^ 2 % 2 = 0 := by rw [Nat.pow_mod, show b % 2 = 0 by omega]
    have hmod := congrArg (· % 2) h
    simp [Nat.add_mod, Nat.mul_mod, h₁, h₂] at hmod
  obtain ⟨a, ha⟩ : ∃ a : ℤ, 2 * a + b = d := ⟨((d : ℤ) - b) / 2, by omega⟩
  refine ⟨a, ha, ?_⟩
  zify at h
  apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
  linear_combination h + (d : ℤ) * (2 * a + b + d) * ha
