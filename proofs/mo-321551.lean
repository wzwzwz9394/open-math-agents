import OMAStatements.S_mo_321551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321551.main := by
  intro L _ ρ hρ hmod x y z hxz
  have h1 : x ⊓ (y ⊓ z) = x ⊓ y := by rw [inf_comm y z, ← inf_assoc, inf_eq_left.2 hxz]
  have h2 : x ⊔ y ⊔ z = y ⊔ z := by rw [sup_comm x y, sup_assoc, sup_eq_right.2 hxz]
  have := hmod x (y ⊓ z)
  have := hmod (x ⊔ y) z
  have := hmod x y
  have := hmod y z
  by_contra hne
  exact (hρ ((le_inf (sup_le_sup_left inf_le_left x) (sup_le hxz inf_le_right)).lt_of_ne hne)).ne
    (by simp only [h1, h2] at *; linarith)
