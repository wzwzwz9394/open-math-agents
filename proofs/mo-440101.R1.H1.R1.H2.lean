import OMAReductions.R_mo_440101_R1_H1_R1
import Mathlib

-- Credit: @MonMothma1ABY
-- Credit: @xterLeVrai (shortening)

theorem OMA.solution : OMA.R_mo_440101_R1_H1_R1.H2 := by
  classical
  intro G _ hfin generated a hwf H hH
  by_contra ha
  -- Well-founded induction rules out every list contained in H, including [].
  refine hwf.induction (C := fun l => (∀ y ∈ l, y ∈ H) → False) [] ?_ (by simp)
  intro l ih hl
  have : Finite (generated l) := hfin _ ⟨l.toFinset, by simp [generated]⟩
  obtain ⟨x, hx⟩ := Monoid.exponent_eq_zero_iff_forall.mp hH _
    (Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := generated l)))
  have hn : ∀ y ∈ x.val :: l, y ∈ H := List.forall_mem_cons.mpr ⟨x.property, hl⟩
  have hle : generated (x.val :: l) ≤ H := (Subgroup.closure_le (K := H)).mpr fun y hy => hn y hy
  exact ih _ ⟨x, rfl, fun h => hx (Subtype.ext h), fun h => ha (hle h)⟩ hn
