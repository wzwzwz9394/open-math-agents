import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

open CongruenceSubgroup
open scoped Classical

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro X G _ _ l n _ e r
  let f (g : G) : (Fin n → ZMod l) →+ (Fin n → ZMod l) :=
    e.toAddMonoidHom.comp ((r g).comp e.symm.toAddMonoidHom)
  let M (g : G) := LinearMap.toMatrix' ((f g).toZModLinearMap l)
  have coord (g : G) (x : X) : (M g).mulVec (e x) = e (r g x) := by
    unfold M
    rw [LinearMap.toMatrix'_mulVec]
    change e (r g (e.symm (e x))) = e (r g x)
    rw [e.symm_apply_apply]
  let ρ : G →* Matrix (Fin n) (Fin n) (ZMod l) :=
    { toFun := M
      map_one' := by
        apply Matrix.ext_iff_mulVec.mpr
        intro y
        obtain ⟨x, rfl⟩ := e.surjective y
        rw [coord, map_one, AddMonoid.End.one_apply, Matrix.one_mulVec]
      map_mul' := by
        intro g h
        apply Matrix.ext_iff_mulVec.mpr
        intro y
        obtain ⟨x, rfl⟩ := e.surjective y
        rw [← Matrix.mulVec_mulVec, coord, coord, coord, map_mul] <;> rfl }
  exact ⟨ρ, coord⟩
