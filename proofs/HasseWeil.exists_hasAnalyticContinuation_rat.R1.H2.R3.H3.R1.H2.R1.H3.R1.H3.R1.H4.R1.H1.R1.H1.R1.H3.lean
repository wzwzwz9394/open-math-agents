import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Coisotropy from the toric rank bound

The toric subspace lies in the perpendicular of the fixed part.
Perfectness on the Jacobian determines the dimension of that perpendicular.
The rank bound forces equality with the toric subspace.
-/

open Module (finrank)

set_option maxHeartbeats 640000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro l n hl L _ ζ hζ X Y V J b hY hV hN hO hR x hx y hy he
  let W := V.submoduleOf J
  let U := Y.submoduleOf J
  have hU : U ≤ (b.restrict J).orthogonal W := by
    intro t ht
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hv
    exact hO v.val hv t.val ht
  have hWdim : finrank (ZMod l) W = finrank (ZMod l) V :=
    (Submodule.submoduleOfEquivOfLe hV).finrank_eq
  have hUdim : finrank (ZMod l) U = finrank (ZMod l) Y :=
    (Submodule.submoduleOfEquivOfLe (hY.trans hV)).finrank_eq
  have horth : U = (b.restrict J).orthogonal W := by
    apply Submodule.eq_of_le_of_finrank_le hU
    rw [LinearMap.BilinForm.finrank_orthogonal hN, hWdim, hUdim]
    omega
  have hz : (⟨x-y,J.sub_mem hx hy⟩ : J) ∈ (b.restrict J).orthogonal W := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro z hz
    change b z.val (x-y) = 0
    rw [map_sub, sub_eq_zero]
    apply ZMod.val_injective
    exact hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (he z.val hz)
  rw [← horth] at hz
  exact hY (show x-y ∈ Y from hz)
