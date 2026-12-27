import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
open Polynomial NumberField

theorem OMA.solution : OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro f hm hirr
  let g := f.map (Int.castRingHom ℚ)
  let _ : Fact (Irreducible g) := ⟨hirr⟩
  have hg : g.Monic := hm.map _
  have hroot : aeval (AdjoinRoot.root g) f = 0 := by
    rw [AdjoinRoot.aeval_eq_of_algebra]
    exact AdjoinRoot.mk_self (f := g)
  let θ : 𝓞 (AdjoinRoot g) := ⟨AdjoinRoot.root g, ⟨f, hm, hroot⟩⟩
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, θ, ?_, ?_, ?_⟩
  · let ι := IsScalarTower.toAlgHom ℤ (𝓞 (AdjoinRoot g)) (AdjoinRoot g)
    apply RingOfIntegers.coe_injective (K := AdjoinRoot g)
    change ι (aeval θ f) = ι 0
    rw [← aeval_algHom_apply, map_zero]
    exact hroot
  · change minpoly ℚ (AdjoinRoot.root g) = g
    exact (AdjoinRoot.minpoly_root hg.ne_zero).trans (by rw [hg.leadingCoeff, inv_one, map_one, mul_one])
  · rw [(AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    exact hm.natDegree_map _
