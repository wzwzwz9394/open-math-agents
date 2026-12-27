import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped BigOperators

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  classical
  intro K _ _ a ha
  let Q := QuadraticMap.weightedSumSquares K a
  let _ : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  let B := (Pi.basisFun K (Fin 9)).ExteriorAlgebra.map (CliffordAlgebra.equivExterior Q).symm
  let _ : FiniteDimensional K (CliffordAlgebra Q) := Module.Finite.of_basis B
  have hfull : Module.finrank K (CliffordAlgebra Q) = 512 := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_finset, Fintype.card_fin]
    decide +kernel
  let E := CliffordAlgebra.evenOdd Q 0
  let O := CliffordAlgebra.evenOdd Q 1
  let v : Fin 9 → K := Pi.single 0 1
  have hv : v ≠ 0 := fun h => (one_ne_zero : (1 : K) ≠ 0)
    (by simpa [v] using congrFun h (0 : Fin 9))
  have hQv : Q v ≠ 0 := fun h => hv (ha v h)
  let g := CliffordAlgebra.ι Q v
  have hg : g ∈ O := CliffordAlgebra.ι_mem_evenOdd_one Q v
  let f : O →ₗ[K] E :=
    ((LinearMap.mulLeft K g).comp O.subtype).codRestrict E (fun x => by
      change g * (x : CliffordAlgebra Q) ∈ E
      have h : g * (x : CliffordAlgebra Q) ∈ CliffordAlgebra.evenOdd Q (1 + 1) :=
        Submodule.mul_le.mp (CliffordAlgebra.evenOdd_mul_le Q 1 1) _ hg _ x.property
      rw [show (1 + 1 : ZMod 2) = 0 by decide +kernel] at h
      exact h)
  let f' : E →ₗ[K] O :=
    ((LinearMap.mulLeft K g).comp E.subtype).codRestrict O (fun x => by
      change g * (x : CliffordAlgebra Q) ∈ O
      have h : g * (x : CliffordAlgebra Q) ∈ CliffordAlgebra.evenOdd Q (1 + 0) :=
        Submodule.mul_le.mp (CliffordAlgebra.evenOdd_mul_le Q 1 0) _ hg _ x.property
      simpa only [add_zero] using h)
  have hcancel {x y : CliffordAlgebra Q} (h : g * x = g * y) : x = y := by
    have hs := congrArg (fun t => g * t) h
    simp only [← mul_assoc, g, CliffordAlgebra.ι_sq_scalar, ← Algebra.smul_def] at hs
    exact smul_right_injective _ hQv hs
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (hcancel (congrArg Subtype.val h))
  have hf' : Function.Injective f' := fun _ _ h =>
    Subtype.ext (hcancel (congrArg Subtype.val h))
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  have hge := LinearMap.finrank_le_finrank_of_injective hf'
  have hadd : Module.finrank K E + Module.finrank K O = 512 :=
    (Submodule.finrank_add_eq_of_isCompl (CliffordAlgebra.evenOdd_isCompl Q)).trans hfull
  change Module.finrank K E = 256
  omega
