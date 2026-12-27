import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
An invertible odd Clifford generator gives a linear injection from the odd part into the even part.
The exterior algebra basis gives dimension 512 for the full Clifford algebra.
-/

namespace DiagonalClifford
open scoped BigOperators

theorem evenFinrank
    {K : Type} [Field K] [CharZero K] (a : Fin 9 → K)
    (ha : (QuadraticMap.weightedSumSquares K a).Anisotropic) :
    let Q := QuadraticMap.weightedSumSquares K a
    Module.Finite K (CliffordAlgebra.even Q) ∧
      256 ≤ Module.finrank K (CliffordAlgebra.even Q) := by
  classical
  dsimp only
  let Q := QuadraticMap.weightedSumSquares K a
  let _ : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  let B := (Pi.basisFun K (Fin 9)).ExteriorAlgebra.map (CliffordAlgebra.equivExterior Q).symm
  let _ : FiniteDimensional K (CliffordAlgebra Q) := Module.Finite.of_basis B
  have hfull : Module.finrank K (CliffordAlgebra Q) = 512 := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_finset, Fintype.card_fin]
    decide
  let E := CliffordAlgebra.evenOdd Q 0
  let O := CliffordAlgebra.evenOdd Q 1
  let v : Fin 9 → K := Pi.single 0 1
  have hv : v ≠ 0 := fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa [v] using congrFun h (0 : Fin 9))
  have hQv : Q v ≠ 0 := fun h => hv (ha v h)
  let g := CliffordAlgebra.ι Q v
  have hg : g ∈ O := CliffordAlgebra.ι_mem_evenOdd_one Q v
  let f : O →ₗ[K] E :=
    ((LinearMap.mulLeft K g).comp O.subtype).codRestrict E (fun x => by
      change g * (x : CliffordAlgebra Q) ∈ E
      have h : g * (x : CliffordAlgebra Q) ∈ CliffordAlgebra.evenOdd Q (1 + 1) :=
        Submodule.mul_le.mp (CliffordAlgebra.evenOdd_mul_le Q 1 1) _ hg _ x.property
      rw [show (1 + 1 : ZMod 2) = 0 by decide] at h
      exact h)
  have hinj : Function.Injective f := by
    intro x y h
    have hh : g * (x : CliffordAlgebra Q) = g * (y : CliffordAlgebra Q) :=
      congrArg Subtype.val h
    have hs := congrArg (fun t => g * t) hh
    simp only [← mul_assoc, g, CliffordAlgebra.ι_sq_scalar, ← Algebra.smul_def] at hs
    exact Subtype.ext (smul_right_injective _ hQv hs)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hadd : Module.finrank K E + Module.finrank K O = 512 :=
    (Submodule.finrank_add_eq_of_isCompl (CliffordAlgebra.evenOdd_isCompl Q)).trans hfull
  have hE : 256 ≤ Module.finrank K E := by omega
  exact ⟨inferInstance, hE⟩

end DiagonalClifford

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro K _ _ a ha
  exact DiagonalClifford.evenFinrank a ha
