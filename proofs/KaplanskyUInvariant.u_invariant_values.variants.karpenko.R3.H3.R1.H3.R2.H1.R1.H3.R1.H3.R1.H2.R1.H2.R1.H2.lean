import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2

open scoped QuadraticAlgebra
open Polynomial

private noncomputable def rootEquiv {R : Type*} [CommRing R] (d : R) :
    AdjoinRoot (X ^ 2 - C d) ≃ₐ[R] QuadraticAlgebra R d 0 := by
  let p : R[X] := X ^ 2 - C d
  let f : AdjoinRoot p →ₐ[R] QuadraticAlgebra R d 0 :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId R _) ω (by
      simp [p, pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap])
  have hroot : AdjoinRoot.root p * AdjoinRoot.root p =
      d • (1 : AdjoinRoot p) + (0 : R) • AdjoinRoot.root p := by
    have he := AdjoinRoot.eval₂_root p
    simpa [p, pow_two, sub_eq_zero, Algebra.smul_def, AdjoinRoot.algebraMap_eq] using he
  let g : QuadraticAlgebra R d 0 →ₐ[R] AdjoinRoot p :=
    QuadraticAlgebra.lift ⟨AdjoinRoot.root p, hroot⟩
  have hg : g ω = AdjoinRoot.root p := by simp [g]
  have hf : f (AdjoinRoot.root p) = ω := by simp [f]
  exact AlgEquiv.ofAlgHom f g
    (QuadraticAlgebra.algHom_ext (by simp [hg, hf]))
    (AdjoinRoot.algHom_ext (by
      change g (f (AdjoinRoot.root p)) = AdjoinRoot.root p
      rw [hf, hg]))


end OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro S _ d
  exact ⟨OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2.rootEquiv d⟩
