import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Case split of the chart anisotropy core by the index of the even Clifford algebra.

`H1` is the division case (index 16). It follows from Merkurjev's index reduction formula:
over the function field of a 10-dimensional form the index of a degree 16 algebra cannot drop
below `min 16 (2 ^ 4) = 16`, while an isotropic 9-dimensional form has even Clifford algebra of
index at most 8. The coordinate ring is a domain inside that function field.

`H2` is the remaining case: index 8 (`C_0 = M_2(D)`) and not a Pfister neighbor.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators

/-- Division case: a 9-dimensional diagonal form with division even Clifford algebra stays
anisotropic over the affine coordinate ring of any anisotropic 10-dimensional diagonal quadric. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K) (b : Fin 10 → K),
    (∀ x : Fin 9 → K, (∑ j, a j * x j ^ 2) = 0 → x = 0) →
    NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a)) →
    (∀ y : Fin 10 → K, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
    let p : MvPolynomial (Fin 8) K :=
      MvPolynomial.C ((b (Fin.castSucc (Fin.last 8)))⁻¹ * b (Fin.last 9)) +
        ∑ k : Fin 8, MvPolynomial.C ((b (Fin.castSucc (Fin.last 8)))⁻¹ * b k.castSucc.castSucc) *
          MvPolynomial.X k ^ 2
    let E := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (-p))
    (QuadraticMap.weightedSumSquares E (algebraMap K E ∘ a)).Anisotropic

/-- Index eight case: even Clifford algebra `M_2(D)` with `D` a division algebra of
dimension 64, and the form is not a neighbor of a 4-fold Pfister form. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K) (b : Fin 10 → K),
    (∀ x : Fin 9 → K, (∑ j, a j * x j ^ 2) = 0 → x = 0) →
    ¬ (∃ (c : K) (u : Fin 4 → K) (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
      c ≠ 0 ∧ (∀ j, u j ≠ 0) ∧
      ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
        c * ∑ j, a j * x j ^ 2) →
    (∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra K D)
      (_ : Module.Finite K D) (_ : NoZeroDivisors D),
      Module.finrank K D = 4 ^ (4 - 1 : ℕ) ∧
      Nonempty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 2) (Fin 2) D)) →
    (∀ y : Fin 10 → K, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
    let p : MvPolynomial (Fin 8) K :=
      MvPolynomial.C ((b (Fin.castSucc (Fin.last 8)))⁻¹ * b (Fin.last 9)) +
        ∑ k : Fin 8, MvPolynomial.C ((b (Fin.castSucc (Fin.last 8)))⁻¹ * b k.castSucc.castSucc) *
          MvPolynomial.X k ^ 2
    let E := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (-p))
    (QuadraticMap.weightedSumSquares E (algebraMap K E ∘ a)).Anisotropic

theorem main : H1 → H2 →
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro hDiv hMat K _ _ a b ha hb
  obtain ⟨han, hnp, hcase⟩ := ha
  rcases hcase with hd | hm
  · exact hDiv K a b han hd hb
  · exact hMat K a b han hnp hm hb

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
