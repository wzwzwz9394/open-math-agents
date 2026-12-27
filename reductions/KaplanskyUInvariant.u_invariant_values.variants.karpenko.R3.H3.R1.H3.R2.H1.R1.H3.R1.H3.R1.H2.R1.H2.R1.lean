import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
open scoped BigOperators
open MvPolynomial

private def value {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] (a x : ι → S) : S :=
  ∑ j, a j * x j ^ 2

private def pairing {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] (a x y : ι → S) : S :=
  ∑ j, a j * x j * y j

private def HasPair {S : Type*} [CommRing S] {d : ℕ} (a : Fin d → S) (p : S) : Prop :=
  ∃ u v, value a u = p * value a v ∧ pairing a u v = 0 ∧ value a v ≠ 0

private def Anisotropic {S : Type*} [CommRing S] {d : ℕ} (a : Fin d → S) : Prop :=
  ∀ x, value a x = 0 → x = 0

private abbrev EvenClifford {K : Type} [Field K] (a : Fin 9 → K) :=
  CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a)

private def MatrixTwo {K : Type} [Field K] (a : Fin 9 → K) : Prop :=
  ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra K D)
    (_ : Module.Finite K D) (_ : NoZeroDivisors D),
    Module.finrank K D = 4 ^ (4 - 1 : ℕ) ∧
    Nonempty (EvenClifford a ≃ₐ[K] Matrix (Fin 2) (Fin 2) D)

private def PfisterNeighbor {K : Type} [Field K] (a : Fin 9 → K) : Prop :=
  ∃ (c : K) (u : Fin 4 → K) (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
    c ≠ 0 ∧ (∀ j, u j ≠ 0) ∧
    ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
      c * value a x

private def Eligible {K : Type} [Field K] (a : Fin 9 → K) : Prop :=
  Anisotropic a ∧ ¬ PfisterNeighbor a ∧
    (NoZeroDivisors (EvenClifford a) ∨ MatrixTwo a)

private abbrev R (K : Type) [Field K] := MvPolynomial (Fin 8) K
private abbrev pivot : Fin 10 := Fin.castSucc (Fin.last 8)

private noncomputable def chartPolynomial {K : Type} [Field K] (b : Fin 10 → K) : R K :=
  C ((b pivot)⁻¹ * b (Fin.last 9)) + ∑ k : Fin 8,
    C ((b pivot)⁻¹ * b k.castSucc.castSucc) * X k ^ 2


private noncomputable def affineEquation {K : Type} [Field K] (b : Fin 10 → K) :
    Polynomial (R K) :=
  Polynomial.X ^ 2 - Polynomial.C (-chartPolynomial b)

private abbrev CoordinateRing {K : Type} [Field K] (b : Fin 10 → K) :=
  AdjoinRoot (affineEquation b)

private abbrev Chart {K : Type} [Field K] (b : Fin 10 → K) :=
  QuadraticAlgebra (R K) (-chartPolynomial b) 0

private theorem noPair_of_chartAnisotropic
    {K : Type} [Field K] (a : Fin 9 → K) (b : Fin 10 → K)
    (ha : (QuadraticMap.weightedSumSquares (Chart b)
      (algebraMap K (Chart b) ∘ a)).Anisotropic) :
    ¬ HasPair (C ∘ a) (chartPolynomial b) := by
  rintro ⟨u, v, hnorm, horth, hv⟩
  let z : Fin 9 → Chart b := fun j => ⟨u j, v j⟩
  have hzero : QuadraticMap.weightedSumSquares (Chart b)
      (algebraMap K (Chart b) ∘ a) z = 0 := by
    simp only [QuadraticMap.weightedSumSquares_apply, Function.comp_apply, smul_eq_mul]
    let term (j : Fin 9) := algebraMap K (Chart b) (a j) * (z j * z j)
    have hre (j : Fin 9) : (term j).re =
        C (a j) * (u j * u j - chartPolynomial b * (v j * v j)) := by
      change ((⟨C (a j), 0⟩ : Chart b) * (z j * z j)).re = _
      simp [z, sub_eq_add_neg, mul_assoc]
    have him (j : Fin 9) : (term j).im = 2 * (C (a j) * u j * v j) := by
      change ((⟨C (a j), 0⟩ : Chart b) * (z j * z j)).im = _
      simp [z] <;> ring
    change (∑ j, term j) = 0
    apply QuadraticAlgebra.ext
    · change (QuadraticAlgebra.reₗ _ _ : Chart b →ₗ[R K] R K) (∑ j, term j) = 0
      rw [map_sum]
      change (∑ j, (term j).re) = 0
      simp only [hre, mul_sub, Finset.sum_sub_distrib]
      have ht : (∑ j, C (a j) * (chartPolynomial b * (v j * v j))) =
          chartPolynomial b * value (C ∘ a) v := by
        simp only [value, Function.comp_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [ht]
      simpa only [value, Function.comp_apply, pow_two, sub_eq_zero] using hnorm
    · change (QuadraticAlgebra.imₗ _ _ : Chart b →ₗ[R K] R K) (∑ j, term j) = 0
      rw [map_sum]
      change (∑ j, (term j).im) = 0
      simp only [him, ← Finset.mul_sum]
      change 2 * pairing (C ∘ a) u v = 0
      rw [horth, mul_zero]
  have hz := ha z hzero
  have hv0 : v = 0 := by
    funext j
    simpa only [z, Pi.zero_apply, QuadraticAlgebra.im_zero] using congrArg QuadraticAlgebra.im (congrFun hz j)
  exact hv (by simp [value, hv0])

private theorem chartAnisotropic_of_equiv {K : Type} [Field K]
    (a : Fin 9 → K) (b : Fin 10 → K) (e : CoordinateRing b ≃ₐ[K] Chart b)
    (ha : (QuadraticMap.weightedSumSquares (CoordinateRing b)
      (algebraMap K (CoordinateRing b) ∘ a)).Anisotropic) :
    (QuadraticMap.weightedSumSquares (Chart b)
      (algebraMap K (Chart b) ∘ a)).Anisotropic := by
  intro x hx
  have hpre : QuadraticMap.weightedSumSquares (CoordinateRing b)
      (algebraMap K (CoordinateRing b) ∘ a) (e.symm ∘ x) = 0 := by
    apply e.injective
    simpa only [QuadraticMap.weightedSumSquares_apply, Function.comp_apply, smul_eq_mul,
      map_sum, map_mul, AlgEquiv.commutes, AlgEquiv.apply_symm_apply, map_zero]
      using hx
  have h := ha (e.symm ∘ x) hpre
  funext j
  apply e.symm.injective
  simpa only [Function.comp_apply, Pi.zero_apply, map_zero] using congrFun h j

-- Anisotropy in the dimension ten case of Izhboldin, Fields of u-invariant 9,
-- Theorem 7.3, restricted from the function field to the affine coordinate ring.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K) (b : Fin 10 → K),
    Eligible a → Anisotropic b →
    (QuadraticMap.weightedSumSquares (CoordinateRing b)
      (algebraMap K (CoordinateRing b) ∘ a)).Anisotropic

-- The two coordinate descriptions agree over the coefficient field.
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] (d : S),
    Nonempty (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C d) ≃ₐ[S]
      QuadraticAlgebra S d 0)

theorem main : H1 → H2 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro hAn hEq K _ _ a b ha hb
  have ha' : Eligible a := ha
  have hb' : Anisotropic b := hb
  obtain ⟨e⟩ := hEq (R K) (-chartPolynomial b)
  exact noPair_of_chartAnisotropic a b
    (chartAnisotropic_of_equiv a b (e.restrictScalars K) (hAn K a b ha' hb'))

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
