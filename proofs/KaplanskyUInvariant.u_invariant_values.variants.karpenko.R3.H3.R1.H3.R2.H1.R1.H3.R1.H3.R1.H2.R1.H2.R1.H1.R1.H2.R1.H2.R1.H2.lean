import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Clear all coordinate denominators with one common multiplier.
The real and imaginary components of isotropy give the two polynomial identities.
-/

-- Credit: @bigdegenenergy

-- The component and scaling calculations follow the polynomial reduction by @Katsurado.
open scoped BigOperators QuadraticAlgebra nonZeroDivisors

namespace OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2
private abbrev R (K : Type) [Field K] := MvPolynomial (Fin 8) K
private abbrev L (K : Type) [Field K] := FractionRing (R K)

private def PolynomialWitness {K : Type} [Field K] (a : Fin 9 → K) (p : R K) : Prop :=
  ∃ u v : Fin 9 → R K, (u ≠ 0 ∨ v ≠ 0) ∧
    (∑ j, MvPolynomial.C (a j) * u j ^ 2) +
      p * (∑ j, MvPolynomial.C (a j) * v j ^ 2) = 0 ∧
    (∑ j, MvPolynomial.C (a j) * u j * v j) = 0

private theorem chart_components {F : Type} [Field F] [NeZero (2 : F)] {d : F}
    (a : Fin 9 → F) (z : Fin 9 → QuadraticAlgebra F d 0) :
    (∑ i, algebraMap F (QuadraticAlgebra F d 0) (a i) * z i ^ 2) = 0 ↔
    (∑ i, a i * (z i).re ^ 2) + d * (∑ i, a i * (z i).im ^ 2) = 0 ∧
      (∑ i, a i * (z i).re * (z i).im) = 0 := by
  let Q := QuadraticAlgebra F d 0
  let re : Q →+ F := ⟨⟨fun x => x.re, rfl⟩, fun _ _ => rfl⟩
  let im : Q →+ F := ⟨⟨fun x => x.im, rfl⟩, fun _ _ => rfl⟩
  let total : Q := ∑ i, algebraMap F Q (a i) * z i ^ 2
  have hre : total.re = (∑ i, a i * (z i).re ^ 2) + d * (∑ i, a i * (z i).im ^ 2) := by
    change re total = _
    dsimp only [total]
    rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (algebraMap F Q (a i) * z i ^ 2).re = _
    simp [Q, pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    ring
  have him : total.im = 2 * (∑ i, a i * (z i).re * (z i).im) := by
    change im total = _
    dsimp only [total]
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (algebraMap F Q (a i) * z i ^ 2).im = _
    simp [Q, pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    ring
  change total = 0 ↔ _
  rw [QuadraticAlgebra.ext_iff]
  simp only [hre, him, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
    mul_eq_zero, (NeZero.ne (2 : F)), false_or]

theorem polynomialWitness_of_chart {K : Type} [Field K] [CharZero K]
    (a : Fin 9 → K) (p : R K)
    (h : ¬ (QuadraticMap.weightedSumSquares
      (QuadraticAlgebra (L K) (algebraMap (R K) (L K) p) 0)
      (algebraMap K (QuadraticAlgebra (L K) (algebraMap (R K) (L K) p) 0) ∘ a)).Anisotropic) :
    PolynomialWitness a p := by
  classical
  let F := L K
  let f : R K →+* F := algebraMap _ _
  let Q := QuadraticAlgebra F (f p) 0
  change ¬ (QuadraticMap.weightedSumSquares Q (algebraMap K Q ∘ a)).Anisotropic at h
  obtain ⟨z, hnz, hz⟩ := (QuadraticMap.not_anisotropic_iff_exists _).mp h
  let aR : Fin 9 → R K := MvPolynomial.C ∘ a
  let _ : NeZero (2 : F) :=
    NeZero.nat_of_injective (n := 2) (algebraMap K F).injective
  have hz' : (∑ i, algebraMap K Q (a i) * z i ^ 2) = 0 := by
    simpa only [QuadraticMap.weightedSumSquares_apply, Function.comp_apply,
      smul_eq_mul, pow_two] using hz
  rw [IsScalarTower.algebraMap_eq K F Q] at hz'
  obtain ⟨he, ho⟩ := (chart_components (f ∘ aR) z).mp hz'
  let zF : Fin 9 ⊕ Fin 9 → F := Sum.elim (fun j => (z j).re) (fun j => (z j).im)
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (R K)⁰ zF
  choose uv huv using hs
  let u : Fin 9 → R K := fun j => uv (Sum.inl j)
  let v : Fin 9 → R K := fun j => uv (Sum.inr j)
  let D : F := f s
  have hu (j : Fin 9) : f (u j) = D * (z j).re := by
    simpa only [u, D, f, zF, Sum.elim_inl, Algebra.smul_def] using huv (Sum.inl j)
  have hv (j : Fin 9) : f (v j) = D * (z j).im := by
    simpa only [v, D, f, zF, Sum.elim_inr, Algebra.smul_def] using huv (Sum.inr j)
  have hD : D ≠ 0 := fun h0 => nonZeroDivisors.coe_ne_zero s
    ((IsFractionRing.injective (R K) F) (h0.trans (map_zero f).symm))
  refine ⟨u, v, ?_, ?_, ?_⟩
  · by_contra! h0
    apply hnz
    funext j
    apply QuadraticAlgebra.ext
    · exact (mul_eq_zero.mp (by simpa [h0.1] using (hu j).symm)).resolve_left hD
    · exact (mul_eq_zero.mp (by simpa [h0.2] using (hv j).symm)).resolve_left hD
  · apply (IsFractionRing.injective (R K) F)
    change f ((∑ i, aR i * u i ^ 2) + p * (∑ i, aR i * v i ^ 2)) = f 0
    have scale (t : Fin 9 → F) :
        (∑ i, f (aR i) * (D * t i) ^ 2) = D ^ 2 * (∑ i, f (aR i) * t i ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, hu, hv,
      scale (fun i => (z i).re), scale (fun i => (z i).im)]
    simp only [Function.comp_apply] at he
    linear_combination D ^ 2 * he
  · apply (IsFractionRing.injective (R K) F)
    change f (∑ i, aR i * u i * v i) = f 0
    simp only [map_sum, map_mul, map_zero, hu, hv]
    calc
      _ = D ^ 2 * (∑ i, f (aR i) * (z i).re * (z i).im) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by
        change (∑ i, f (aR i) * (z i).re * (z i).im) = 0 at ho
        rw [ho, mul_zero]

theorem chart_of_polynomialWitness {K : Type} [Field K] [CharZero K]
    (a : Fin 9 → K) (p : R K) (h : PolynomialWitness a p) :
    ¬ (QuadraticMap.weightedSumSquares
      (QuadraticAlgebra (L K) (algebraMap (R K) (L K) p) 0)
      (algebraMap K (QuadraticAlgebra (L K) (algebraMap (R K) (L K) p) 0) ∘ a)).Anisotropic := by
  let F := L K
  let f : R K →+* F := algebraMap _ _
  let Q := QuadraticAlgebra F (f p) 0
  let aR : Fin 9 → R K := MvPolynomial.C ∘ a
  let _ : NeZero (2 : F) :=
    NeZero.nat_of_injective (n := 2) (algebraMap K F).injective
  obtain ⟨u, v, hnz, he, ho⟩ := h
  let z : Fin 9 → Q := fun i => ⟨f (u i), f (v i)⟩
  change ¬ (QuadraticMap.weightedSumSquares Q (algebraMap K Q ∘ a)).Anisotropic
  apply (QuadraticMap.not_anisotropic_iff_exists _).mpr
  refine ⟨z, ?_, ?_⟩
  · intro h0
    refine hnz.elim ?_ ?_
    · intro hu
      apply hu
      funext j
      apply IsFractionRing.injective (R K) F
      simpa only [z, Pi.zero_apply, QuadraticAlgebra.re_zero, map_zero] using
        congrArg QuadraticAlgebra.re (congrFun h0 j)
    · intro hv
      apply hv
      funext j
      apply IsFractionRing.injective (R K) F
      simpa only [z, Pi.zero_apply, QuadraticAlgebra.im_zero, map_zero] using
        congrArg QuadraticAlgebra.im (congrFun h0 j)
  · simp only [QuadraticMap.weightedSumSquares_apply, Function.comp_apply, smul_eq_mul, ← pow_two]
    rw [IsScalarTower.algebraMap_eq K F Q]
    change (∑ i, algebraMap F Q ((f ∘ aR) i) * z i ^ 2) = 0
    apply (chart_components (f ∘ aR) z).mpr
    constructor
    · simpa only [aR, z, Function.comp_apply, map_add, map_sum, map_mul, map_pow, map_zero] using
        congrArg f he
    · simpa only [aR, z, Function.comp_apply, map_sum, map_mul, map_zero] using congrArg f ho

end OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro K _ _ a p
  exact ⟨OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2.polynomialWitness_of_chart a p, OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2.chart_of_polynomialWitness a p⟩
