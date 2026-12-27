import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped BigOperators

namespace OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1

private abbrev Anisotropic {K : Type} [Field K] {n : ℕ} (a : Fin n → K) : Prop :=
  ∀ x : Fin n → K, (∑ j, a j * x j ^ 2) = 0 → x = 0

private theorem coeff_ne_zero {K : Type} [Field K] {n : ℕ} {a : Fin n → K}
    (ha : Anisotropic a) (i : Fin n) : a i ≠ 0 := by
  classical
  intro h
  have hz : Pi.single i (1 : K) = 0 := ha _ (by
    rw [Finset.sum_eq_single i]
    · simp [h]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp)
  exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun hz i)

private abbrev R (K : Type) [Field K] := MvPolynomial (Fin 8) K
private abbrev pivot : Fin 10 := Fin.castSucc (Fin.last 8)

private noncomputable def chartPolynomial {K : Type} [Field K] (b : Fin 10 → K) : R K :=
  MvPolynomial.C ((b pivot)⁻¹ * b (Fin.last 9)) + ∑ k : Fin 8,
    MvPolynomial.C ((b pivot)⁻¹ * b k.castSucc.castSucc) * MvPolynomial.X k ^ 2

private noncomputable def equation {K : Type} [Field K] (b : Fin 10 → K) :
    Polynomial (R K) :=
  Polynomial.X ^ 2 - Polynomial.C (-chartPolynomial b)

private abbrev CoordinateRing {K : Type} [Field K] (b : Fin 10 → K) :=
  AdjoinRoot (equation b)

private theorem chartPolynomial_map_neg {K : Type} [Field K] (b : Fin 10 → K) :
    let L := FractionRing (R K)
    algebraMap (R K) L (-chartPolynomial b) =
      - (algebraMap K L (b pivot))⁻¹ *
        (algebraMap K L (b (Fin.last 9)) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap (R K) L (MvPolynomial.X k)) ^ 2) := by
  dsimp only
  have hC (x : K) : algebraMap (R K) (FractionRing (R K)) (MvPolynomial.C x) =
      algebraMap K (FractionRing (R K)) x := rfl
  simp only [chartPolynomial, map_neg, map_add, map_sum, map_mul, hC, map_inv₀, map_pow,
    neg_mul, mul_add, Finset.mul_sum, mul_assoc]
  simp only [neg_add_rev, Finset.sum_neg_distrib, add_comm]

private theorem injective_adjoinRoot_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (p : Polynomial R) (hp : p.Monic) :
    Function.Injective (AdjoinRoot.map f p (p.map f) dvd_rfl) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  change AdjoinRoot.lift _ _ _ (AdjoinRoot.mk p q) = 0 at hx
  rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at hx
  exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.map_dvd_map f hf hp).mp hx)

private theorem chart_domain_of_nonsquare {K : Type} [Field K] (b : Fin 10 → K)
    (h : ∀ x : FractionRing (R K), x ^ 2 ≠
      algebraMap (R K) (FractionRing (R K)) (-chartPolynomial b)) :
    IsDomain (CoordinateRing b) := by
  let L := FractionRing (R K)
  let f : R K →+* L := algebraMap (R K) L
  let p := equation b
  have hp : p.Monic := Polynomial.monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)
  have hpmap : p.map f = Polynomial.X ^ 2 - Polynomial.C (f (-chartPolynomial b)) := by
    simp [p, equation]
  have hi : Irreducible (p.map f) := by
    rw [hpmap]
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [Polynomial.natDegree_X_pow_sub_C]
      decide
    · intro x hx
      have hzero : x ^ 2 + f (chartPolynomial b) = 0 := by
        simpa [Polynomial.IsRoot] using hx
      apply h x
      rw [map_neg]
      change x ^ 2 = -f (chartPolynomial b)
      linear_combination hzero
  letI : Fact (Irreducible (p.map f)) := ⟨hi⟩
  let i := AdjoinRoot.map f p (p.map f) dvd_rfl
  exact Function.Injective.isDomain i (injective_adjoinRoot_map f (IsFractionRing.injective _ _) p hp)

end OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
open OMA.P_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro K _ _ b hb
  change Anisotropic b at hb
  change IsDomain (CoordinateRing b)
  letI : NeZero (2 : K) := ⟨by norm_num⟩
  apply chart_domain_of_nonsquare b
  rw [chartPolynomial_map_neg b]
  intro x hx
  exact (OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3.quadric_radicand_not_sq_gen
    7 b (coeff_ne_zero hb) x) (by simpa only [zero_mul, add_zero] using hx)
