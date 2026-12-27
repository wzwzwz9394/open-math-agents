import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The map from the chart coordinate ring to the quadratic model is injective.
It therefore extends to the fraction field of the chart.
-/
-- The chart comparison adapts the localization proof in the parent H2.

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
open QuadraticAlgebra
open scoped BigOperators

namespace OMA.QuadricChartComparison

private abbrev Diagonal {K : Type} [Field K] {n : ℕ} (a : Fin n → K) :
    QuadraticForm K (Fin n → K) :=
  QuadraticMap.weightedSumSquares K a

private abbrev ChartPolynomials (K : Type) [Field K] := MvPolynomial (Fin 8) K

private noncomputable def chartPolynomial {K : Type} [Field K] (b : Fin 10 → K) :
    ChartPolynomials K :=
  MvPolynomial.C ((b (Fin.castSucc (Fin.last 8)))⁻¹ * b (Fin.last 9)) +
    ∑ k : Fin 8, MvPolynomial.C ((b (Fin.castSucc (Fin.last 8)))⁻¹ *
      b k.castSucc.castSucc) * MvPolynomial.X k ^ 2

private noncomputable def equation {K : Type} [Field K] (b : Fin 10 → K) :
    Polynomial (ChartPolynomials K) :=
  Polynomial.X ^ 2 - Polynomial.C (-chartPolynomial b)

private abbrev Chart {K : Type} [Field K] (b : Fin 10 → K) := AdjoinRoot (equation b)

private abbrev ChartBase (K : Type) [Field K] := FractionRing (ChartPolynomials K)

private noncomputable def radicand {K : Type} [Field K] (b : Fin 10 → K) : ChartBase K :=
  algebraMap (ChartPolynomials K) (ChartBase K) (-chartPolynomial b)

private abbrev ChartQuadratic {K : Type} [Field K] (b : Fin 10 → K) :=
  QuadraticAlgebra (ChartBase K) (radicand b) 0


private theorem injective_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (p : Polynomial R) (hp : p.Monic) :
    Function.Injective (AdjoinRoot.map f p (p.map f) dvd_rfl) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  change AdjoinRoot.lift _ _ _ (AdjoinRoot.mk p q) = 0 at hx
  rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at hx
  exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.map_dvd_map f hf hp).mp hx)

theorem chartEmbedding {K : Type} [Field K] (b : Fin 10 → K) [IsDomain (Chart b)]
    (hns : ∀ x : ChartBase K, x ^ 2 ≠ radicand b) :
    Nonempty (FractionRing (Chart b) →ₐ[K] ChartQuadratic b) := by
  let R := ChartPolynomials K
  let L := ChartBase K
  let Q := ChartQuadratic b
  let p := equation b
  let δ := radicand b
  let f : R →+* L := algebraMap R L
  let _ : Fact (∀ x : L, x ^ 2 ≠ δ + 0 * x) :=
    ⟨by simpa only [zero_mul, add_zero] using hns⟩
  have hp : p.map f = Polynomial.X ^ 2 - Polynomial.C δ := by
    simp [p, equation, δ, radicand, f, L, R]
  have hpMonic : p.Monic := Polynomial.monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)
  have hpIrr : Irreducible (p.map f) := by
    rw [hp]
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [Polynomial.natDegree_X_pow_sub_C]
      decide
    · intro x hx
      have hz : x ^ 2 - δ = 0 := by simpa [Polynomial.IsRoot] using hx
      exact hns x (sub_eq_zero.mp hz)
  let _ : Fact (Irreducible (p.map f)) := ⟨hpIrr⟩
  have hroot : (ω : Q) * ω = algebraMap L Q δ := by
    rw [omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  let g : AdjoinRoot (p.map f) →+* Q :=
    AdjoinRoot.lift (algebraMap L Q) (ω : Q) (by rw [hp]; simp [pow_two, hroot])
  let i : Chart b →+* Q := g.comp (AdjoinRoot.map f p (p.map f) dvd_rfl)
  have hi : Function.Injective i := g.injective.comp (injective_map f (IsFractionRing.injective R L) p hpMonic)
  let j : FractionRing (Chart b) →+* Q := IsFractionRing.lift hi
  exact ⟨{
    j with
    commutes' := fun c => by
      change j (algebraMap K (FractionRing (Chart b)) c) = algebraMap K Q c
      rw [IsScalarTower.algebraMap_apply K (Chart b) (FractionRing (Chart b)),
        IsFractionRing.lift_algebraMap]
      change g (AdjoinRoot.map f p (p.map f) dvd_rfl (AdjoinRoot.of p (MvPolynomial.C c))) =
        algebraMap K Q c
      rw [AdjoinRoot.map_of]
      change AdjoinRoot.lift _ _ _ (AdjoinRoot.of (p.map f) (f (MvPolynomial.C c))) = _
      rw [AdjoinRoot.lift_of]
      rfl }⟩

theorem radicand_formula {K : Type} [Field K] (b : Fin 10 → K) :
    let L := ChartBase K
    radicand b =
      - (algebraMap K L (b (Fin.castSucc (Fin.last 8))))⁻¹ *
        (algebraMap K L (b (Fin.last 9)) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap (ChartPolynomials K) L (MvPolynomial.X k)) ^ 2) := by
  dsimp only
  have hC (x : K) : algebraMap (ChartPolynomials K) (ChartBase K) (MvPolynomial.C x) =
      algebraMap K (ChartBase K) x := rfl
  simp only [radicand, chartPolynomial, map_neg, map_add, map_sum, map_mul, hC, map_inv₀,
    map_pow, neg_mul, mul_add, Finset.mul_sum, mul_assoc]
  simp only [neg_add_rev, Finset.sum_neg_distrib, add_comm]

theorem coeff_ne_zero {K : Type} [Field K] (b : Fin 10 → K)
    (hb : (Diagonal b).Anisotropic) (k : Fin 10) : b k ≠ 0 := by
  classical
  intro hk
  have hzero : Pi.single k (1 : K) = 0 := hb _ (by
    simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp)
  exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun hzero k)

end OMA.QuadricChartComparison

open OMA.QuadricChartComparison in
theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro K _ _ b hD hb
  let _ : IsDomain (OMA.QuadricChartComparison.Chart b) := hD
  let _ : NeZero (2 : K) := ⟨by norm_num⟩
  apply OMA.QuadricChartComparison.chartEmbedding b
  rw [OMA.QuadricChartComparison.radicand_formula b]
  simpa only [zero_mul, add_zero] using
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3.quadric_radicand_not_sq_gen
      7 b (OMA.QuadricChartComparison.coeff_ne_zero b hb)
