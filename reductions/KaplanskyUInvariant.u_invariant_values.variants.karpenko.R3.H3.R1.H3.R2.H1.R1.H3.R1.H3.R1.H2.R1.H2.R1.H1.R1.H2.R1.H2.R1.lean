import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
A polynomial witness records two orthogonal vectors over the polynomial ring.
The classification supplies a binary multiple containing the nine-form.
Adjoining a root of the binary factor gives the five hyperbolic pairs.

The ten-form nonsquare condition is available from the sibling reduction step.
The binary multiple uses normalized weights, with the similarity scalar
absorbed into those weights.
-/

-- Credit: @bigdegenenergy

open scoped BigOperators QuadraticAlgebra nonZeroDivisors

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

private abbrev R (K : Type) [Field K] := MvPolynomial (Fin 8) K
private abbrev L (K : Type) [Field K] := FractionRing (R K)

private noncomputable def radicandPolynomial {K : Type} [Field K] (b : Fin 10 → K) : R K :=
  let i : Fin 10 := Fin.castSucc (Fin.last 8)
  Neg.neg (MvPolynomial.C ((b i)⁻¹ * b (Fin.last 9)) + ∑ k : Fin 8,
    MvPolynomial.C ((b i)⁻¹ * b k.castSucc.castSucc) * MvPolynomial.X k ^ 2)

private def BinaryMultiple {K : Type} [Field K] (a : Fin 9 → K) : Prop :=
  ∃ (e : K) (t : Fin 5 → K)
    (T : (Fin 9 → K) →ₗ[K] ((Fin 5 → K) × (Fin 5 → K))),
    ∀ x,
      (∑ j, t j * ((T x).1 j ^ 2 - e * (T x).2 j ^ 2)) =
        (∑ j, a j * x j ^ 2)

private def Hyperbolic {K : Type} [Field K] (a : Fin 9 → K) : Prop :=
  ∃ (G : Type) (_ : Field G) (_ : Algebra K G) (_ : Module.Finite K G),
    Module.finrank K G ≤ 2 ∧
    ∃ j : (Fin 9 → K) →ₗ[K] ((Fin 5 → G) × (Fin 5 → G)),
      ∀ x, (∑ i, (j x).2 i * (j x).1 i) = algebraMap K G (∑ k, a k * x k ^ 2)

private theorem exists_small_root {K : Type} [Field K] (e : K) :
    ∃ (G : Type) (_ : Field G) (_ : Algebra K G) (_ : Module.Finite K G),
      Module.finrank K G ≤ 2 ∧ ∃ r : G, r ^ 2 = algebraMap K G e := by
  by_cases h : ∃ r : K, r ^ 2 = e
  · obtain ⟨r, hr⟩ := h
    exact ⟨K, inferInstance, inferInstance, inferInstance, by simp, r, by simpa⟩
  · let G := QuadraticAlgebra K e 0
    let _ : Fact (∀ r : K, r ^ 2 ≠ e + 0 * r) :=
      ⟨fun r hr => h ⟨r, by simpa only [zero_mul, add_zero] using hr⟩⟩
    refine ⟨G, inferInstance, inferInstance, inferInstance, ?_, (ω : G), ?_⟩
    · exact (QuadraticAlgebra.finrank_eq_two (R := K) (a := e) (b := 0)).le
    · change (ω : QuadraticAlgebra K e 0) ^ 2 = _
      rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]

private theorem hyperbolic_of_binaryMultiple {K : Type} [Field K] (a : Fin 9 → K)
    (h : BinaryMultiple a) : Hyperbolic a := by
  obtain ⟨e, t, T, hT⟩ := h
  obtain ⟨G, _, _, _, hG, r, hr⟩ := exists_small_root e
  let f := algebraMap K G
  let j : (Fin 9 → K) →ₗ[K] ((Fin 5 → G) × (Fin 5 → G)) :=
    { toFun := fun x =>
        (fun i => f (t i) * (f ((T x).1 i) + r * f ((T x).2 i)),
         fun i => f ((T x).1 i) - r * f ((T x).2 i))
      map_add' := by
        intros
        ext i <;> simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> ring
      map_smul' := by
        intro k x
        dsimp only [RingHom.id_apply]
        rw [map_smul]
        ext i <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
        all_goals simp only [smul_eq_mul, map_mul, Algebra.smul_def]; ring }
  refine ⟨G, inferInstance, inferInstance, inferInstance, hG, j, fun x => ?_⟩
  calc
    (∑ i, (j x).2 i * (j x).1 i) =
        ∑ i, f (t i * ((T x).1 i ^ 2 - e * (T x).2 i ^ 2)) := by
      apply Finset.sum_congr rfl
      intro i _
      change (f ((T x).1 i) - r * f ((T x).2 i)) *
        (f (t i) * (f ((T x).1 i) + r * f ((T x).2 i))) = _
      simp only [map_mul, map_sub, map_pow]
      have hr' : r ^ 2 = f e := hr
      rw [← hr']
      ring
    _ = f (∑ k, a k * x k ^ 2) := by
      rw [← map_sum, hT]


private theorem weighted_polynomial_eq_zero {K : Type} [Field K] [CharZero K]
    (a : Fin 9 → K)
    (ha : ∀ x : Fin 9 → K, (∑ j, a j * x j ^ 2) = 0 → x = 0)
    {u : Fin 9 → R K}
    (h : (∑ j, MvPolynomial.C (a j) * u j ^ 2) = 0) : u = 0 := by
  funext j
  apply MvPolynomial.funext
  intro t
  have heval : (∑ i, a i * MvPolynomial.eval t (u i) ^ 2) = 0 := by
    simpa only [map_sum, map_mul, map_pow, map_zero, MvPolynomial.eval_C] using
      congrArg (MvPolynomial.eval t) h
  have hz := congrFun (ha (fun i => MvPolynomial.eval t (u i)) heval) j
  simpa only [Pi.zero_apply, map_zero] using hz


-- Polynomial form of the forward implication of Izhboldin, Corollary 3.8,
-- Some New Results Concerning Isotropy of Low-dimensional Forms.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K) (b : Fin 10 → K),
    (∀ x : Fin 9 → K, (∑ j, a j * x j ^ 2) = 0 → x = 0) →
    ¬ (∃ (c : K) (u : Fin 4 → K) (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
      c ≠ 0 ∧ (∀ j, u j ≠ 0) ∧
      ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
        c * ∑ j, a j * x j ^ 2) →
    (∀ y : Fin 10 → K, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
    let R := MvPolynomial (Fin 8) K
    let i : Fin 10 := Fin.castSucc (Fin.last 8)
    let p : R := Neg.neg (MvPolynomial.C ((b i)⁻¹ * b (Fin.last 9)) +
      ∑ k : Fin 8, MvPolynomial.C ((b i)⁻¹ * b k.castSucc.castSucc) * MvPolynomial.X k ^ 2)
    (∃ u v : Fin 9 → R, v ≠ 0 ∧
      (∑ j, MvPolynomial.C (a j) * u j ^ 2) +
        p * (∑ j, MvPolynomial.C (a j) * v j ^ 2) = 0 ∧
      (∑ j, MvPolynomial.C (a j) * u j * v j) = 0) →
    ∃ (e : K) (t : Fin 5 → K)
      (T : (Fin 9 → K) →ₗ[K] ((Fin 5 → K) × (Fin 5 → K))),
      ∀ x,
        (∑ j, t j * ((T x).1 j ^ 2 - e * (T x).2 j ^ 2)) =
          (∑ j, a j * x j ^ 2)

-- The affine chart is isotropic exactly when there is a nonzero polynomial pair.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K) (p : MvPolynomial (Fin 8) K),
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let Q := QuadraticAlgebra L (algebraMap R L p) 0
    (¬ (QuadraticMap.weightedSumSquares Q (algebraMap K Q ∘ a)).Anisotropic) ↔
      ∃ u v : Fin 9 → R, (u ≠ 0 ∨ v ≠ 0) ∧
        (∑ j, MvPolynomial.C (a j) * u j ^ 2) +
          p * (∑ j, MvPolynomial.C (a j) * v j ^ 2) = 0 ∧
        (∑ j, MvPolynomial.C (a j) * u j * v j) = 0

theorem main : H1 → H2 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hclass hchart K _ _ a b ha hnp hb
  dsimp only
  intro _ hn
  obtain ⟨u, v, hnz, he, ho⟩ := (hchart K a (radicandPolynomial b)).mp hn
  have hv : v ≠ 0 := by
    intro h0
    apply hnz.resolve_right (fun hv => hv h0)
    apply weighted_polynomial_eq_zero a ha
    simpa [h0] using he
  exact hyperbolic_of_binaryMultiple a (hclass K a b ha hnp hb ⟨u, v, hv, he, ho⟩)

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
