import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
This reduction uses the essential-form criterion for a nine-dimensional quadratic form.
The other inputs give the Clifford dimension, the Pfister module, and the chart comparison.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

open scoped BigOperators

private abbrev Diagonal {K : Type} [Field K] {n : ℕ} (a : Fin n → K) :
    QuadraticForm K (Fin n → K) :=
  QuadraticMap.weightedSumSquares K a

private abbrev Even {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (q : QuadraticForm K M) :=
  CliffordAlgebra.even q

private def Pfister {K : Type} [Field K] (u : Fin 4 → K) :
    QuadraticForm K (Fin 16 → K) :=
  QuadraticMap.weightedSumSquares K (fun s => ∏ j : Fin 4, if s.val.testBit j.val then u j else 1)

private def Neighbor {K : Type} [Field K] (a : Fin 9 → K) : Prop :=
  ∃ (c : K) (u : Fin 4 → K) (T : (Fin 9 → K) →ₗ[K] (Fin 16 → K)),
    c ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ ∀ x, Pfister u (T x) = c * Diagonal a x

private abbrev EndSpace (K : Type) [Field K] (n : ℕ) := Module.End K (Fin n → K)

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

-- The even half of the Clifford algebra in dimension nine has dimension 256.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K),
    (Diagonal a).Anisotropic →
    Module.Finite K (Even (Diagonal a)) ∧ 256 ≤ Module.finrank K (Even (Diagonal a))

-- A four-fold Pfister form has a 128-dimensional even Clifford module.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (u : Fin 4 → K),
    (∀ j, u j ≠ 0) → Nonempty (Even (Pfister u) →ₐ[K] EndSpace K 128)

-- Izhboldin, Fields of u-invariant 9, Theorem 7.3, in the quadratic model.
-- The lack of a 32-dimensional module excludes Schur indices one and two.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K) (b : Fin 10 → K),
    (Diagonal a).Anisotropic → ¬ Neighbor a →
    ¬ Nonempty (Even (Diagonal a) →ₐ[K] EndSpace K 32) →
    (Diagonal b).Anisotropic →
    (QuadraticMap.weightedSumSquares (ChartQuadratic b)
      (algebraMap K (ChartQuadratic b) ∘ a)).Anisotropic

-- Comparison of the affine coordinate-ring field with the quadratic model.
def H4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (b : Fin 10 → K) [IsDomain (Chart b)],
    (Diagonal b).Anisotropic → Nonempty (FractionRing (Chart b) →ₐ[K] ChartQuadratic b)

theorem evenSimilarity
    {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {q : QuadraticForm K V} {p : QuadraticForm K W}
    (T : V →ₗ[K] W) (c : K) (hc : c ≠ 0) (h : ∀ x, p (T x) = c * q x) :
    Nonempty (Even q →ₐ[K] Even p) :=
  ⟨CliffordAlgebra.even.lift q
    { bilin := LinearMap.mk₂ K
        (fun x y => c⁻¹ • (CliffordAlgebra.even.ι p).bilin (T x) (T y))
        (by intros; simp [smul_add])
        (by intros; simp [smul_smul, mul_comm])
        (by intros; simp [smul_add])
        (by intros; simp [smul_smul, mul_comm])
      contract := fun x => by
        rw [LinearMap.mk₂_apply, (CliffordAlgebra.even.ι p).contract, h,
          Algebra.smul_def, ← map_mul, inv_mul_cancel_left₀ hc]
      contract_mid := fun x y z => by
        simp only [LinearMap.mk₂_apply, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          (CliffordAlgebra.even.ι p).contract_mid, h, smul_smul]
        congr 1
        field_simp }⟩

theorem noSmallRepresentation {K : Type} [Field K] [CharZero K]
    (a : Fin 9 → K) [FiniteDimensional K (Even (Diagonal a))]
    (hd : NoZeroDivisors (Even (Diagonal a))) (hr : 256 ≤ Module.finrank K (Even (Diagonal a)))
    (n : ℕ) (hn : n < 256) (np : 0 < n) :
    ¬ Nonempty (Even (Diagonal a) →ₐ[K] EndSpace K n) := by
  rintro ⟨f⟩
  let _ : NoZeroDivisors (Even (Diagonal a)) := hd
  let _ : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  let _ : IsDomain (Even (Diagonal a)) := NoZeroDivisors.to_isDomain _
  let w : Fin n → K := fun _ => 1
  have hw : w ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, np⟩)
  let ev : Even (Diagonal a) →ₗ[K] (Fin n → K) :=
    (LinearMap.applyₗ w).comp f.toLinearMap
  have hker (x : Even (Diagonal a)) (hx : ev x = 0) : x = 0 := by
    by_contra h
    obtain ⟨y, hy⟩ := FiniteDimensional.exists_mul_eq_one K h
    have hy' : y * x = 1 := (mul_eq_one_comm.mp hy)
    have contradiction : w = 0 := by
      calc
        w = f (y * x) w := by rw [hy', map_one]; rfl
        _ = f y (f x w) := by rw [map_mul]; rfl
        _ = 0 := by change f y (ev x) = 0; rw [hx, map_zero]
    exact hw contradiction
  have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hker))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
  omega


-- Izhboldin's dimension-ten preservation theorem applies to essential forms.
-- The small representation test excludes index one and index two.
theorem main : H1 → H2 → H3 → H4 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro hdim hpf hstay hchart K _ _ a b hD ha hd hb _
  let _ : IsDomain (Chart b) := hD
  have ha' : (Diagonal a).Anisotropic := by
    intro x hx
    exact ha x (by simpa [QuadraticMap.weightedSumSquares_apply, pow_two] using hx)
  have hb' : (Diagonal b).Anisotropic := by
    intro x hx
    exact hb x (by simpa [QuadraticMap.weightedSumSquares_apply, pow_two] using hx)
  obtain ⟨hf, hr⟩ := hdim K a ha'
  let _ : FiniteDimensional K (Even (Diagonal a)) := hf
  have hn : ¬ Neighbor a := by
    rintro ⟨c, u, T, hc, hu, hT⟩
    obtain ⟨rep⟩ := hpf K u hu
    obtain ⟨f⟩ := evenSimilarity T c hc hT
    exact noSmallRepresentation a hd hr 128 (by decide) (by decide) ⟨rep.comp f⟩
  have hkeep :=
    hstay K a b ha' hn (noSmallRepresentation a hd hr 32 (by decide) (by decide)) hb'
  obtain ⟨f⟩ := hchart K b hb'
  let F := FractionRing (Chart b)
  change (Diagonal (algebraMap (Chart b) F ∘ algebraMap K (Chart b) ∘ a)).Anisotropic
  intro x hx
  have hh : (QuadraticMap.weightedSumSquares (ChartQuadratic b)
      (algebraMap K (ChartQuadratic b) ∘ a)) (f ∘ x) = 0 := by
    have haMap (k : Fin 9) :
        f (algebraMap (Chart b) F (algebraMap K (Chart b) (a k))) =
          algebraMap K (ChartQuadratic b) (a k) := by
      rw [← IsScalarTower.algebraMap_apply K (Chart b) F, AlgHom.commutes]
    simpa only [QuadraticMap.weightedSumSquares_apply, Function.comp_apply,
      smul_eq_mul, map_sum, map_mul, map_zero, haMap] using congrArg f hx
  have hz := hkeep (f ∘ x) hh
  funext k
  apply f.injective
  change f (x k) = f 0
  rw [map_zero]
  exact congrFun hz k

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
