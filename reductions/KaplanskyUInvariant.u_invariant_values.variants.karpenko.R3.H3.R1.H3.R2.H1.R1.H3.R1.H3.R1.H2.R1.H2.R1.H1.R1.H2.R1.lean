import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
open scoped BigOperators QuadraticAlgebra

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
private abbrev R (K : Type) [Field K] := MvPolynomial (Fin 8) K
private abbrev L (K : Type) [Field K] := FractionRing (R K)
private abbrev pivot : Fin 10 := Fin.castSucc (Fin.last 8)

private noncomputable def radicandPolynomial {K : Type} [Field K] (b : Fin 10 → K) : R K :=
  -(MvPolynomial.C ((b pivot)⁻¹ * b (Fin.last 9)) + ∑ k : Fin 8,
    MvPolynomial.C ((b pivot)⁻¹ * b k.castSucc.castSucc) * MvPolynomial.X k ^ 2)

private noncomputable def radicand {K : Type} [Field K] (b : Fin 10 → K) : L K :=
  algebraMap (R K) (L K) (radicandPolynomial b)

private abbrev CoordinateRing {K : Type} [Field K] (b : Fin 10 → K) :=
  AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (radicandPolynomial b))

private abbrev FunctionField {K : Type} [Field K] (b : Fin 10 → K) :=
  QuadraticAlgebra (L K) (radicand b) 0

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

private theorem chart_embedding {K : Type} [Field K] (b : Fin 10 → K)
    (hns : ∀ x : L K, x ^ 2 ≠ radicand b) :
    ∃ f : CoordinateRing b →ₐ[K] FunctionField b, Function.Injective f := by
  let _ : Fact (∀ x : L K, x ^ 2 ≠ radicand b + 0 * x) :=
    ⟨by simpa only [zero_mul, add_zero] using hns⟩
  let p : Polynomial (R K) := Polynomial.X ^ 2 - Polynomial.C (radicandPolynomial b)
  let i : R K →+* L K := algebraMap (R K) (L K)
  have hp : p.map i = Polynomial.X ^ 2 - Polynomial.C (radicand b) := by
    simp [p, i, radicand]
  have hirr : Irreducible (p.map i) := by
    rw [hp]
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [Polynomial.natDegree_X_pow_sub_C]
      decide
    · intro x hx
      have hzero : x ^ 2 - radicand b = 0 := by simpa [Polynomial.IsRoot] using hx
      exact hns x (sub_eq_zero.mp hzero)
  let _ : Fact (Irreducible (p.map i)) := ⟨hirr⟩
  have hroot : (ω : FunctionField b) * ω = algebraMap (L K) (FunctionField b) (radicand b) := by
    rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  let g : AdjoinRoot (p.map i) →+* FunctionField b :=
    AdjoinRoot.lift (algebraMap (L K) (FunctionField b)) ω (by rw [hp]; simp [pow_two, hroot])
  let f := g.comp (AdjoinRoot.map i p (p.map i) dvd_rfl)
  refine ⟨{ f with commutes' := ?_ }, g.injective.comp ?_⟩
  · intro c
    change g (AdjoinRoot.map i p (p.map i) dvd_rfl (AdjoinRoot.of p (MvPolynomial.C c))) = _
    rw [AdjoinRoot.map_of]
    change AdjoinRoot.lift _ _ _ (AdjoinRoot.of (p.map i) (i (MvPolynomial.C c))) = _
    rw [AdjoinRoot.lift_of]
    rfl
  · exact injective_adjoinRoot_map i (IsFractionRing.injective (R K) (L K)) p
      (Polynomial.monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0))

private theorem anisotropic_of_injective {K S T : Type} [Field K] [CommRing S] [CommRing T]
    [Algebra K S] [Algebra K T] (f : S →ₐ[K] T) (hf : Function.Injective f)
    (a : Fin 9 → K)
    (ha : (QuadraticMap.weightedSumSquares T (algebraMap K T ∘ a)).Anisotropic) :
    (QuadraticMap.weightedSumSquares S (algebraMap K S ∘ a)).Anisotropic := by
  intro x hx
  have hsum : QuadraticMap.weightedSumSquares T (algebraMap K T ∘ a) (f ∘ x) = 0 := by
    simpa only [QuadraticMap.weightedSumSquares_apply, Function.comp_apply,
      smul_eq_mul, map_sum, map_mul, AlgHom.commutes, map_zero] using congrArg f hx
  have h := ha _ hsum
  funext j
  apply hf
  simpa only [Function.comp_apply, Pi.zero_apply, map_zero] using congrFun h j


private abbrev Anisotropic {K : Type} [Field K] {n : ℕ} (a : Fin n → K) : Prop :=
  ∀ x : Fin n → K, (∑ j, a j * x j ^ 2) = 0 → x = 0

private abbrev PfisterNeighbor {K : Type} [Field K] (a : Fin 9 → K) : Prop :=
  ∃ (c : K) (u : Fin 4 → K) (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
    c ≠ 0 ∧ (∀ j, u j ≠ 0) ∧
    ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
      c * ∑ j, a j * x j ^ 2

private abbrev IndexEight {K : Type} [Field K] (a : Fin 9 → K) : Prop :=
  ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra K D)
    (_ : Module.Finite K D) (_ : NoZeroDivisors D),
    Module.finrank K D = 4 ^ (4 - 1 : ℕ) ∧
    Nonempty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
      Matrix (Fin 2) (Fin 2) D)

-- The radicand defines a quadratic field over the rational function field.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (b : Fin 10 → K),
    (∀ y : Fin 10 → K, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let i : Fin 10 := Fin.castSucc (Fin.last 8)
    let d : L := algebraMap R L
      (-(MvPolynomial.C ((b i)⁻¹ * b (Fin.last 9)) + ∑ k : Fin 8,
        MvPolynomial.C ((b i)⁻¹ * b k.castSucc.castSucc) * MvPolynomial.X k ^ 2))
    ∀ x : L, x ^ 2 ≠ d

namespace Spin

open CliffordAlgebra

private abbrev V (G : Type) [Field G] := Fin 5 → G
private abbrev A (G : Type) [Field G] := CliffordAlgebra (0 : QuadraticForm G (V G))

private noncomputable def dotDual (G : Type) [Field G] : V G →ₗ[G] Module.Dual G (V G) :=
  ∑ i, (LinearMap.proj i : V G →ₗ[G] G).smulRight (LinearMap.proj i)

theorem dotDual_apply {G : Type} [Field G] (v u : V G) :
    dotDual G v u = ∑ i, v i * u i := by
  simp [dotDual, smul_eq_mul]

private noncomputable def action (G : Type) [Field G] :
    V G × V G →ₗ[G] Module.End G (A G) :=
  ((Algebra.lmul G (A G)).toLinearMap ∘ₗ ι (0 : QuadraticForm G (V G)) ∘ₗ
    LinearMap.fst G (V G) (V G)) +
  (contractLeft ∘ₗ dotDual G ∘ₗ LinearMap.snd G (V G) (V G))

theorem action_square {G : Type} [Field G] (u v : V G) (z : A G) :
    action G (u,v) (action G (u,v) z) = (∑ i, v i * u i) • z := by
  let Q : QuadraticForm G (V G) := 0
  let j := ι Q u
  let d := dotDual G v
  change j * (j * z + contractLeft d z) + contractLeft d (j * z + contractLeft d z) = _
  rw [mul_add, ← mul_assoc j j z, ι_sq_scalar, zero_apply, map_zero, zero_mul,
    zero_add, map_add, contractLeft_contractLeft, add_zero,
    contractLeft_ι_mul, add_sub_cancel]
  rw [dotDual_apply]

theorem finrank_action {G : Type} [Field G] [Invertible (2 : G)] :
    Module.finrank G (A G) = 32 := by
  let B := ((Module.finBasis G (V G)).ExteriorAlgebra)
  have hV : Module.finrank G (V G) = 5 := by simp [V, Module.finrank_fintype_fun_eq_card]
  rw [LinearEquiv.finrank_eq (equivExterior (0 : QuadraticForm G (V G)))]
  rw [Module.finrank_eq_card_basis B]
  simp [Fintype.card_finset, hV]

theorem matrix_module_bound {K D W : Type} [Field K] [DivisionRing D] [Algebra K D] [Module.Finite K D]
    [AddCommGroup W] [Module K W] [Nontrivial W] [FiniteDimensional K W]
    (f : Matrix (Fin 2) (Fin 2) D →ₐ[K] Module.End K W) :
    2 * Module.finrank K D ≤ Module.finrank K W := by
  classical
  let e00 : Matrix (Fin 2) (Fin 2) D := Matrix.single 0 0 1
  let e11 : Matrix (Fin 2) (Fin 2) D := Matrix.single 1 1 1
  have hne : f e00 ≠ 0 := by
    intro h0
    have h1 : f e11 = 0 := by
      have hE : e11 = Matrix.single 1 0 1 * e00 * Matrix.single 0 1 1 := by
        simp [e11, e00]
      rw [hE, map_mul, map_mul, h0, mul_zero, zero_mul]
    have ht : e00 + e11 = 1 := by
      simpa [e00, e11, Fin.sum_univ_two] using
        (Matrix.sum_single_one : (∑ i : Fin 2, Matrix.single i i (1 : D)) = 1)
    have hOne : (1 : Module.End K W) = 0 := by
      rw [← map_one f, ← ht, map_add, h0, h1, add_zero]
    exact one_ne_zero hOne
  obtain ⟨x, hx⟩ : ∃ x : W, f e00 x ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  let v := f e00 x
  have hv : f e00 v = v := by
    have hE : e00 * e00 = e00 := by simp [e00]
    change (f e00 * f e00) x = f e00 x
    rw [← map_mul, hE]
  let col : (Fin 2 → D) →ₗ[K] Matrix (Fin 2) (Fin 2) D :=
    { toFun := fun d => Matrix.of (fun i j => if j = 0 then d i else 0)
      map_add' := by
        intro a b
        ext i j
        by_cases h : j = 0 <;> simp [h]
      map_smul' := by
        intro a b
        ext i j
        by_cases h : j = 0 <;> simp [h] }
  let g : (Fin 2 → D) →ₗ[K] W := (LinearMap.applyₗ v).comp (f.toLinearMap.comp col)
  have hg : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro a ha
    funext i
    by_contra hi
    have hi' : a i ≠ 0 := hi
    let r : Matrix (Fin 2) (Fin 2) D := Matrix.single 0 i ((a i)⁻¹)
    have hr : r * col a = e00 := by
      ext k j
      by_cases hk : k = 0
      · subst k
        rw [Matrix.single_mul_apply_same]
        by_cases hj : j = 0
        · subst j
          simp [col, e00, inv_mul_cancel₀ hi']
        · simp [col, e00, Matrix.single, hj, Ne.symm hj]
      · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hk]
        simp [e00, Matrix.single, Ne.symm hk]
    change f (col a) v = 0 at ha
    have h0 : f e00 v = 0 := by
      rw [← hr, map_mul]
      change f r (f (col a) v) = 0
      rw [ha, map_zero]
    exact hx (hv.symm.trans h0)
  simpa [Module.finrank_pi_fintype, Fin.sum_univ_two, two_mul] using LinearMap.finrank_le_finrank_of_injective hg


theorem no_small_clifford_rep {K G : Type} [Field K] [CharZero K] [Field G] [Algebra K G]
    [Module.Finite K G] (a : Fin 9 → K) (hG : Module.finrank K G ≤ 2)
    (hindex : ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (_ : Algebra K D)
      (_ : Module.Finite K D) (_ : NoZeroDivisors D),
      Module.finrank K D = 4 ^ (4 - 1 : ℕ) ∧
      Nonempty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 2) (Fin 2) D))
    (j : (Fin 9 → K) →ₗ[K] (V G × V G))
    (hj : ∀ x, (∑ i, (j x).2 i * (j x).1 i) =
      algebraMap K G (∑ k, a k * x k ^ 2)) : False := by
  let _ : Invertible (2 : G) := invertibleOfNonzero
    (NeZero.nat_of_injective (n := 2) (algebraMap K G).injective).out
  let _ : Module.Finite G (A G) :=
    Module.finite_of_finrank_pos (by rw [finrank_action]; decide)
  let W := Fin 32 → G
  let E : A G ≃ₗ[G] W := ((Module.finBasis G (A G)).reindex (finCongr finrank_action)).equivFun
  let conjugate : Module.End G (A G) →ₗ[G] Module.End G W :=
    { toFun := fun f => E.toLinearMap.comp (f.comp E.symm.toLinearMap)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  let restrict : Module.End G W →ₗ[K] Module.End K W :=
    { toFun := fun f => f.restrictScalars K
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let t := restrict.comp (((conjugate.comp (action G)).restrictScalars K).comp j)
  let q := QuadraticMap.weightedSumSquares K a
  have ht (x : Fin 9 → K) : t x * t x = algebraMap K (Module.End K W) (q x) := by
    apply LinearMap.ext
    intro z
    change E (action G (j x) (E.symm (E (action G (j x) (E.symm z))))) = q x • z
    rw [E.symm_apply_apply]
    rw [show action G (j x) (action G (j x) (E.symm z)) =
        (∑ i, (j x).2 i * (j x).1 i) • E.symm z from action_square _ _ _, hj, map_smul,
      E.apply_symm_apply]
    have heq : algebraMap K G (∑ k, a k * x k ^ 2) = algebraMap K G (q x) := by
      simp only [q, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, pow_two]
    rw [heq]
    ext i
    exact (Algebra.smul_def _ _).symm
  have hrank : Module.finrank K W ≤ 64 := by
    change Module.finrank K (Fin 32 → G) ≤ 64
    rw [Module.finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact Nat.mul_le_mul_left 32 hG
  obtain ⟨D, _, _, _, _, _, hdim, ⟨e⟩⟩ := hindex
  let _ : IsDomain D := NoZeroDivisors.to_isDomain D
  let _ : DivisionRing D := divisionRingOfFiniteDimensional K D
  let f := ((CliffordAlgebra.lift q ⟨t, ht⟩).comp (CliffordAlgebra.even q).val).comp e.symm.toAlgHom
  have h := (matrix_module_bound f).trans hrank
  rw [hdim] at h
  norm_num at h

end Spin

-- Consequence of Izhboldin, Some New Results Concerning Isotropy of Low-dimensional Forms, Corollary 3.8.
-- See also Karpenko, Izhboldin’s Results on Stably Birational Equivalence of Quadrics, Corollary 5.2.
-- The nine-form is similar to a subform of a ten-dimensional binary multiple.
-- Splitting the binary factor gives the hyperbolic form in this statement.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K) (b : Fin 10 → K),
    (∀ x : Fin 9 → K, (∑ j, a j * x j ^ 2) = 0 → x = 0) →
    ¬ (∃ (c : K) (u : Fin 4 → K) (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
      c ≠ 0 ∧ (∀ j, u j ≠ 0) ∧
      ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
        c * ∑ j, a j * x j ^ 2) →
    (∀ y : Fin 10 → K, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let i : Fin 10 := Fin.castSucc (Fin.last 8)
    let d : L := algebraMap R L
      (-(MvPolynomial.C ((b i)⁻¹ * b (Fin.last 9)) + ∑ k : Fin 8,
        MvPolynomial.C ((b i)⁻¹ * b k.castSucc.castSucc) * MvPolynomial.X k ^ 2))
    (∀ x : L, x ^ 2 ≠ d) →
    let Q := QuadraticAlgebra L d 0
    ¬ (QuadraticMap.weightedSumSquares Q (algebraMap K Q ∘ a)).Anisotropic →
    ∃ (G : Type) (_ : Field G) (_ : Algebra K G) (_ : Module.Finite K G),
      Module.finrank K G ≤ 2 ∧
      ∃ j : (Fin 9 → K) →ₗ[K] ((Fin 5 → G) × (Fin 5 → G)),
        ∀ x, (∑ i, (j x).2 i * (j x).1 i) = algebraMap K G (∑ k, a k * x k ^ 2)

theorem main : H1 → H2 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hnonsquare hclass K _ _ a b ha hnp hindex hb
  have hns := hnonsquare K b hb
  obtain ⟨f, hf⟩ := chart_embedding b hns
  apply anisotropic_of_injective f hf a
  by_contra hn
  obtain ⟨G, _, _, _, hG, j, hj⟩ := hclass K a b ha hnp hb hns hn
  exact Spin.no_small_clifford_rep a hG hindex j hj

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
