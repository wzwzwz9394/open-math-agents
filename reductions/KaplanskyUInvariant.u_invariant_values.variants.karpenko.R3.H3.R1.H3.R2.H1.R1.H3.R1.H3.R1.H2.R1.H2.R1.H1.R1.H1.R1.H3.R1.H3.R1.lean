import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Reduce chart anisotropy to Clifford structure and polynomial identities. -/

-- Credit: @bigdegenenergy

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1

open scoped BigOperators Matrix

private abbrev Diagonal {K : Type} [Field K] {n : ℕ} (a : Fin n → K) :=
  QuadraticMap.weightedSumSquares K a

private abbrev Even {K : Type} [Field K] (a : Fin 9 → K) :=
  CliffordAlgebra.even (Diagonal a)

private def Neighbor {K : Type} [Field K] (a : Fin 9 → K) : Prop :=
  ∃ (c : K) (u : Fin 4 → K) (T : (Fin 9 → K) →ₗ[K] (Fin 16 → K)),
    c ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ ∀ x,
      Diagonal (fun s : Fin 16 => ∏ j : Fin 4, if s.val.testBit j.val then u j else 1)
        (T x) = c * Diagonal a x

private abbrev R (K : Type) [Field K] := MvPolynomial (Fin 8) K

private noncomputable def chartPolynomial {K : Type} [Field K] (b : Fin 10 → K) : R K :=
  MvPolynomial.C ((b (Fin.castSucc (Fin.last 8)))⁻¹ * b (Fin.last 9)) +
    ∑ k : Fin 8, MvPolynomial.C ((b (Fin.castSucc (Fin.last 8)))⁻¹ *
      b k.castSucc.castSucc) * MvPolynomial.X k ^ 2

private theorem moduleSize {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (h : n * n * d = 256) (hlt : d < 16) :
    ∃ k : ℕ, k * (n * d) = 32 := by
  have hn' : n ≤ 16 := by
    have h₁ : n * n ≤ 256 := by nlinarith [Nat.mul_le_mul_left (n * n) hd]
    by_contra! hn'
    have h₂ : 17 * 17 ≤ n * n := Nat.mul_le_mul hn' hn'
    omega
  interval_cases n <;> norm_num at h ⊢ <;> try omega
  all_goals first | exact ⟨1, by omega⟩ | exact ⟨2, by omega⟩

private noncomputable def matrixAction {K D : Type} [Field K] [DivisionRing D] [Algebra K D]
    (n k : ℕ) : Matrix (Fin n) (Fin n) D →ₐ[K] Module.End K (Fin k → Fin n → D) where
  toFun M := LinearMap.pi fun i =>
    (Matrix.mulVecBilin K K M).comp (LinearMap.proj i)
  map_one' := by
    apply LinearMap.ext
    intro v
    funext i j
    change ((1 : Matrix (Fin n) (Fin n) D) *ᵥ v i) j = v i j
    rw [Matrix.one_mulVec]
  map_mul' M N := by
    apply LinearMap.ext
    intro v
    funext i j
    change ((M * N) *ᵥ v i) j = (M *ᵥ (N *ᵥ v i)) j
    rw [Matrix.mulVec_mulVec]
  map_zero' := by
    apply LinearMap.ext
    intro v
    funext i j
    change ((0 : Matrix (Fin n) (Fin n) D) *ᵥ v i) j = 0
    rw [Matrix.zero_mulVec]
    rfl
  map_add' M N := by
    apply LinearMap.ext
    intro v
    funext i j
    change ((M + N) *ᵥ v i) j = (M *ᵥ v i) j + (N *ᵥ v i) j
    rw [Matrix.add_mulVec]
    rfl
  commutes' r := by
    apply LinearMap.ext
    intro v
    funext i j
    change ((algebraMap K (Matrix (Fin n) (Fin n) D) r) *ᵥ v i) j = r • v i j
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl

private theorem divisionDimension {K : Type} [Field K] (a : Fin 9 → K)
    (hdim : Module.finrank K (Even a) = 256)
    (hrep : ¬ Nonempty (Even a →ₐ[K] Module.End K (Fin 32 → K)))
    {n : ℕ} [NeZero n] {D : Type} [DivisionRing D] [Algebra K D] [Module.Finite K D]
    (e : Even a ≃ₐ[K] Matrix (Fin n) (Fin n) D) :
    16 ≤ Module.finrank K D := by
  by_contra! hd
  have hsize := e.toLinearEquiv.finrank_eq
  rw [hdim, Module.finrank_matrix, Fintype.card_fin] at hsize
  have hdpos : 0 < Module.finrank K D := Module.finrank_pos
  obtain ⟨k, hk⟩ := moduleSize (Nat.pos_of_ne_zero (NeZero.ne n)) hdpos hsize.symm hd
  have hV : Module.finrank K (Fin k → Fin n → D) = Module.finrank K (Fin 32 → K) := by
    simp [Module.finrank_pi_fintype, Finset.sum_const, hk]
  let v := LinearEquiv.ofFinrankEq (Fin k → Fin n → D) (Fin 32 → K) hV
  let c : Module.End K (Fin k → Fin n → D) →ₐ[K] Module.End K (Fin 32 → K) :=
    { v.conjRingEquiv.toRingHom with
      commutes' := fun r => by
        apply LinearMap.ext
        intro x
        change v (r • v.symm x) = r • x
        simp }
  exact hrep ⟨c.comp ((matrixAction n k).comp e.toAlgHom)⟩

private theorem clearChartDenominators {K : Type} [Field K] [CharZero K]
    (a : Fin 9 → K) (b : Fin 10 → K)
    (hpoly : ∀ x y : Fin 9 → R K,
      (∑ i, MvPolynomial.C (a i) * (x i ^ 2 - chartPolynomial b * y i ^ 2)) = 0 →
      (∑ i, MvPolynomial.C (a i) * (x i * y i)) = 0 → x = 0 ∧ y = 0) :
    let L := FractionRing (R K)
    let Q := QuadraticAlgebra L (algebraMap (R K) L (-chartPolynomial b)) 0
    (QuadraticMap.weightedSumSquares Q (algebraMap K Q ∘ a)).Anisotropic := by
  classical
  let L := FractionRing (R K)
  let m : R K →+* L := algebraMap (R K) L
  let Q := QuadraticAlgebra L (m (-chartPolynomial b)) 0
  change (QuadraticMap.weightedSumSquares Q (algebraMap K Q ∘ a)).Anisotropic
  intro z hz
  change z = (0 : Fin 9 → Q)
  simp only [QuadraticMap.weightedSumSquares_apply, Function.comp_apply, smul_eq_mul,
    ← pow_two] at hz
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (R K)) (Sum.elim (fun i : Fin 9 => (z i).re) (fun i : Fin 9 => (z i).im))
  choose x hx using fun i : Fin 9 => hs (Sum.inl i)
  choose y hy using fun i : Fin 9 => hs (Sum.inr i)
  have hmx (i : Fin 9) : m (x i) = m s * (z i).re := by
    simpa [Algebra.smul_def] using hx i
  have hmy (i : Fin 9) : m (y i) = m s * (z i).im := by
    simpa [Algebra.smul_def] using hy i
  have hinj : Function.Injective m := IsFractionRing.injective _ _
  have hs0 : m s ≠ 0 := (map_ne_zero_iff m hinj).2 (nonZeroDivisors.ne_zero s.property)
  have hre' := congrArg (QuadraticAlgebra.reₗ (m (-chartPolynomial b)) 0) hz
  have him' := congrArg (QuadraticAlgebra.imₗ (m (-chartPolynomial b)) 0) hz
  rw [map_sum, map_zero] at hre' him'
  have hre : ∑ i : Fin 9, (algebraMap K L (a i)) *
      ((z i).re ^ 2 - m (chartPolynomial b) * (z i).im ^ 2) = 0 := by
    calc
      _ = ∑ i : Fin 9, QuadraticAlgebra.reₗ (m (-chartPolynomial b)) 0
          (algebraMap K Q (a i) * z i ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        change _ = ((algebraMap K Q (a i)) * z i ^ 2).re
        rw [pow_two (z i)]
        let u := (z i).re
        let v := (z i).im
        let δ := m (-chartPolynomial b)
        change _ = algebraMap K L (a i) * (u * u + δ * v * v) +
          δ * 0 * (u * v + v * u + 0 * v * v)
        have identity (c x y r p : L) (h : r = -p) :
            c * (x ^ 2 - p * y ^ 2) = c * (x * x + r * y * y) +
              r * 0 * (x * y + y * x + 0 * y * y) := by
          rw [h]
          ring
        exact identity _ u v δ (m (chartPolynomial b)) (map_neg m _)
      _ = 0 := hre'
  have him2 : ∑ i : Fin 9, (algebraMap K L (a i)) *
      (2 * ((z i).re * (z i).im)) = 0 := by
    calc
      _ = ∑ i : Fin 9, QuadraticAlgebra.imₗ (m (-chartPolynomial b)) 0
          (algebraMap K Q (a i) * z i ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        change _ = ((algebraMap K Q (a i)) * z i ^ 2).im
        rw [pow_two (z i)]
        let u := (z i).re
        let v := (z i).im
        let δ := m (-chartPolynomial b)
        change _ = algebraMap K L (a i) * (u * v + v * u + 0 * v * v) +
          0 * (u * u + δ * v * v) + 0 * 0 * (u * v + v * u + 0 * v * v)
        ring
      _ = 0 := him'
  have hmap (c : K) : m (MvPolynomial.C c) = algebraMap K L c :=
    (IsScalarTower.algebraMap_apply K (R K) L c).symm
  have hxpoly : ∑ i, MvPolynomial.C (a i) *
      (x i ^ 2 - chartPolynomial b * y i ^ 2) = 0 := by
    apply hinj
    rw [map_sum, map_zero, ← mul_zero (m s ^ 2), ← hre, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul, map_sub, map_pow, hmx, hmy, hmap]
    ring
  have hypoly : ∑ i, MvPolynomial.C (a i) * (x i * y i) = 0 := by
    apply hinj
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    have hprod : 2 * m (∑ i, MvPolynomial.C (a i) * (x i * y i)) = 0 := by
      calc
        _ = m s ^ 2 * (∑ i : Fin 9, (algebraMap K L (a i)) *
            (2 * ((z i).re * (z i).im))) := by
          simp only [map_sum, map_mul, hmx, hmy, hmap, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := by simp only [him2, mul_zero]
    rw [map_zero]
    exact (mul_eq_zero.mp hprod).resolve_left (by norm_num)
  obtain ⟨hx0, hy0⟩ := hpoly x y hxpoly hypoly
  funext i
  apply QuadraticAlgebra.ext
  · have hi := hmx i
    rw [hx0, Pi.zero_apply, map_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hs0
  · have hi := hmy i
    rw [hy0, Pi.zero_apply, map_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hs0

def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K),
    (Diagonal a).Anisotropic → Module.finrank K (Even a) = 256

def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K),
    (Diagonal a).Anisotropic → IsSimpleRing (Even a)

-- Polynomial form of the anisotropy consequence of Izhboldin's Theorem 7.3.
-- The matrix decomposition with division component of dimension at least 16
-- expresses Schur index at least four.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K) (b : Fin 10 → K),
    (Diagonal a).Anisotropic → ¬ Neighbor a → (Diagonal b).Anisotropic →
    ∀ (n : ℕ) (D : Type) [DivisionRing D] [Algebra K D],
      0 < n → 16 ≤ Module.finrank K D →
      Nonempty (Even a ≃ₐ[K] Matrix (Fin n) (Fin n) D) →
      ∀ x y : Fin 9 → R K,
        (∑ i, MvPolynomial.C (a i) * (x i ^ 2 - chartPolynomial b * y i ^ 2)) = 0 →
        (∑ i, MvPolynomial.C (a i) * (x i * y i)) = 0 →
        x = 0 ∧ y = 0

theorem main : H1 → H2 → H3 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro hdim hsimple hpoly K _ _ a b ha hn hr hb
  change (Diagonal a).Anisotropic at ha
  change ¬ Neighbor a at hn
  change ¬ Nonempty (Even a →ₐ[K] Module.End K (Fin 32 → K)) at hr
  change (Diagonal b).Anisotropic at hb
  have hd := hdim K a ha
  let _ : IsSimpleRing (Even a) := hsimple K a ha
  let _ : Module.Finite K (Even a) := Module.finite_of_finrank_pos (hd.symm ▸ (by decide : 0 < 256))
  let _ : IsArtinianRing (Even a) := IsArtinianRing.of_finite K _
  obtain ⟨n, hn0, D, dr, alg, fin, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K (Even a)
  have hi := divisionDimension a hd hr e
  exact clearChartDenominators a b
    (hpoly K a b ha hn hb n D (Nat.pos_of_ne_zero (NeZero.ne n)) hi ⟨e⟩)

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
