import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1
import Mathlib

/-! Reduce the chart extension to polynomial pair equations and Pfister Gram equations. -/

-- Credit: @bigdegenenergy

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1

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
private abbrev Frac (K : Type) [Field K] := FractionRing (R K)
private abbrev pivot : Fin 10 := Fin.castSucc (Fin.last 8)

private noncomputable def radicand {K : Type} [Field K] (b : Fin 10 → K) : Frac K :=
  -(algebraMap K (Frac K) (b pivot))⁻¹ *
    (algebraMap K (Frac K) (b (Fin.last 9)) + ∑ k : Fin 8,
      algebraMap K (Frac K) (b k.castSucc.castSucc) *
        algebraMap (R K) (Frac K) (X k) ^ 2)

private abbrev Chart {K : Type} [Field K] (b : Fin 10 → K) :=
  QuadraticAlgebra (Frac K) (radicand b) 0

private noncomputable def chartPolynomial {K : Type} [Field K] (b : Fin 10 → K) : R K :=
  C ((b pivot)⁻¹ * b (Fin.last 9)) + ∑ k : Fin 8,
    C ((b pivot)⁻¹ * b k.castSucc.castSucc) * X k ^ 2


private def pfisterCoeffs {S : Type*} [CommRing S] (u : Fin 4 → S)
    (s : Fin 4 → Bool) : S :=
  ∏ j, if s j then u j else 1

private def GramWitness {S : Type*} [CommRing S] (a : Fin 9 → S) : Prop :=
  ∃ (c : S) (u : Fin 4 → S) (v : Fin 9 → (Fin 4 → Bool) → S),
    c ≠ 0 ∧ (∀ j, u j ≠ 0) ∧
    (∀ i, value (pfisterCoeffs u) (v i) = c * a i) ∧
    (∀ i j, i ≠ j → pairing (pfisterCoeffs u) (v i) (v j) = 0)

private theorem binaryPair_of_isotropy {K : Type} [Field K] [CharZero K] {a : Fin 9 → K}
    (hAn : Anisotropic (algebraMap K (Frac K) ∘ a)) (b : Fin 10 → K)
    (z : Fin 9 → Chart b) (hz : z ≠ 0)
    (hSum : (∑ j, algebraMap K (Chart b) (a j) * z j ^ 2) = 0) :
    HasPair (algebraMap K (Frac K) ∘ a) (-radicand b) := by
  let L := Frac K
  let δ := radicand b
  let q : (Fin 9 → L) → L :=
    fun w => ∑ j, algebraMap K L (a j) * w j ^ 2
  let u : Fin 9 → L := fun j => (z j).re
  let v : Fin 9 → L := fun j => (z j).im
  have hAnQ : ∀ w, q w = 0 → w = 0 := hAn
  have hRe : q u + δ * q v = 0 := by
    have h := congrArg (QuadraticAlgebra.reₗ δ 0) hSum
    rw [map_sum, map_zero] at h
    have hTerm (j : Fin 9) :
        QuadraticAlgebra.reₗ δ 0 (algebraMap K (Chart b) (a j) * z j ^ 2) =
          algebraMap K L (a j) * u j ^ 2 +
            δ * (algebraMap K L (a j) * v j ^ 2) := by
      change (algebraMap L (QuadraticAlgebra L δ 0) (algebraMap K L (a j)) * z j ^ 2).re = _
      simp only [u, v, pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
        QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero, add_zero]
      ring
    simpa only [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum] using h
  have hIm : (∑ j, algebraMap K L (a j) * u j * v j) = 0 := by
    have h := congrArg (QuadraticAlgebra.imₗ δ 0) hSum
    rw [map_sum, map_zero] at h
    have hTerm (j : Fin 9) :
        QuadraticAlgebra.imₗ δ 0 (algebraMap K (Chart b) (a j) * z j ^ 2) =
          2 * (algebraMap K L (a j) * u j * v j) := by
      change (algebraMap L (QuadraticAlgebra L δ 0) (algebraMap K L (a j)) * z j ^ 2).im = _
      simp only [u, v, pow_two, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
        QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero, add_zero]
      ring
    have heq : 2 * (∑ j, algebraMap K L (a j) * u j * v j) = 0 := by
      simpa only [hTerm, ← Finset.mul_sum] using h
    exact (mul_eq_zero.mp heq).resolve_left (by norm_num)
  have hv : q v ≠ 0 := by
    intro hqv
    have hv := hAnQ v hqv
    have hu := hAnQ u (by simpa [hqv] using hRe)
    apply hz
    funext j
    exact QuadraticAlgebra.ext (congrFun hu j) (congrFun hv j)
  exact ⟨u, v, by change q u = -δ * q v; linear_combination hRe, hIm, hv⟩



private theorem clearPair {R : Type*} [CommRing R] [IsDomain R] {L : Type*}
    [Field L] [Algebra R L] [IsFractionRing R L] {d : ℕ} (a : Fin d → R) (p : R)
    (h : HasPair ((algebraMap R L) ∘ a) (algebraMap R L p)) : HasPair a p := by
  classical
  obtain ⟨u, v, heq, horth, hv⟩ := h
  let inc := algebraMap R L
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) (Sum.elim u v)
  choose w hw using hb
  let u' := w ∘ Sum.inl
  let v' := w ∘ Sum.inr
  have hmapu (i : Fin d) : inc (u' i) = inc (b : R) * u i := by
    simpa only [inc, u', Function.comp_apply, Algebra.smul_def, Sum.elim_inl] using hw (Sum.inl i)
  have hmapv (i : Fin d) : inc (v' i) = inc (b : R) * v i := by
    simpa only [inc, v', Function.comp_apply, Algebra.smul_def, Sum.elim_inr] using hw (Sum.inr i)
  have hval (x : Fin d → R) (y : Fin d → L)
      (hxy : ∀ i, inc (x i) = inc (b : R) * y i) :
      inc (value a x) = (inc (b : R)) ^ 2 * value (inc ∘ a) y := by
    simp only [value, map_sum, map_mul, map_pow, hxy, Finset.mul_sum, Function.comp_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hdot : inc (pairing a u' v') =
      (inc (b : R)) ^ 2 * pairing (inc ∘ a) u v := by
    simp only [pairing, map_sum, map_mul, hmapu, hmapv, Finset.mul_sum, Function.comp_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨u', v', (IsFractionRing.injective R L) ?_,
    (IsFractionRing.injective R L) ?_, ?_⟩
  · change inc (value a u') = inc (p * value a v')
    rw [hval _ _ hmapu, map_mul, hval _ _ hmapv, heq]
    ring
  · change inc (pairing a u' v') = inc 0
    rw [hdot, horth, mul_zero, map_zero]
  · intro hv'
    have hbn : inc (b : R) ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero b.2 ((IsFractionRing.injective R L) (h0.trans inc.map_zero.symm))
    have ht := hval v' v hmapv
    rw [hv', map_zero] at ht
    exact (mul_ne_zero (pow_ne_zero _ hbn) hv) ht.symm

private theorem map_chartPolynomial {K : Type} [Field K] (b : Fin 10 → K) :
    algebraMap (R K) (Frac K) (chartPolynomial b) = -radicand b := by
  unfold chartPolynomial radicand
  rw [neg_mul, neg_neg, mul_add, Finset.mul_sum]
  simp only [map_mul, map_add, map_sum, map_pow]
  have hC (c : K) : algebraMap (R K) (Frac K) (C c) = algebraMap K (Frac K) c := rfl
  simp only [hC, map_inv₀, mul_assoc]

private theorem value_single {S : Type*} [CommRing S] {d : ℕ}
    (a : Fin d → S) (i : Fin d) : value a (Pi.single i 1) = a i := by
  classical
  unfold value
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem value_add {S : Type*} [CommRing S] {ι : Type*} [Fintype ι]
    (a x y : ι → S) :
    value a (x + y) = value a x + value a y + 2 * pairing a x y := by
  simp only [value, pairing, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem pairing_single {K : Type} [Field K] {a : Fin 9 → K}
    (i j : Fin 9) (hne : i ≠ j) : pairing a (Pi.single i 1) (Pi.single j 1) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k = i
  · subst k
    simp [Pi.single_eq_of_ne hne]
  · simp [Pi.single_eq_of_ne h]

private theorem gram_of_neighbor {K L : Type} [Field K] [Field L] [CharZero K]
    (a : Fin 9 → K) (b : Fin 10 → K) (f : K →+* L) (e : L ≃+* Chart b)
    (he : ∀ x, e (f x) = algebraMap K _ x)
    (h : PfisterNeighbor (f ∘ a)) : GramWitness (algebraMap K (Chart b) ∘ a) := by
  classical
  let _ : CharZero L :=
    ⟨fun m n h => Nat.cast_injective (f.injective (by simpa only [map_natCast] using h))⟩
  obtain ⟨c, u, T, hc, hu, hT⟩ := h
  change ∀ x, value (pfisterCoeffs u) (T x) = c * value (f ∘ a) x at hT
  let col (i : Fin 9) := T (Pi.single i 1)
  have hdiag (i : Fin 9) : value (pfisterCoeffs u) (col i) = c * f (a i) := by
    simpa only [value_single, Function.comp_apply, col] using hT (Pi.single i 1)
  have hoff (i j : Fin 9) (hne : i ≠ j) : pairing (pfisterCoeffs u) (col i) (col j) = 0 := by
    have hEq := hT (Pi.single i 1 + Pi.single j 1)
    rw [map_add, value_add, value_add, pairing_single i j hne, value_single, value_single] at hEq
    change value (pfisterCoeffs u) (col i) + value (pfisterCoeffs u) (col j) +
      2 * pairing (pfisterCoeffs u) (col i) (col j) =
      c * (f (a i) + f (a j) + 2 * 0) at hEq
    rw [hdiag, hdiag, mul_zero, add_zero, mul_add] at hEq
    exact (mul_eq_zero.mp (add_left_cancel (hEq.trans (add_zero _).symm))).resolve_left (by norm_num)
  have hW (s : Fin 4 → Bool) : e (pfisterCoeffs u s) = pfisterCoeffs (e ∘ u) s := by
    simp only [pfisterCoeffs, map_prod]
    exact Finset.prod_congr rfl fun j _ => by cases s j <;> simp
  refine ⟨e c, e ∘ u, fun i s => e (col i s),
    (map_ne_zero_iff e e.injective).2 hc, fun j => (map_ne_zero_iff e e.injective).2 (hu j), ?_, ?_⟩
  · intro i
    simpa only [value, map_sum, map_mul, map_pow, hW, he, Function.comp_apply] using congrArg e (hdiag i)
  · intro i j hij
    simpa only [pairing, map_sum, map_mul, hW, map_zero] using congrArg e (hoff i j hij)

/- Anisotropic diagonal forms remain anisotropic after adjoining independent variables. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K), Anisotropic a →
    Anisotropic (algebraMap K (Frac K) ∘ a)

/- The two component equations have no polynomial witness with nonzero denominator value. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K) (b : Fin 10 → K),
    Eligible a → Anisotropic b → ¬ HasPair (C ∘ a) (chartPolynomial b)

/- A Pfister embedding would give nine orthogonal columns with prescribed norms. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K) (b : Fin 10 → K),
    Eligible a → Anisotropic b → ¬ GramWitness (algebraMap K (Chart b) ∘ a)

theorem main : H1 → H2 → H3 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1.H2 := by
  intro hTrans hPair hGram K L hK hL hChar a b f e he ha hb _hIndex
  change L ≃+* Chart b at e
  change ∀ x, e (f x) = algebraMap K (Chart b) x at he
  change Eligible a at ha
  change Anisotropic b at hb
  change Anisotropic (f ∘ a) ∧ ¬ PfisterNeighbor (f ∘ a)
  constructor
  · intro x hx
    by_contra hne
    let z : Fin 9 → Chart b := fun j => e (x j)
    have hz : z ≠ 0 := by
      intro hz0
      apply hne
      funext j
      apply e.injective
      simpa only [z, Pi.zero_apply, map_zero] using congrFun hz0 j
    have hSum : (∑ j, algebraMap K (Chart b) (a j) * z j ^ 2) = 0 := by
      simpa only [value, Function.comp_apply, map_sum, map_mul, map_pow, map_zero, he, z]
        using congrArg e hx
    have hFrac := binaryPair_of_isotropy (hTrans K a ha.1) b z hz hSum
    rw [← map_chartPolynomial b] at hFrac
    exact hPair K a b ha hb (clearPair (L := Frac K) (C ∘ a) (chartPolynomial b) hFrac)
  · intro h
    exact hGram K a b ha hb (gram_of_neighbor a b f e he h)


end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1
