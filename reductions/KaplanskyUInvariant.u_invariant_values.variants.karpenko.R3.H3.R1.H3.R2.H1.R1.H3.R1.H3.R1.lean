import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
The preservation input is the dimension ten case of Izhboldin, Fields of
u-invariant 9, Theorem 7.3. The proof carries essentiality along the given prefix
and uses the two components of the quadratic algebra to test anisotropy.
Only extensions with matrix size two in their even Clifford algebra need
the preservation input. The division case follows from the seed criterion.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1

open scoped BigOperators
open MvPolynomial

private def value {S : Type*} [CommRing S] {d : ℕ} (a x : Fin d → S) : S :=
  ∑ j, a j * x j ^ 2

private def pairing {S : Type*} [CommRing S] {d : ℕ} (a x y : Fin d → S) : S :=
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

private theorem division_anisotropic {K : Type} [Field K] [CharZero K] {a : Fin 9 → K}
    (ha : ∀ j, a j ≠ 0) (hD : NoZeroDivisors (EvenClifford a)) : Anisotropic a := by
  classical
  intro x hx
  let _ : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  let q := QuadraticMap.weightedSumSquares K a
  let j : Fin 9 := 0
  let y : Fin 9 → K := Pi.single j 1
  have hy : q y ≠ 0 := by
    simpa [q, y, QuadraticMap.weightedSumSquares_apply, Pi.single_apply, ← pow_two]
      using ha j
  have hxq : q x = 0 := by
    simpa [q, QuadraticMap.weightedSumSquares_apply, ← pow_two, value] using hx
  let u := (CliffordAlgebra.even.ι q).bilin y x
  let v := (CliffordAlgebra.even.ι q).bilin x y
  have huv : u * v = 0 := by
    apply Subtype.ext
    change (CliffordAlgebra.ι q y * CliffordAlgebra.ι q x) *
      (CliffordAlgebra.ι q x * CliffordAlgebra.ι q y) = 0
    rw [mul_assoc, ← mul_assoc (CliffordAlgebra.ι q x),
      CliffordAlgebra.ι_sq_scalar, hxq, map_zero, zero_mul, mul_zero]
  have hι : CliffordAlgebra.ι q x = 0 := by
    have : NoZeroDivisors (CliffordAlgebra.even q) := hD
    rcases eq_zero_or_eq_zero_of_mul_eq_zero huv with hu | hv
    · have h := congrArg (fun w : CliffordAlgebra.even q => CliffordAlgebra.ι q y * w.val) hu
      change CliffordAlgebra.ι q y * (CliffordAlgebra.ι q y * CliffordAlgebra.ι q x) = _ at h
      rw [← mul_assoc, CliffordAlgebra.ι_sq_scalar, ← Algebra.smul_def] at h
      exact (smul_eq_zero.mp (by simpa using h)).resolve_left hy
    · have h := congrArg (fun w : CliffordAlgebra.even q => w.val * CliffordAlgebra.ι q y) hv
      change (CliffordAlgebra.ι q x * CliffordAlgebra.ι q y) * CliffordAlgebra.ι q y = _ at h
      rw [mul_assoc, CliffordAlgebra.ι_sq_scalar, ← Algebra.commutes, ← Algebra.smul_def] at h
      exact (smul_eq_zero.mp (by simpa using h)).resolve_left hy
  have h := congrArg (CliffordAlgebra.equivExterior q) hι
  rw [map_zero] at h
  exact (ExteriorAlgebra.ι_eq_zero_iff (R := K) x).mp
    (by simpa only [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_apply,
      CliffordAlgebra.changeForm_ι] using h)

private theorem anisotropic_transport {K L : Type} [Field K] [Field L]
    {a : Fin 9 → K} {b : Fin 10 → K} {f : K →+* L} (e : L ≃+* Chart b)
    (he : ∀ k, e (f k) = algebraMap K _ k) (ha : Anisotropic (f ∘ a)) :
    Anisotropic (algebraMap K (Chart b) ∘ a) := by
  intro x hx
  let y (j : Fin 9) := e.symm (x j)
  have hy : value (f ∘ a) y = 0 := by
    apply e.injective
    simp only [value, Function.comp_apply, map_sum, map_mul, map_pow, he, y,
      RingEquiv.apply_symm_apply, map_zero]
    exact hx
  have hy0 := ha y hy
  funext j
  have hj := congrArg e (congrFun hy0 j)
  simpa only [y, RingEquiv.apply_symm_apply, Pi.zero_apply, map_zero] using hj

private theorem coeff_ne_zero {K : Type} [Field K] {d : ℕ} {a : Fin d → K}
    (ha : Anisotropic a) (j : Fin d) : a j ≠ 0 := by
  classical
  intro hj
  let x : Fin d → K := Pi.single j 1
  have hs : value a x = 0 := by
    unfold value
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = j
    · simp [hi, hj]
    · simp [x, Pi.single_eq_of_ne hi]
  exact one_ne_zero (by simpa only [x, Pi.single_eq_same, Pi.zero_apply] using congrFun (ha x hs) j)

def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K),
    (∀ j, a j ≠ 0) → NoZeroDivisors (EvenClifford a) → ¬ PfisterNeighbor a

def H2 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [CharZero K]
    (a : Fin 9 → K) (b : Fin 10 → K) (f : K →+* L) (e : L ≃+* Chart b),
    (∀ x, e (f x) = algebraMap K _ x) → Eligible a → Anisotropic b →
    MatrixTwo (f ∘ a) → Anisotropic (f ∘ a) ∧ ¬ PfisterNeighbor (f ∘ a)

def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K) (b : Fin 10 → K),
    (∀ j, a j ≠ 0) → (NoZeroDivisors (EvenClifford a) ∨ MatrixTwo a) →
    Anisotropic b →
    ∃ (L : Type) (_ : Field L) (f : K →+* L) (e : L ≃+* Chart b),
      (∀ x, e (f x) = algebraMap K _ x) ∧
      (NoZeroDivisors (EvenClifford (f ∘ a)) ∨ MatrixTwo (f ∘ a))

def H4 : Prop :=
  ∀ (K : Type) [Field K] (a : Fin 9 → K) (b : Fin 10 → K),
    HasPair (C ∘ a) (chartPolynomial b) → ¬ Anisotropic (algebraMap K (Chart b) ∘ a)

theorem main : H1 → H2 → H3 → H4 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1.H3 := by
  intro hSeed hStep hChart hPair A hA
  let Good (S : type_of% A) : Prop := by
    cases S with
    | mk K f a =>
      let _ : Field K := f
      exact CharZero K ∧ Eligible a
  have hGood : Good A := by
    induction hA with
    | start hc hCoeff hDiv =>
      rename_i S
      cases S with
      | mk K f a =>
        let _ : Field K := f
        let _ : CharZero K := hc
        exact ⟨hc, division_anisotropic hCoeff hDiv, hSeed K a hCoeff hDiv, Or.inl hDiv⟩
    | @extend S T hPrev hQuad hMatrix hAn ih =>
      cases S with
      | mk K fK a =>
        cases T with
        | mk L fL a' =>
          let _ : Field K := fK
          let _ : Field L := fL
          let _ : CharZero K := ih.1
          obtain ⟨f, hCoeff, b, hb, e, he⟩ := hQuad
          have hChar : CharZero L :=
            ⟨fun m n h => Nat.cast_injective (f.injective (by simpa only [map_natCast] using h))⟩
          change a' = f ∘ a at hCoeff
          have hM : MatrixTwo a' := hMatrix
          have hNot : ¬ PfisterNeighbor (f ∘ a) :=
            (hStep K L a b f e he ih.2 hb (hCoeff ▸ hM)).2
          exact ⟨hChar, hAn, hCoeff.symm ▸ hNot, Or.inr hM⟩
  cases A with
  | mk K fK a =>
    let _ : Field K := fK
    let _ : CharZero K := hGood.1
    intro b hb _ h
    have hCoeff := coeff_ne_zero hGood.2.1
    obtain ⟨L, fL, f, e, he, hIndex⟩ := hChart K a b hCoeff hGood.2.2.2 hb
    let _ : Field L := fL
    have ha : Anisotropic (f ∘ a) := by
      rcases hIndex with hDiv | hMatrix
      · let _ : CharZero L :=
          ⟨fun m n h => Nat.cast_injective (f.injective (by simpa only [map_natCast] using h))⟩
        exact division_anisotropic (fun j => (map_ne_zero_iff f f.injective).2 (hCoeff j)) hDiv
      · exact (hStep K L a b f e he hGood.2 hb hMatrix).1
    exact hPair K a b h (anisotropic_transport e he ha)

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1
