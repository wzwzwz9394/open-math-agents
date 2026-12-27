import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped BigOperators

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1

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

private abbrev Even {S : Type} [CommRing S] {n : ℕ} (a : Fin n → S) :=
  CliffordAlgebra.even (QuadraticMap.weightedSumSquares S a)

private theorem anisotropic_of_even_noZeroDivisors {S : Type} [Field S] [CharZero S]
    (a : Fin 9 → S) (ha : ∀ i, a i ≠ 0) (h : NoZeroDivisors (Even a)) :
    (QuadraticMap.weightedSumSquares S a).Anisotropic := by
  classical
  let Q := QuadraticMap.weightedSumSquares S a
  letI : Invertible (2 : S) := invertibleOfNonzero (by norm_num)
  letI : NoZeroDivisors (Even a) := h
  intro x hx
  change Q x = 0 at hx
  let w (i : Fin 9) : Fin 9 → S := Pi.single i 1
  have hQw (i : Fin 9) : Q (w i) = a i := by
    simp only [Q, QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp [w]
    · intro j _ hj
      simp [w, Pi.single_eq_of_ne hj]
    · simp
  let φ := (CliffordAlgebra.even.ι Q).bilin
  have hprod : φ x (w 0) * φ (w 0) x = 0 := by
    rw [(CliffordAlgebra.even.ι Q).contract_mid, (CliffordAlgebra.even.ι Q).contract,
      hx, map_zero, smul_zero]
  have hcancel (z : CliffordAlgebra Q)
      (hz : CliffordAlgebra.ι Q (w 0) * z = 0) : z = 0 := by
    have hz' := congrArg (fun t => CliffordAlgebra.ι Q (w 0) * t) hz
    rw [mul_zero, ← mul_assoc, CliffordAlgebra.ι_sq_scalar, hQw, ← Algebra.smul_def] at hz'
    exact (smul_eq_zero.mp hz').resolve_left (ha 0)
  have hxCliff : CliffordAlgebra.ι Q x = 0 := by
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hprod with hz | hz
    · have hz' := congrArg Subtype.val hz
      change CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q (w 0) = 0 at hz'
      have hr := congrArg CliffordAlgebra.reverse hz'
      rw [map_zero, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι,
        CliffordAlgebra.reverse_ι] at hr
      exact hcancel _ hr
    · exact hcancel _ (congrArg Subtype.val hz)
  funext i
  let d : Module.Dual S (Fin 9 → S) := LinearMap.proj i
  have hi := congrArg (CliffordAlgebra.contractLeft (Q := Q) d) hxCliff
  rw [CliffordAlgebra.contractLeft_ι, map_zero] at hi
  exact (map_eq_zero_iff _ (algebraMap S (CliffordAlgebra Q)).injective).mp hi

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

private abbrev ChartField {K : Type} [Field K] (b : Fin 10 → K) :=
  FractionRing (CoordinateRing b)

private noncomputable def lifted {K : Type} [Field K] (b : Fin 10 → K) (a : Fin 9 → K) :
    Fin 9 → ChartField b :=
  algebraMap (CoordinateRing b) (ChartField b) ∘ algebraMap K (CoordinateRing b) ∘ a

-- The affine chart of an anisotropic ten-dimensional quadric is integral.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (b : Fin 10 → K),
    Anisotropic b → IsDomain (CoordinateRing b)

-- Index preservation when the even Clifford algebra of the quadric
-- has no algebra homomorphism into the division algebra.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K) (b : Fin 10 → K)
    [IsDomain (CoordinateRing b)],
    Anisotropic a → NoZeroDivisors (Even a) → Anisotropic b →
    ¬ Nonempty (Even b →ₐ[K] Even a) →
    NoZeroDivisors (Even (lifted b a))

-- The index can drop when the algebra homomorphism exists.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : Fin 9 → K) (b : Fin 10 → K)
    [IsDomain (CoordinateRing b)],
    Anisotropic a → NoZeroDivisors (Even a) → Anisotropic b →
    Nonempty (Even b →ₐ[K] Even a) →
    (QuadraticMap.weightedSumSquares (ChartField b) (lifted b a)).Anisotropic

theorem main : H1 → H2 → H3 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro hDom hPreserve hDrop K _ _ a b ha hEven hb
  change Anisotropic a at ha
  change Anisotropic b at hb
  let E := CoordinateRing b
  let F := ChartField b
  change (QuadraticMap.weightedSumSquares E (algebraMap K E ∘ a)).Anisotropic
  letI : IsDomain E := hDom K b hb
  let i : E →+* F := algebraMap E F
  have hi : Function.Injective i := IsFractionRing.injective E F
  let j : K →+* F := i.comp (algebraMap K E)
  have hj : Function.Injective j := hi.comp (algebraMap K E).injective
  letI : CharZero F := ⟨fun m n h => Nat.cast_injective (R := K)
    (hj (by simpa only [map_natCast] using h))⟩
  have han : (QuadraticMap.weightedSumSquares F (lifted b a)).Anisotropic := by
    by_cases he : Nonempty (Even b →ₐ[K] Even a)
    · exact hDrop K a b ha hEven hb he
    · apply anisotropic_of_even_noZeroDivisors (lifted b a) _
        (hPreserve K a b ha hEven hb he)
      intro k
      exact (map_ne_zero_iff j hj).mpr (coeff_ne_zero ha k)
  intro x hx
  have hFx : QuadraticMap.weightedSumSquares F (lifted b a) (i ∘ x) = 0 := by
    simpa only [QuadraticMap.weightedSumSquares_apply, lifted, Function.comp_apply,
      smul_eq_mul, map_sum, map_mul, map_zero] using congrArg i hx
  have hzero := han _ hFx
  funext k
  apply hi
  simpa only [Function.comp_apply, Pi.zero_apply, map_zero] using congrFun hzero k

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
