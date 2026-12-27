import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped BigOperators

namespace OMA

private abbrev R (K : Type) [Field K] := MvPolynomial (Fin 8) K
private abbrev L (K : Type) [Field K] := FractionRing (R K)
private abbrev pivot : Fin 10 := Fin.castSucc (Fin.last 8)

private noncomputable def radicandPolynomial {K : Type} [Field K] (b : Fin 10 → K) : R K :=
  -(MvPolynomial.C ((b pivot)⁻¹ * b (Fin.last 9)) + ∑ k : Fin 8,
    MvPolynomial.C ((b pivot)⁻¹ * b k.castSucc.castSucc) * MvPolynomial.X k ^ 2)

private noncomputable def radicand {K : Type} [Field K] (b : Fin 10 → K) : L K :=
  algebraMap (R K) (L K) (radicandPolynomial b)

private abbrev Anisotropic {K : Type} [Field K] {n : ℕ} (a : Fin n → K) : Prop :=
  ∀ x : Fin n → K, (∑ j, a j * x j ^ 2) = 0 → x = 0

private theorem radicand_nonsquare {K : Type} [Field K] (b : Fin 10 → K)
    (hb : Anisotropic b) (x : L K) : x ^ 2 ≠ radicand b := by
  classical
  intro hx
  have hint : IsIntegral (R K) (x ^ 2) := by
    rw [hx]
    exact isIntegral_algebraMap
  obtain ⟨p, hp⟩ :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0 < (2 : ℕ)) hint
  have hpoly : p ^ 2 = radicandPolynomial b := by
    apply IsFractionRing.injective (R K) (L K)
    rwa [map_pow, hp]
  let ev : R K →+* K := MvPolynomial.eval (fun _ => 0)
  have hconst : ev p ^ 2 = -((b pivot)⁻¹ * b (Fin.last 9)) := by
    simpa [ev, radicandPolynomial] using congrArg ev hpoly
  let i : Fin 10 := pivot
  let j : Fin 10 := Fin.last 9
  have hij : i ≠ j := by decide
  have hi : b i ≠ 0 := by
    intro he
    have hv : Pi.single i (1 : K) = 0 := hb _ (by
      rw [Finset.sum_eq_single i]
      · simp [he]
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · simp)
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun hv i)
  let y (k : Fin 10) : K := if k = i then ev p else if k = j then 1 else 0
  have hterm (k : Fin 10) : b k * y k ^ 2 =
      (if k = i then b i * ev p ^ 2 else 0) + (if k = j then b j else 0) := by
    by_cases hk : k = i
    · subst k
      simp [y, hij]
    · by_cases hkj : k = j
      · subst k
        simp [y, hk]
      · simp [y, hk, hkj]
  have hy : y = 0 := hb y (by
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [show ev p ^ 2 = -((b i)⁻¹ * b j) from hconst, mul_neg,
      ← mul_assoc, mul_inv_cancel₀ hi, one_mul, neg_add_cancel])
  exact (one_ne_zero : (1 : K) ≠ 0) (by simpa [y, Ne.symm hij] using congrFun hy j)

end OMA

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro K _ _ b hb
  dsimp only
  intro x
  exact OMA.radicand_nonsquare b hb x
