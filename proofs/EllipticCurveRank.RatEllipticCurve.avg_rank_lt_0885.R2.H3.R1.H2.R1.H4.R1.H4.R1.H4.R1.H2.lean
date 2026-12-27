import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @qwe75983

-- Credit: @bigdegenenergy

open NumberField
open scoped nonZeroDivisors

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  classical
  intro F fF nF hdeg σ hσ I
  let S := RingOfIntegers F
  let e : S ≃+* S := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let J : Ideal S := (I : Ideal S).map e.toRingHom
  change (J * (I : Ideal S)).IsPrincipal
  letI : Algebra.IsQuadraticExtension ℚ F := ⟨hdeg⟩
  have hcard : Nat.card (F ≃ₐ[ℚ] F) = 2 :=
    (IsGalois.card_aut_eq_finrank ℚ F).trans hdeg
  have hu : (Finset.univ : Finset (F ≃ₐ[ℚ] F)) = {1, σ} := by
    refine (Finset.eq_univ_of_card {1, σ} ?_).symm
    rw [Finset.card_pair hσ.symm, ← Nat.card_eq_fintype_card, hcard]
  let N : Ideal ℤ := Ideal.relNorm ℤ (I : Ideal S)
  have hnorm_el (x : S) : algebraMap ℤ S (Algebra.intNorm ℤ S x) = e x * x := by
    apply IsFractionRing.injective S F
    rw [← IsScalarTower.algebraMap_apply ℤ S F, IsScalarTower.algebraMap_apply ℤ ℚ F,
      Algebra.algebraMap_intNorm (K := ℚ) (L := F), Algebra.norm_eq_prod_automorphisms]
    rw [hu, Finset.prod_pair hσ.symm, map_mul]
    change (x : F) * σ (x : F) = σ (x : F) * (x : F)
    exact mul_comm _ _
  have hinc : N.map (algebraMap ℤ S) ≤ J * (I : Ideal S) := by
    rw [show N = Ideal.relNorm ℤ (I : Ideal S) from rfl, Ideal.map_relNorm, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [Function.comp_apply, hnorm_el]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem e.toRingHom hx) hx
  have hJ : J.absNorm = (I : Ideal S).absNorm := by
    simp only [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact Nat.card_congr (Ideal.quotientEquiv _ J e rfl).toEquiv.symm
  have hcardI : (N.map (algebraMap ℤ S)).absNorm = (J * (I : Ideal S)).absNorm := by
    rw [Ideal.absNorm_algebraMap, RingOfIntegers.rank, hdeg, map_mul, hJ,
      show N = Ideal.relNorm ℤ (I : Ideal S) from rfl, Ideal.absNorm_relNorm, pow_two]
  have hi0 : (I : Ideal S) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.prop
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.mpr hinc
  rw [hB, map_mul] at hcardI
  have hnorm0 : (J * (I : Ideal S)).absNorm ≠ 0 := by
    rw [map_mul, hJ]
    exact mul_ne_zero (fun h => hi0 (Ideal.absNorm_eq_zero_iff.mp h))
      (fun h => hi0 (Ideal.absNorm_eq_zero_iff.mp h))
  have hBtop : B = ⊤ := Ideal.absNorm_eq_one_iff.mp
    (mul_left_cancel₀ hnorm0 (hcardI.trans (mul_one _).symm))
  rw [hBtop, Ideal.mul_top] at hB
  rw [← hB, show N = Ideal.relNorm ℤ (I : Ideal S) from rfl,
    Ideal.relNorm_int, Ideal.map_span, Set.image_singleton]
  exact ⟨⟨_, rfl⟩⟩
