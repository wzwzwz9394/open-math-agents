import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
open Matrix
open scoped MatrixOrder

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro n r S V h
  let A := Vᵀ * V
  have pos : A.PosDef := by
    apply posDef_iff_dotProduct_mulVec.mpr
    refine ⟨?_, fun a ha => ?_⟩
    · simpa [A, conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_conjTranspose_mul_self V).isHermitian
    · have h0 : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
      have h1 := lt_of_le_of_ne h0 (Ne.symm (mt dotProduct_self_eq_zero.mp ha))
      rw [star_trivial]
      exact lt_of_lt_of_le (half_pos h1) (h a)
  -- Choose C so the inverse Gram matrix is C times its transpose.
  obtain ⟨D, hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp pos.inv.posSemidef.nonneg
  let C := Dᵀ
  have hc : C * Cᵀ = A⁻¹ := by
    simpa [C, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hd.symm
  have hi : Cᵀ * (A * C) = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_assoc, hc]
    exact A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp pos.isUnit)
  have hu : IsUnit C := isUnit_of_mul_isUnit_right
    (show IsUnit (Cᵀ * A * C) by rw [Matrix.mul_assoc, hi]; exact isUnit_one)
  refine ⟨V*C, C, rfl, ?_, hu, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V C]
    exact hi
  · intro i j
    let x := fun l => C l j
    have q : x ⬝ᵥ (A *ᵥ x) = 1 := by
      change (Cᵀ * (A * C)) j j = 1
      rw [hi, one_apply_eq]
    have t : (x ⬝ᵥ x) / 2 ≤ 1 := (h x).trans q.le
    have u : C i j * C i j ≤ x ⬝ᵥ x := Finset.single_le_sum
      (f := fun l => x l * x l) (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
