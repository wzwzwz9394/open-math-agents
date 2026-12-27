import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @benfavre

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H4 := by
  classical
  intro K _ A h
  change ∀ i j k l, A i j * A k l - A i k * A j l + A i l * A j k = 0 at h
  by_cases hz : A = 0
  · simp [hz]
  have hn : ∃ p q, A p q ≠ 0 := by
    by_contra! hh
    apply hz
    ext i j
    exact hh i j
  obtain ⟨p, q, hpq⟩ := hn
  let L : Matrix (Fin 5) (Fin 2) K := Matrix.of fun i =>
    ![A p i / A p q, -(A q i / A p q)]
  let R : Matrix (Fin 2) (Fin 5) K := Matrix.of fun i j =>
    ![A q j, A p j] i
  have heq : L * R = A := by
    ext i j
    simp [L, R, Matrix.mul_apply, Fin.sum_univ_two]
    have hp := h p q i j
    field_simp [hpq]
    linear_combination -hp
  rw [← heq]
  exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_width L)
