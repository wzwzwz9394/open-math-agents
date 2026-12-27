import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @xterLeVrai
open OMA.S_mo_364543
open scoped InnerProductSpace

private lemma unit_dir {v b : E} (h : v ≠ b) : ‖direction v b‖ = 1 := by
  rw [direction, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm))

-- Apply this with u the direction from p, from q, and the opposite of that from x.
private lemma angle_bound {d u : E} (hd : ‖d‖ = 1) (hu : ‖u‖ = 1)
    (h : ‖(2 : ℝ) • d + u‖ ≤ 2) : ⟪d, u⟫_ℝ ≤ -(1 / 4) := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num),
    real_inner_smul_left, hd, hu] at hh
  linarith

private lemma project {v b : E} (e : E) (hv : v ≠ b) :
    ⟪direction b e, v⟫_ℝ = ⟪direction b e, b⟫_ℝ +
      ‖v - b‖ * ⟪direction e b, direction v b⟫_ℝ := by
  have rev : direction b e = -direction e b := by
    rw [direction, direction, norm_sub_rev e b, ← smul_neg, neg_sub]
  have hvb : ‖v - b‖ • direction v b = b - v := by
    rw [direction, norm_sub_rev b v, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv)), one_smul]
  rw [← real_inner_smul_right, hvb, rev, inner_neg_left, inner_neg_left, inner_sub_right]
  ring

theorem OMA.solution : OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1.H2 := by
  intro γ b e p q x _ _ _ _ _ hb hp hq hx _ _ h
  have hd := unit_dir hb.symm
  have ap := angle_bound hd (unit_dir hp) (by
    rw [eq_sub_of_add_eq h]
    exact (norm_sub_le _ _).trans (by rw [unit_dir hx, unit_dir hq]; norm_num))
  have aq := angle_bound hd (unit_dir hq) (by
    rw [eq_sub_of_add_eq ((add_right_comm _ _ _).symm.trans h)]
    exact (norm_sub_le _ _).trans (by rw [unit_dir hx, unit_dir hp]; norm_num))
  have ax := angle_bound hd (show ‖-direction x b‖ = 1 by rw [norm_neg, unit_dir hx]) (by
    rw [← h, ← sub_eq_add_neg, add_assoc, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
    exact (norm_add_le _ _).trans (by rw [unit_dir hp, unit_dir hq]; norm_num))
  rw [inner_neg_right] at ax
  change ⟪direction b e, p⟫_ℝ < ⟪direction b e, b⟫_ℝ ∧
    ⟪direction b e, q⟫_ℝ < ⟪direction b e, b⟫_ℝ ∧
    ⟪direction b e, b⟫_ℝ + ‖x - b‖ / 4 ≤ ⟪direction b e, x⟫_ℝ
  rw [project e hp, project e hq, project e hx]
  refine ⟨?_, ?_, ?_⟩
  · exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (norm_sub_pos_iff.mpr hp) (by linarith))
  · exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (norm_sub_pos_iff.mpr hq) (by linarith))
  · linarith [mul_le_mul_of_nonneg_left ax (norm_nonneg (x - b))]
