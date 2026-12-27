import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1
-- Credit: @remuonageru

-- Credit: @xterLeVrai
-- Original proof: @remuonageru

open Finset OMA.S_mo_364543
open scoped RealInnerProductSpace

private lemma dir_length {a b : E} (h : a ≠ b) : ‖direction a b‖ = 1 := by
  rw [direction, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm))

theorem OMA.solution : OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H1 := by
  classical
  intro S w hs hw hb u hu v hv t hlow hhigh
  let d := direction u v
  let p (x : E) := ⟪d, x⟫ < t
  let A := S.filter p
  let B := S.filter fun x => t ≤ ⟪d, x⟫
  let C := A ×ˢ B
  let F (x y : E) := w x y * ⟪d, direction x y⟫
  change ⟪d, u⟫ < t at hlow
  change t ≤ ⟪d, v⟫ at hhigh
  change w u v ≤ ((C.filter fun e => w e.1 e.2 < 0).card : ℝ)
  have hd : ‖d‖ = 1 := dir_length (fun e => (lt_of_lt_of_le hlow hhigh).ne (congrArg _ e))
  -- Sum the upper balances, then use antisymmetry to remove all internal edges.
  have zero : ∑ e ∈ C, F e.1 e.2 = 0 := by
    have total : ∑ x ∈ S, ∑ y ∈ B, F x y = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun y hy => ?_
      have h : ∑ x ∈ S, w x y • direction x y = 0 := hb y (mem_filter.mp hy).1
      simpa only [inner_sum, real_inner_smul_right, inner_zero_right]
        using congrArg (fun z : E => ⟪d, z⟫) h
    have cancel : (∑ x ∈ B, ∑ y ∈ B, F x y) = -(∑ x ∈ B, ∑ y ∈ B, F x y) := by
      conv_lhs => rw [sum_comm]
      simp only [← sum_neg_distrib]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      unfold F direction
      rw [hs x y, norm_sub_rev y x, ← mul_neg, ← inner_neg_right, ← smul_neg, neg_sub]
    rw [← sum_filter_add_sum_filter_not S p, show S.filter (fun x => ¬ p x) = B by
      simp [B, p, not_lt]] at total
    unfold C
    rw [sum_product]
    linarith
  -- Each negative edge costs at most one. Adding this cost makes every term nonnegative.
  let cost (e : E × E) : ℝ := if w e.1 e.2 < 0 then 1 else 0
  have pos (e : E × E) (he : e ∈ C) : 0 ≤ F e.1 e.2 + cost e := by
    obtain ⟨hx, hy⟩ := mem_product.mp he
    have hlt : ⟪d, e.1⟫ < ⟪d, e.2⟫ := lt_of_lt_of_le (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have hne : e.1 ≠ e.2 := fun h => hlt.ne (congrArg _ h)
    have upper := real_inner_le_one_of_norm_eq_one hd (dir_length hne)
    have lo : 0 ≤ ⟪d, direction e.1 e.2⟫ := by
      rw [direction, real_inner_smul_right, inner_sub_right]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hlt.le)
    unfold F cost
    split
    · have bound := mul_le_mul_of_nonneg_right (hw e.1 e.2) lo
      linarith only [bound, upper]
    · exact add_nonneg (mul_nonneg (by linarith) lo) le_rfl
  have hmem : (u, v) ∈ C :=
    mem_product.mpr ⟨mem_filter.mpr ⟨hu, hlow⟩, mem_filter.mpr ⟨hv, hhigh⟩⟩
  have h := single_le_sum pos hmem
  rw [sum_add_distrib, zero, zero_add] at h
  change w u v * ⟪d, d⟫ + cost (u,v) ≤ _ at h
  rw [real_inner_self_eq_norm_sq, hd, one_pow, mul_one] at h
  unfold cost at h
  rw [sum_boole] at h
  exact (le_add_of_nonneg_right (by split <;> norm_num)).trans h
