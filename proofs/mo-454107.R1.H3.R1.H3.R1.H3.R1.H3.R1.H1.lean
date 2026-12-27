import OMAReductions.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

private lemma S (N : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.Icc k N, g k m =
      ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (m + 1), g k m :=
  Finset.sum_comm' fun _ _ => by simp only [Finset.mem_range, Finset.mem_Icc]; omega

private lemma M (s u : ℝ) (N : ℕ) (p : ℕ → ℝ) :
    ∑ k ∈ Finset.range (N + 1), s ^ k * (∑ m ∈ Finset.Icc k N, (m.factorial : ℝ) * m.choose k * p m) *
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * k.choose j * u ^ j / j.factorial =
    ∑ m ∈ Finset.range (N + 1), p m * m.factorial * ∑ j ∈ Finset.range (m + 1),
      (-1) ^ j * s ^ j * m.choose j * (s + 1) ^ (m - j) * u ^ j / j.factorial := by
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_comm (s := Finset.range _), S]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← S]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Nat.sub_add_comm (Finset.mem_range_succ_iff.1 hj)]
  simp only [add_pow, one_pow, mul_one, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h : (m.choose (j + r) : ℝ) * (j + r).choose j = m.choose j * (m - j).choose r := by
    rw [← Nat.cast_mul, Nat.choose_mul (Nat.le_add_right j r), Nat.add_sub_cancel_left, Nat.cast_mul]
  linear_combination s ^ (j + r) * m.factorial * p m * (-1) ^ j * u ^ j / j.factorial * h

end OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro N p u
  simp only [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.M]
  constructor <;> refine Finset.sum_congr rfl fun m hm => ?_
  · rw [Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp
      field_simp
    · intro j hj
      simp [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hj))]
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [div_pow, ← pow_sub_mul_pow (2 : ℝ) (Finset.mem_range_succ_iff.1 hj)]
    field_simp
    ring
