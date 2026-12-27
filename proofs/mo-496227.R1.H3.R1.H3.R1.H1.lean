import OMAReductions.R_mo_496227_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_496227_R1_H3_R1_H3_R1_H1

open Finset Polynomial

noncomputable section

private def B (m i : ℕ) : Polynomial ℝ := X ^ i * (1 - X) ^ (m - i)

private def W (m j i : ℕ) : ℝ :=
  if j ≤ i then ((m - j).choose (i - j) : ℝ) else 0

private theorem monomial_expansion {m j : ℕ} (hj : j ≤ m) :
    (X : Polynomial ℝ) ^ j =
      ∑ i ∈ range (m + 1), C (W m j i) * B m i := by
  rw [← sum_range_add_sum_Ico _ (show j ≤ m + 1 by omega)]
  have hzero : ∑ i ∈ range j, C (W m j i) * B m i = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [W, (mem_range.mp hi).not_ge]
  rw [hzero, zero_add, sum_Ico_eq_sum_range]
  have hlen : m + 1 - j = m - j + 1 := by omega
  rw [hlen]
  calc
    _ = X ^ j * 1 := by rw [mul_one]
    _ = X ^ j * ∑ i ∈ range (m - j + 1), bernsteinPolynomial ℝ (m - j) i := by
      rw [bernsteinPolynomial.sum]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have h₁ : j + i - j = i := by omega
      have h₂ : m - (j + i) = m - j - i := by omega
      simp only [W, B, show j ≤ j + i by omega, if_pos, h₁, h₂, bernsteinPolynomial]
      rw [pow_add, ← C_eq_natCast]
      ring


private theorem W_bounds {m j i : ℕ} (hi : i ≤ m) :
    0 ≤ W m j i ∧ W m j i ≤ (m.choose i : ℝ) := by
  by_cases h : j ≤ i
  · simp only [W, h, if_true, Nat.cast_nonneg, true_and]
    have hj : j ≤ m := h.trans hi
    have hsub : m - j - (i - j) = m - i := by omega
    rw [← Nat.choose_symm (show i - j ≤ m - j by omega), hsub,
      ← Nat.choose_symm hi]
    exact_mod_cast Nat.choose_le_choose (m - i) (Nat.sub_le m j)
  · simp [W, h]

private theorem basis_expansion (m : ℕ) (M : ℕ → ℝ) (A : ℝ) :
    (∑ j ∈ range (m + 1), C (M j) * X ^ j) - C A =
      ∑ i ∈ range (m + 1),
        C ((∑ j ∈ range (m + 1), M j * W m j i) - A * (m.choose i : ℝ)) * B m i := by
  have hexpand (a : ℕ → ℝ) :
      (∑ j ∈ range (m + 1), C (a j) * X ^ j) =
        ∑ i ∈ range (m + 1), C (∑ j ∈ range (m + 1), a j * W m j i) * B m i := by
    calc
      _ = ∑ j ∈ range (m + 1), ∑ i ∈ range (m + 1), C (a j * W m j i) * B m i := by
        apply sum_congr rfl
        intro j hj
        rw [monomial_expansion (Nat.le_of_lt_succ (mem_range.mp hj)), mul_sum]
        simp only [map_mul, mul_assoc]
      _ = _ := by rw [sum_comm]; simp only [map_sum, sum_mul]
  have hc : C A = ∑ i ∈ range (m + 1), C (A * (m.choose i : ℝ)) * B m i := by
    calc
      _ = C A * X ^ (0 : ℕ) := by simp
      _ = _ := by
        rw [monomial_expansion (Nat.zero_le m), mul_sum]
        simp [W, map_mul, mul_assoc]
  rw [hexpand, hc, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [map_sub, sub_mul]

theorem positive_basis (m : ℕ) (M : ℕ → ℝ) (A : ℝ)
    (hMargin : A + (∑ j ∈ range m, max (-M (j + 1)) 0) < M 0) :
    ∃ b : Fin (m + 1) → ℝ, (∀ i, 0 < b i) ∧
      (∑ j ∈ range (m + 1), C (M j) * X ^ j) - C A =
        ∑ i : Fin (m + 1), C (b i) * X ^ (i : ℕ) * (1 - X) ^ (m - (i : ℕ)) := by
  let b (i : ℕ) := (∑ j ∈ range (m + 1), M j * W m j i) - A * (m.choose i : ℝ)
  refine ⟨fun i ↦ b i, ?_, ?_⟩
  · intro i
    have hi : (i : ℕ) ≤ m := Nat.le_of_lt_succ i.isLt
    let N : ℝ := m.choose (i : ℕ)
    have hN : 0 < N := by
      dsimp [N]
      exact_mod_cast Nat.choose_pos hi
    have hterm (j : ℕ) :
        N * (-max (-M (j + 1)) 0) ≤ M (j + 1) * W m (j + 1) i := by
      rcases le_total 0 (M (j + 1)) with hp | hn
      · simpa [max_eq_right (neg_nonpos.mpr hp)] using mul_nonneg hp (W_bounds hi).1
      · rw [max_eq_left (neg_nonneg.mpr hn), neg_neg, mul_comm N]
        exact mul_le_mul_of_nonpos_left (W_bounds hi).2 hn
    have hsum := sum_le_sum (s := range m) (fun j _ ↦ hterm j)
    rw [← mul_sum, sum_neg_distrib, mul_neg] at hsum
    change 0 < b (i : ℕ)
    dsimp only [b]
    rw [sum_range_succ']
    simp only [W, zero_le, if_true, Nat.sub_zero] at ⊢
    change 0 < (∑ j ∈ range m, M (j + 1) * W m (j + 1) i) + M 0 * N - A * N
    have hp := mul_pos (sub_pos.mpr hMargin) hN
    nlinarith only [hsum, hp]
  · simp only [mul_assoc]
    change _ = ∑ i : Fin (m + 1), (fun j : ℕ ↦ C (b j) * B m j) i
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ C (b j) * B m j)]
    exact basis_expansion m M A

end

end OMA.P_mo_496227_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_496227_R1_H3_R1_H3_R1.H1 :=
  OMA.P_mo_496227_R1_H3_R1_H3_R1_H1.positive_basis
