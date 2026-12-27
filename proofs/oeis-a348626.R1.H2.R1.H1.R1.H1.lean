import OMAReductions.R_oeis_a348626_R1_H2_R1_H1_R1
open Finset

theorem packet_eq (x : ℝ) (n : ℕ) :
    ∑ p ∈ range (n+1) ×ˢ range (n+1), Real.cos (((p.1:ℝ) - p.2) * x / 12) =
      (∑ i ∈ range (n+1), Real.cos ((i:ℝ) * x / 12))^2 +
      (∑ i ∈ range (n+1), Real.sin ((i:ℝ) * x / 12))^2 := by
  rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  rw [show ((i:ℝ) - j) * x / 12 = (i:ℝ) * x / 12 - (j:ℝ) * x / 12 by ring, Real.cos_sub]

theorem oma_leaf_oeis_a348626_R1_H2_R1_H1_R1_H1 : ∀ (x : ℝ) (n N : ℕ), 0 ≤ x → n < N →
    (if x < 6 * Real.exp (-(n : ℝ)) then 1 / ((n : ℝ)+1) else 0) ≤
    ∑ p ∈ range N ×ˢ range N, if p.1 ≤ n ∧ p.2 ≤ n then
      2 * Real.cos (((p.1:ℝ) - p.2) * x / 12) / ((n:ℝ)+1)^3 else 0 := by
  intro x n N hx hn
  rw [← sum_filter]
  have hf : (range N ×ˢ range N).filter (fun p : ℕ × ℕ => p.1 ≤ n ∧ p.2 ≤ n)
      = range (n+1) ×ˢ range (n+1) := by
    ext ⟨i, j⟩; simp only [mem_filter, mem_product, mem_range]; omega
  rw [hf]
  have hc : (0:ℝ) < ((n:ℝ)+1)^3 := by positivity
  split_ifs with h
  · -- every cosine is at least 1/2
    have hexp : (n:ℝ) * Real.exp (-(n:ℝ)) ≤ 1 := by
      have h1 := Real.add_one_le_exp (n:ℝ)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
    have key : ∀ p ∈ range (n+1) ×ˢ range (n+1),
        1 / ((n:ℝ)+1)^3 ≤ 2 * Real.cos (((p.1:ℝ) - p.2) * x / 12) / ((n:ℝ)+1)^3 := by
      rintro ⟨i, j⟩ hp
      simp only [mem_product, mem_range] at hp
      apply div_le_div_of_nonneg_right _ hc.le
      have hi : (i:ℝ) ≤ n := by exact_mod_cast (by omega : i ≤ n)
      have hj : (j:ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
      have hi0 : (0:ℝ) ≤ i := by positivity
      have hj0 : (0:ℝ) ≤ j := by positivity
      have hb : |((i:ℝ) - j) * x / 12| ≤ 1 := by
        rw [abs_div, abs_mul, abs_of_nonneg hx, abs_of_pos (by norm_num : (0:ℝ) < 12)]
        have hd : |(i:ℝ) - j| ≤ n := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        have : |(i:ℝ) - j| * x ≤ n * (6 * Real.exp (-(n:ℝ))) :=
          mul_le_mul hd h.le hx (by positivity)
        rw [div_le_one (by norm_num)]; nlinarith
      have hcos := Real.one_sub_sq_div_two_le_cos (x := ((i:ℝ) - j) * x / 12)
      have hsq : (((i:ℝ) - j) * x / 12)^2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (((i:ℝ) - j) * x / 12)]
      nlinarith
    calc 1 / ((n:ℝ)+1) = ∑ p ∈ range (n+1) ×ˢ range (n+1), 1 / ((n:ℝ)+1)^3 := by
          rw [sum_const, card_product, card_range, nsmul_eq_mul]; push_cast
          field_simp
      _ ≤ _ := sum_le_sum key
  · rw [← sum_div, ← mul_sum, packet_eq]; positivity
theorem OMA.solution : OMA.R_oeis_a348626_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a348626_R1_H2_R1_H1_R1.H1
  exact oma_leaf_oeis_a348626_R1_H2_R1_H1_R1_H1
