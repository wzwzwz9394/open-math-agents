import OMAReductions.R_Erdos1049_erdos_1049_R1_H2_R2

/-! The scaled divisor series tail is dominated by a weighted geometric series. -/

theorem OMA.solution : OMA.R_Erdos1049_erdos_1049_R1_H2_R2.H1 := by
  intro a b hb ha N
  dsimp only
  have B : 0 < (b : ℝ) := by exact_mod_cast hb
  have A : (b : ℝ) < a := by exact_mod_cast ha
  have Ap := B.trans A
  let r := (b : ℝ) / a
  have rp : 0 < r := div_pos B Ap
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg rp.le]
    exact (div_lt_one Ap).mpr A
  let g (j : ℕ) := ((j + 1 : ℕ) : ℝ) * r ^ (j + 1)
  have hg : HasSum g (r / (1 - r)^2) := by
    unfold g
    rw [hasSum_nat_add_iff (f := fun n : ℕ => (n : ℝ) * r^n) 1]
    simpa using hasSum_coe_mul_geometric_of_norm_lt_one hr
  let f (j : ℕ) := ((j + 1).divisors.card : ℝ) * r ^ (j + 1)
  have fp (j : ℕ) : 0 < f j := by
    have hc : 0 < (j + 1).divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    unfold f
    positivity
  have hf : Summable f := Summable.of_nonneg_of_le (fun j => (fp j).le)
    (fun j => mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self (j+1))
      (pow_nonneg rp.le _)) hg.summable
  have hs : (∑' n : ℕ+, ((n : ℕ).divisors.card : ℝ) / ((a : ℝ) / b) ^ (n : ℕ)) =
      ∑' j, f j := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (n.divisors.card : ℝ) / ((a : ℝ) / b)^n)]
    simp only [f, r, div_eq_mul_inv, ← inv_pow, mul_inv_rev, inv_inv]
  have hp : (a : ℝ)^N * (∑ j ∈ Finset.range N, f j) =
      ((∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℤ) * b ^ n * a ^ (N-n) : ℤ) : ℝ) := by
    have he : Finset.Icc 1 N = Finset.Ico 1 (N+1) := by ext; simp
    rw [he, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    simp only [f, r, Nat.add_comm 1 j, div_pow]
    conv_lhs => lhs; rw [← Nat.add_sub_of_le (show j+1 ≤ N by omega), pow_add]
    field_simp
  rw [hs, ← hf.sum_add_tsum_nat_add N, mul_add, hp, add_sub_cancel_left, ← tsum_mul_left]
  have ht := ((summable_nat_add_iff N).mpr hf).mul_left ((a : ℝ)^N)
  constructor
  · exact ht.tsum_pos (fun j => (mul_pos (pow_pos Ap N) (fp _)).le) 0
      (mul_pos (pow_pos Ap N) (fp _))
  push_cast
  calc
    _ ≤ (b : ℝ)^N * (N + 1 : ℝ) * (r / (1-r)^2) := by
      have hm := hg.mul_left ((b : ℝ)^N * (N + 1 : ℝ))
      rw [← hm.tsum_eq]
      refine ht.tsum_le_tsum (fun j => ?_) hm.summable
      have hpow : (a : ℝ)^N * r^N = (b : ℝ)^N := by
        rw [← mul_pow, show (a : ℝ) * r = b from mul_div_cancel₀ _ Ap.ne']
      have hc : (((j+N+1).divisors.card : ℕ) : ℝ) ≤ (N+1 : ℝ) * ((j+1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.card_divisors_le_self (j+N+1)).trans
          (show j+N+1 ≤ (N+1)*(j+1) by nlinarith)
      dsimp only [f, g]
      rw [show r^(j+N+1) = r^N * r^(j+1) by rw [← pow_add]; congr 1; omega, ← hpow]
      convert mul_le_mul_of_nonneg_right hc (show 0 ≤ (a : ℝ)^N * r^N * r^(j+1) by positivity) using 1 <;>
        ring
    _ ≤ _ := by
      rw [mul_assoc _ (a : ℝ) (b : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hd : (1 : ℝ) ≤ a - (b : ℝ) := by exact_mod_cast (show 1 ≤ a-b by omega)
      calc
        _ = (a : ℝ) * b / ((a : ℝ)-b)^2 := by
          unfold r
          rw [show 1 - (b : ℝ)/a = ((a : ℝ)-b)/a by field_simp]
          rw [div_pow, div_div_eq_mul_div]
          congr 1
          field_simp
        _ ≤ _ := div_le_self (by positivity) (one_le_pow₀ hd)
