import OMAReductions.R_oeis_a343784_R1

open OMA.S_oeis_a343784

private lemma a_le_one (n : ℕ) : (A065043 n : ℝ) ≤ 1 := by
  unfold A065043
  split_ifs <;> norm_num

private lemma summable_liouville :
    Summable (fun k : ℕ => (A065043 (k + 1) : ℝ) / 2 ^ (k + 1)) := by
  have hgeom : Summable (fun k : ℕ => ((1 / 2 : ℝ)) ^ (k + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
  rw [one_div_pow]
  exact div_le_div_of_nonneg_right (a_le_one (k + 1)) (by positivity)

theorem OMA.solution : OMA.R_oeis_a343784_R1.H1 := by
  have v1 : A065043 1 = 1 := by unfold A065043; simp
  have v2 : A065043 2 = 0 := by
    unfold A065043
    rw [ArithmeticFunction.cardFactors_apply_prime (by norm_num)]
    decide
  have v3 : A065043 3 = 0 := by
    unfold A065043
    rw [ArithmeticFunction.cardFactors_apply_prime (by norm_num)]
    decide
  have v4 : A065043 4 = 1 := by
    unfold A065043
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num)]
    decide
  have hsplit : OMA.S_oeis_a343784.liouvilleNumber =
      (∑ k ∈ Finset.range 4, (A065043 (k + 1) : ℝ) / 2 ^ (k + 1)) +
      ∑' k : ℕ, (A065043 (k + 4 + 1) : ℝ) / 2 ^ (k + 4 + 1) := by
    unfold OMA.S_oeis_a343784.liouvilleNumber
    exact summable_liouville.sum_add_tsum_nat_add 4 |>.symm
  have hhead : ∑ k ∈ Finset.range 4, (A065043 (k + 1) : ℝ) / 2 ^ (k + 1) = 9 / 16 := by
    simp [Finset.sum_range_succ, v1, v2, v3, v4]; norm_num
  have htail_nonneg : 0 ≤ ∑' k : ℕ, (A065043 (k + 4 + 1) : ℝ) / 2 ^ (k + 4 + 1) :=
    tsum_nonneg (fun _ => by positivity)
  have hgeom0 : Summable (fun k : ℕ => ((1 / 2 : ℝ)) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htail_le : ∑' k : ℕ, (A065043 (k + 4 + 1) : ℝ) / 2 ^ (k + 4 + 1) ≤ 1 / 16 := by
    have hcomp : Summable (fun k : ℕ => (1 : ℝ) / 2 ^ (k + 5)) := by
      have heq : (fun k : ℕ => (1 : ℝ) / 2 ^ (k + 5)) = (fun k : ℕ => (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ k) := by
        funext k; rw [one_div_pow]; ring
      rw [heq]; exact hgeom0.mul_left (1 / 32)
    have hle : ∑' k : ℕ, (A065043 (k + 4 + 1) : ℝ) / 2 ^ (k + 4 + 1) ≤
        ∑' k : ℕ, (1 : ℝ) / 2 ^ (k + 5) := by
      refine Summable.tsum_le_tsum (fun k => ?_) (summable_liouville.comp_injective (add_left_injective 4)) hcomp
      rw [show k + 4 + 1 = k + 5 from rfl]
      exact div_le_div_of_nonneg_right (a_le_one _) (by positivity)
    have hval : ∑' k : ℕ, (1 : ℝ) / 2 ^ (k + 5) = 1 / 16 := by
      have heq : (fun k : ℕ => (1 : ℝ) / 2 ^ (k + 5)) = (fun k : ℕ => (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ k) := by
        funext k; rw [one_div_pow]; ring
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    linarith
  exact ⟨summable_liouville, ⟨v1, v2, v3, v4⟩, ⟨by linarith, by linarith⟩⟩
