import OMAReductions.R_Erdos1050_erdos_1050_variants_transcendental_R2

namespace OMA.R_Erdos1050_erdos_1050_variants_transcendental_R2_H1_R1

open Polynomial

def H1 : Prop := ∀ t : ℤ, 0 < t → ∀ N : ℕ,
    |(∑' n : ℕ, 1 / ((2 : ℝ)^(n+1) + t)) - (∑ n ∈ Finset.range N, 1 / ((2 : ℚ)^(n+1) + t))| ≤ (((1/2 : ℚ)^N) : ℝ)

/-- A finite rational certificate. Translate to the partial sum and bound
every nonconstant term on the entire tail interval. -/
def H2 : Prop := ∀ t : ℤ, 0 < t → Odd t → ∀ p : ℚ[X], p ≠ 0 → ∃ N : ℕ,
    let q := p.comp (X + C ((∑ n ∈ Finset.range N, 1 / ((2 : ℚ)^(n+1) + t))))
    (∑ i ∈ Finset.range q.natDegree, |q.coeff (i+1)| * ((1/2 : ℚ)^N) ^ (i+1)) <
      |q.coeff 0|

theorem tail_bound : H1 := by
  intro t ht N
  let f (n : ℕ) := 1 / ((2 : ℝ)^(n+1) + t)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hf (n : ℕ) : 0 ≤ f n := by unfold f; positivity
  have hg := summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have bound (n : ℕ) : f (n+N) ≤ (1/2 : ℝ)^(N+1) * (1/2 : ℝ)^n := by
    rw [← pow_add, div_pow, one_pow, show N+1+n = n+N+1 by omega]
    exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right ht'.le)
  have gs := hg.mul_left ((1/2 : ℝ)^(N+1))
  have fs : Summable (fun n => f (n+N)) :=
    Summable.of_nonneg_of_le (fun n => hf _) bound gs
  have all := (summable_nat_add_iff N).mp fs
  push_cast
  change |(∑' n, f n) - ∑ n ∈ Finset.range N, f n| ≤ _
  rw [← all.sum_add_tsum_nat_add N, add_sub_cancel_left,
    abs_of_nonneg (tsum_nonneg (fun n => hf (n+N)))]
  refine (fs.tsum_le_tsum bound gs).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num [pow_succ]
  <;> linarith

theorem main : H1 → H2 → OMA.R_Erdos1050_erdos_1050_variants_transcendental_R2.H1 := by
  intro tail cert t ht ho
  rintro ⟨p, hp, root⟩
  obtain ⟨N, hN⟩ := cert t ht ho p hp
  let q := p.comp (X + C ((∑ n ∈ Finset.range N, 1 / ((2 : ℚ)^(n+1) + t))))
  let x := (∑' n : ℕ, 1 / ((2 : ℝ)^(n+1) + t)) - (∑ n ∈ Finset.range N, 1 / ((2 : ℚ)^(n+1) + t))
  have hx : |x| ≤ (((1/2 : ℚ)^N) : ℝ) := tail t ht N
  have hz : aeval x q = 0 := by
    simpa [q, aeval_comp, x] using root
  rw [aeval_eq_sum_range, Finset.sum_range_succ'] at hz
  simp only [Algebra.smul_def, show ∀ a : ℚ, algebraMap ℚ ℝ a = (a : ℝ) from fun _ => rfl, pow_zero, mul_one] at hz
  have hc : (∑ i ∈ Finset.range q.natDegree,
      |(q.coeff (i+1) : ℝ)| * (((1/2 : ℚ)^N) : ℝ) ^ (i+1)) < |(q.coeff 0 : ℝ)| := by
    change (∑ i ∈ Finset.range q.natDegree, |q.coeff (i+1)| * ((1/2 : ℚ)^N) ^ (i+1)) < |q.coeff 0| at hN
    have h := (Rat.cast_lt (K := ℝ)).mpr hN
    push_cast at h ⊢
    exact h
  apply (not_le_of_gt hc)
  rw [← abs_neg, ← eq_neg_of_add_eq_zero_left hz]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul, abs_pow]
  gcongr

end OMA.R_Erdos1050_erdos_1050_variants_transcendental_R2_H1_R1
