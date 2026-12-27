import OMAReductions.R_oeis_a082885_R1

/-!
# Proof of `oeis-a082885.R1.H2`

Proves the weighted Cesaro (Stolz-Cesaro / Toeplitz) limit theorem for ratios of partial sums:
if `v i > 0`, `∑_{i < N} v i → ∞`, and `u i / v i → L`, then
`(∑_{i < N} u i) / (∑_{i < N} v i) → L`.
Given `ε > 0`, split the error sum `∑_{i < N} (u i - L * v i)` at an index `M` beyond which
`|u i / v i - L| < ε / 2`, bound the tail by `(ε / 2) * ∑_{i < N} v i`, and divide the fixed
prefix error by the diverging denominator `∑_{i < N} v i`.
-/

open Filter Finset
open scoped Topology

theorem OMA.solution : OMA.R_oeis_a082885_R1.H2 := by
  intro u v L hv hdiv hlim
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
  let C : ℝ := |∑ i ∈ range M, (u i - L * v i)|
  have hC_nonneg : 0 ≤ C := abs_nonneg _
  obtain ⟨N₁, hN₁⟩ := (Filter.tendsto_atTop_atTop.mp hdiv) (2 * C / ε + 1)
  refine ⟨max M N₁, fun N hN => ?_⟩
  have hMN : M ≤ N := le_trans (le_max_left M N₁) hN
  have hN₁N : N₁ ≤ N := le_trans (le_max_right M N₁) hN
  set S : ℝ := ∑ i ∈ range N, v i
  have hS_ge : 2 * C / ε + 1 ≤ S := hN₁ N hN₁N
  have hCdiv_nonneg : 0 ≤ 2 * C / ε := div_nonneg (mul_nonneg (by norm_num) hC_nonneg) hε.le
  have hS_pos : 0 < S := by linarith
  have hC_lt : C < (ε / 2) * S := by
    have hmul : (ε / 2) * (2 * C / ε + 1) ≤ (ε / 2) * S :=
      mul_le_mul_of_nonneg_left hS_ge (half_pos hε).le
    have hsimp : (ε / 2) * (2 * C / ε + 1) = C + ε / 2 := by
      field_simp [hε.ne']
    linarith
  have hrew : (∑ i ∈ range N, u i) / S - L =
      (∑ i ∈ range N, (u i - L * v i)) / S := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ i ∈ range N, u i) / S - L = ((∑ i ∈ range N, u i) - L * S) / S
    field_simp [hS_pos.ne']
  have hsplit : ∑ i ∈ range N, (u i - L * v i) =
      (∑ i ∈ range M, (u i - L * v i)) + (∑ i ∈ Ico M N, (u i - L * v i)) :=
    (Finset.sum_range_add_sum_Ico (fun i => u i - L * v i) hMN).symm
  have htail : |∑ i ∈ Ico M N, (u i - L * v i)| ≤ (ε / 2) * S := by
    have hterm : ∀ i ∈ Ico M N, |u i - L * v i| ≤ (ε / 2) * v i := by
      intro i hi
      have hiM : M ≤ i := (Finset.mem_Ico.mp hi).1
      have hdist : |u i / v i - L| < ε / 2 := by
        simpa [Real.dist_eq] using hM i hiM
      have hvi : 0 < v i := hv i
      have hfac : u i - L * v i = (u i / v i - L) * v i := by
        field_simp [hvi.ne']
      rw [hfac, abs_mul, abs_of_pos hvi]
      exact mul_le_mul_of_nonneg_right hdist.le hvi.le
    have hsum_v : ∑ i ∈ Ico M N, v i ≤ S := by
      have hsp := Finset.sum_range_add_sum_Ico v hMN
      have hpref : 0 ≤ ∑ i ∈ range M, v i := Finset.sum_nonneg fun i _ => (hv i).le
      linarith
    calc
      |∑ i ∈ Ico M N, (u i - L * v i)|
          ≤ ∑ i ∈ Ico M N, |u i - L * v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Ico M N, (ε / 2) * v i := Finset.sum_le_sum hterm
      _ = (ε / 2) * ∑ i ∈ Ico M N, v i := (Finset.mul_sum _ _ _).symm
      _ ≤ (ε / 2) * S := mul_le_mul_of_nonneg_left hsum_v (half_pos hε).le
  have hnum : |∑ i ∈ range N, (u i - L * v i)| < ε * S := by
    rw [hsplit]
    have htri : |(∑ i ∈ range M, (u i - L * v i)) + (∑ i ∈ Ico M N, (u i - L * v i))| ≤
        C + |∑ i ∈ Ico M N, (u i - L * v i)| := abs_add_le _ _
    linarith
  rw [Real.dist_eq, hrew, abs_div, abs_of_pos hS_pos, div_lt_iff₀ hS_pos]
  exact hnum
