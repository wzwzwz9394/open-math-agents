import OMAReductions.R_arxiv_2008_05916_R1_H1_R1


open OMA.S_arxiv_2008_05916

private lemma pointwise_cutoff_bounds (z : ℂ) :
    max (0 : ℝ) (min 1 (2 - ‖z‖)) ≤ 1 ∧
      (1 : ℝ) ≤ max (0 : ℝ) (min 1 (2 - ‖z‖)) + max (0 : ℝ) (‖z‖ ^ 2 - 1) := by
  refine ⟨max_le (by norm_num) (min_le_left _ _), ?_⟩
  set r : ℝ := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  by_cases h1 : r ≤ 1
  · have hm : min (1 : ℝ) (2 - r) = 1 := min_eq_left (by linarith)
    rw [hm, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    have hnn : (0 : ℝ) ≤ max (0 : ℝ) (r ^ 2 - 1) := le_max_left _ _
    linarith
  · by_cases h2 : r ≤ 2
    · have hm : min (1 : ℝ) (2 - r) = 2 - r := min_eq_right (by linarith)
      rw [hm, max_eq_right (by linarith : (0 : ℝ) ≤ 2 - r)]
      have hsq : r - 1 ≤ max (0 : ℝ) (r ^ 2 - 1) :=
        le_trans (by nlinarith) (le_max_right (0 : ℝ) (r ^ 2 - 1))
      linarith
    · have hsq : (1 : ℝ) ≤ max (0 : ℝ) (r ^ 2 - 1) :=
        le_trans (by nlinarith) (le_max_right (0 : ℝ) (r ^ 2 - 1))
      have hnn : (0 : ℝ) ≤ max (0 : ℝ) (min 1 (2 - r)) := le_max_left _ _
      linarith

theorem OMA.solution : OMA.R_arxiv_2008_05916_R1_H1_R1.H1 := by
  intro n hn A
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcard : A.charpoly.roots.card = n := by
    have hsp : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
    have hdeg := Polynomial.Splits.natDegree_eq_card_roots hsp
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdeg
    exact hdeg.symm
  unfold esmIntegral
  constructor
  · have hsum_le : (A.charpoly.roots.map (fun z : ℂ => max (0 : ℝ) (min 1 (2 - ‖z‖)))).sum ≤
        (A.charpoly.roots.map (fun _ : ℂ => (1 : ℝ))).sum :=
      Multiset.sum_map_le_sum_map _ _ (fun z _ => (pointwise_cutoff_bounds z).1)
    rw [Multiset.map_const', hcard, Multiset.sum_replicate, nsmul_eq_mul, mul_one] at hsum_le
    rw [one_div_mul_eq_div, div_le_one hpos]
    exact hsum_le
  · have hsum_ge : (A.charpoly.roots.map (fun _ : ℂ => (1 : ℝ))).sum ≤
        (A.charpoly.roots.map (fun z : ℂ =>
          max (0 : ℝ) (min 1 (2 - ‖z‖)) + max (0 : ℝ) (‖z‖ ^ 2 - 1))).sum :=
      Multiset.sum_map_le_sum_map _ _ (fun z _ => (pointwise_cutoff_bounds z).2)
    rw [Multiset.map_const', hcard, Multiset.sum_replicate, nsmul_eq_mul, mul_one,
      Multiset.sum_map_add] at hsum_ge
    have hdiv := (div_le_div_iff_of_pos_right hpos).mpr hsum_ge
    rw [div_self hpos.ne', add_div] at hdiv
    simp only [one_div_mul_eq_div]
    linarith
