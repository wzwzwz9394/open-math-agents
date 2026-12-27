import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H2_R1_H2_R1

private lemma L {T} [Fintype T] {M K : T → T → ℂ}
    (hM : ∀ x : T → ℂ, 0 ≤ (∑ i, ∑ j, star (x i) * M i j * x j).re)
    (x : Fin 2 × Fin 2 × Fin 2 → T → ℂ) (h : ∀ i j, K i j = ∑ a, star (x a i) * M i j * x a j) :
    0 ≤ ∑ i, ∑ j, (K i j).re := by
  simp_rw [h, ← Complex.re_sum]
  rw [Finset.sum_comm_cycle, Complex.re_sum]
  exact Finset.sum_nonneg fun a _ => hM _

theorem OMA.solution : OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨y, S, Q, hy, hS, hQ, h⟩ ⟨v, ho, hk⟩
  refine (h v ho hk).not_gt ((mul_neg_of_neg_of_pos (by simpa) ?_).trans_le ?_)
  · simp only [Fintype.sum_prod_type, ← Complex.re_sum, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_add_distrib, mul_comm (v _ _), ho]
    norm_num
  · simp_rw [Complex.add_re, Finset.sum_add_distrib]
    refine add_nonneg (L hS (fun a i => v a.1 i.1 * v a.2.1 i.2.1 * v a.2.2 i.2.2) ?_)
      (L hQ (fun a i => v a.1 i.1 * v a.2.1 i.2.1 * star (v a.2.2 i.2.2)) ?_) <;>
      intro i j <;> simp [Fintype.sum_prod_type] <;> ring
