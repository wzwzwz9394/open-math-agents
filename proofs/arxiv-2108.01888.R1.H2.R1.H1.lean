import OMAReductions.R_arxiv_2108_01888_R1_H2_R1


open scoped Classical

private lemma adjMatrix_pow_rat_eq_nat {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ (k : ℕ) (i j : Fin n), (G.adjMatrix ℚ ^ k) i j = ((G.adjMatrix ℕ ^ k) i j : ℚ)
  | 0, i, j => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | k + 1, i, j => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Nat.cast_mul, adjMatrix_pow_rat_eq_nat G k i u]
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp

theorem OMA.solution : OMA.R_arxiv_2108_01888_R1_H2_R1.H1 := by
  intro n k G H
  have hsum : ∀ M : SimpleGraph (Fin n),
      (∑ j, ∑ i, (M.adjMatrix ℚ ^ k) i j) = ((∑ j, ∑ i, (M.adjMatrix ℕ ^ k) i j : ℕ) : ℚ) := by
    intro M
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => adjMatrix_pow_rat_eq_nat M k i j
  rw [hsum H, hsum G]
  exact not_congr Nat.cast_inj
