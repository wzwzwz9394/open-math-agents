-- Credit: @amp2600
-- Credit: @longvvy
import OMAReductions.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R2

theorem OMA.solution :
    OMA.R_wp_does_a_moore_graph_with_girth_5_and_degree_57_exist_R2.H2 := by
  intro n d x y hx hy
  have h2 : 2 * (∑ k : Fin n, x k * y k) ≤ (∑ k : Fin n, x k * x k) + (∑ k : Fin n, y k * y k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    zify
    nlinarith [sq_nonneg ((x k : ℤ) - (y k : ℤ))]
  omega
