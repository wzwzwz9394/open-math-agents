import OMAReductions.R_arxiv_2108_01888_R1

/-!
# Reduction of arxiv-2108.01888.R1.H2 from rational matrix powers to `ℕ` walk-count matrices

Since `Nat.cast : ℕ → ℚ` commutes with adjacency matrix multiplication and powers, walk-sum
discrepancies over `ℚ` agree identically with `ℕ` adjacency matrix powers `G.adjMatrix ℕ ^ k`,
and for `n ≤ 2` the index range `2 ≤ k < n` is empty.
-/

namespace OMA.R_arxiv_2108_01888_R1_H2_R1

open OMA.S_arxiv_2108_01888 Matrix Filter
open scoped Classical Topology

/-- Exact equivalence between rational and natural adjacency-power walk totals for all `n, k`. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (G H : SimpleGraph (Fin n)),
    ((∑ j, ∑ i, (H.adjMatrix ℚ ^ k) i j) ≠ (∑ j, ∑ i, (G.adjMatrix ℚ ^ k) i j)) ↔
      ((∑ j, ∑ i, (H.adjMatrix ℕ ^ k) i j) ≠ (∑ j, ∑ i, (G.adjMatrix ℕ ^ k) i j))

/-- Vanishing density of cospectral mates with distinct `ℕ` walk totals on `n ≥ 3` vertices. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    (Set.ncard {G : SimpleGraph (Fin n) |
      3 ≤ n ∧ ∃ H : SimpleGraph (Fin n), specPoly H = specPoly G ∧
        ∃ k : ℕ, 2 ≤ k ∧ k < n ∧
          (∑ j, ∑ i, (H.adjMatrix ℕ ^ k) i j) ≠
          (∑ j, ∑ i, (G.adjMatrix ℕ ^ k) i j)} : ℝ) /
            (2 : ℝ) ^ n.choose 2) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_arxiv_2108_01888_R1.H2 := by
  intro h1 h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hset :
      {G : SimpleGraph (Fin n) |
        3 ≤ n ∧ ∃ H : SimpleGraph (Fin n), specPoly H = specPoly G ∧
          ∃ k : ℕ, 2 ≤ k ∧ k < n ∧
            (∑ j, ∑ i, (H.adjMatrix ℕ ^ k) i j) ≠
            (∑ j, ∑ i, (G.adjMatrix ℕ ^ k) i j)} =
      {G : SimpleGraph (Fin n) |
        ∃ H : SimpleGraph (Fin n), specPoly H = specPoly G ∧
          ∃ k : ℕ, 2 ≤ k ∧ k < n ∧
            (∑ j, ∑ i, (H.adjMatrix ℚ ^ k) i j) ≠
            (∑ j, ∑ i, (G.adjMatrix ℚ ^ k) i j)} := by
    ext G
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, H, hspec, k, hk2, hkn, hne⟩
      exact ⟨H, hspec, k, hk2, hkn, (h1 n k G H).mpr hne⟩
    · rintro ⟨H, hspec, k, hk2, hkn, hne⟩
      exact ⟨hn3, H, hspec, k, hk2, hkn, (h1 n k G H).mp hne⟩
  rw [hset]

end OMA.R_arxiv_2108_01888_R1_H2_R1
