import OMAStatements.S_e_erdos_girth
import Mathlib

-- Reduction e-erdos-girth.R1 of the Erdős girth conjecture:
-- Splits off the k = 1 triangle-free (girth ≥ 4, Ω(n^2) edges) Mantel/Turán theorem (H1, proved
-- unconditionally by balanced complete bipartite graphs K_{⌊n/2⌋, ⌈n/2⌉}) from the k ≥ 2 core (H2).

namespace OMA.R_e_erdos_girth_R1

/-- **The `k = 1` girth-4 case (Mantel/Turán complete bipartite construction).**
There exist `c > 0` and `N : ℕ` such that every `n ≥ N` admits a simple graph `G` on `Fin n` with
extended girth at least `4` (triangle-free) and at least `c * n ^ 2` edges. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n),
    ((4 : ℕ) : ℕ∞) ≤ G.egirth ∧ c * (n : ℝ) ^ (2 : ℝ) ≤ (G.edgeSet.ncard : ℝ)

/-- **The Erdős girth conjecture for `k ≥ 2` (girth at least `2k + 2 ≥ 6`).**
For every `k ≥ 2`, there exist `c > 0` and `N : ℕ` such that every `n ≥ N` admits a simple graph
on `Fin n` of extended girth at least `2k + 2` and at least `c * n ^ (1 + 1 / k)` edges. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n),
    (((2 * k + 2 : ℕ)) : ℕ∞) ≤ G.egirth ∧
      c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (G.edgeSet.ncard : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_e_erdos_girth.main := by
  intro h1 h2 k hk
  by_cases hk1 : k = 1
  · subst hk1
    have hexp : (1 : ℝ) + 1 / ((1 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hexp]
    exact h1
  · exact h2 k (by omega)

end OMA.R_e_erdos_girth_R1
