import OMAReductions.R_vizing_independence_critical_graphs_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_vizing_independence_critical_graphs_R1_H1_R1

open Classical

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 6 ≤ n → ∀ (G : SimpleGraph (Fin n)),
    OMA.S_vizing_independence_critical_graphs.IsCritical G →
    3 ≤ G.maxDegree → G.maxDegree ≤ 6 →
    (∀ v : Fin n, 2 ≤ G.degree v) →
    G.edgeFinset.card ≤ G.maxDegree * (n / 2) →
    ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → 2 * S.card ≤ n

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 6 ≤ n → ∀ (G : SimpleGraph (Fin n)),
    OMA.S_vizing_independence_critical_graphs.IsCritical G →
    3 ≤ G.maxDegree → G.maxDegree ≤ 6 →
    (∀ v : Fin n, 2 ≤ G.degree v) →
    G.edgeFinset.card ≤ G.maxDegree * (n / 2) →
    ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → 2 * S.card ≤ n

theorem main : H1 → H2 → OMA.R_vizing_independence_critical_graphs_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_vizing_independence_critical_graphs_R1_H1_R1
