import OMAReductions.R_arxiv_2504_16205_R1_H1_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_arxiv_2504_16205_R1_H1_R1_H1_R1

open OMA.S_arxiv_2504_16205 OMA.R_arxiv_2504_16205_R1

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → ∀ [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)),
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = 3) → G.Connected →
    (∃ c : ZMod m, ∀ y : ZMod m, G.Adj (0, 0) (y, 1) ↔ y = c) →
    (∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (r, 1))) →
    (∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (2 * r, 1))) →
    (∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (2 * r, 0) ∧ G.Adj (0, 1) (r, 1))) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle

def H2 : Prop :=
  ∀ (m : ℕ), 300 < m → ∀ [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)),
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = 3) → G.Connected →
    (∃ c : ZMod m, ∀ y : ZMod m, G.Adj (0, 0) (y, 1) ↔ y = c) →
    (∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (r, 1))) →
    (∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (2 * r, 1))) →
    (∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (2 * r, 0) ∧ G.Adj (0, 1) (r, 1))) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle

theorem main : H1 → H2 → OMA.R_arxiv_2504_16205_R1_H1_R1.H1 := by
  intro h1 h2 m
  by_cases h : m ≤ 300
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2504_16205_R1_H1_R1_H1_R1
