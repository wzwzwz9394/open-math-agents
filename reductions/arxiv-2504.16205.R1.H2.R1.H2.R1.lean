import OMAReductions.R_arxiv_2504_16205_R1_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_arxiv_2504_16205_R1_H2_R1_H2_R1

open OMA.S_arxiv_2504_16205 OMA.R_arxiv_2504_16205_R1

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → ∀ [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (d : ℕ),
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = d) → 3 ≤ d → G.Connected →
    ¬ (∃ m' : ℕ, ∃ _ : NeZero m', m' % 6 = 5 ∧ Nonempty (G ≃g GP2 m')) →
    (∃ a b : ZMod m, a ≠ b ∧ G.Adj (0, 0) (a, 1) ∧ G.Adj (0, 0) (b, 1)) →
    (∀ a b : ZMod m, a ≠ b → G.Adj (0, 0) (a, 1) → G.Adj (0, 0) (b, 1) → ¬ IsUnit (a - b)) →
    (∃ a : ZMod m, G.Adj (0, 0) (a, 1) ∧
      AddSubgroup.closure {x : ZMod m | G.Adj (0, 0) (x + a, 1)} ≠ ⊤) →
    (∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (r, 1))) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle

/-! ### Part 1: List-chain to Walk conversions -/

def H2 : Prop :=
  ∀ (m : ℕ), 300 < m → ∀ [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (d : ℕ),
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = d) → 3 ≤ d → G.Connected →
    ¬ (∃ m' : ℕ, ∃ _ : NeZero m', m' % 6 = 5 ∧ Nonempty (G ≃g GP2 m')) →
    (∃ a b : ZMod m, a ≠ b ∧ G.Adj (0, 0) (a, 1) ∧ G.Adj (0, 0) (b, 1)) →
    (∀ a b : ZMod m, a ≠ b → G.Adj (0, 0) (a, 1) → G.Adj (0, 0) (b, 1) → ¬ IsUnit (a - b)) →
    (∃ a : ZMod m, G.Adj (0, 0) (a, 1) ∧
      AddSubgroup.closure {x : ZMod m | G.Adj (0, 0) (x + a, 1)} ≠ ⊤) →
    (∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (r, 1))) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle

/-! ### Part 1: List-chain to Walk conversions -/

theorem main : H1 → H2 → OMA.R_arxiv_2504_16205_R1_H2_R1.H2 := by
  intro h1 h2 m
  by_cases h : m ≤ 300
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2504_16205_R1_H2_R1_H2_R1
