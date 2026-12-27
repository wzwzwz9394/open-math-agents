import OMAReductions.R_Erdos85_erdos_85_R1_H2_R1

/-!
# Order-Parity Split (`Even n` vs. `Odd n`) for `Erdos85.erdos_85.R1.H2.R1.H1`

Combines threshold cutoffs via `max N₁ N₂` to split the `C₄`-free extremal threshold descent step
`Erdos85.erdos_85.R1.H2.R1.H1` cleanly by the parity of `n`:
- `H1`: even orders `Even n`;
- `H2`: odd orders `Odd n`.
-/

namespace OMA.R_Erdos85_erdos_85_R1_H2_R1_H1_R2

open SimpleGraph
open scoped Classical

/-- `C₄`-free extremal threshold descent on even orders `Even n`. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ d M : ℕ,
    (∃ j < n, d < Erdos85.f j) →
    n < M → M ≤ n + d + 2 → Even (M - n) → Odd d →
    d + 1 < Erdos85.f M → (∀ j < M, Erdos85.f j ≤ d + 1) →
    (∀ G : SimpleGraph (Fin M), ¬ cycleGraph 4 ⊑ G → d + 1 ≤ G.minDegree →
      G.IsRegularOfDegree (d + 1) ∧ ∀ v a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a) →
    d < Erdos85.f n

/-- `C₄`-free extremal threshold descent on odd orders `Odd n`. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, Odd n → ∀ d M : ℕ,
    (∃ j < n, d < Erdos85.f j) →
    n < M → M ≤ n + d + 2 → Even (M - n) → Odd d →
    d + 1 < Erdos85.f M → (∀ j < M, Erdos85.f j ≤ d + 1) →
    (∀ G : SimpleGraph (Fin M), ¬ cycleGraph 4 ⊑ G → d + 1 ≤ G.minDegree →
      G.IsRegularOfDegree (d + 1) ∧ ∀ v a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a) →
    d < Erdos85.f n

theorem main : H1 → H2 → OMA.R_Erdos85_erdos_85_R1_H2_R1.H1 := by
  rintro ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with hev | hodd
  · exact h₁ n (le_trans (le_max_left N₁ N₂) hn) hev
  · exact h₂ n (le_trans (le_max_right N₁ N₂) hn) hodd

end OMA.R_Erdos85_erdos_85_R1_H2_R1_H1_R2
