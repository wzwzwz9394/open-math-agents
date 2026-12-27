import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3

/-!
Split H2 at k = 300.
-/

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3_H2_R1

open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open SimpleGraph Finset

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 300 → 5 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v, ∃ w : (fromRel T.Adj).Walk u v, w.IsPath ∧ w.length = 4) →
      (∃ a b c, T.Adj a b ∧ T.Adj b c) → ContainsSubdigraph D T

def H2 : Prop :=
  ∀ (k : ℕ), 300 < k → 5 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v, ∃ w : (fromRel T.Adj).Walk u v, w.IsPath ∧ w.length = 4) →
      (∃ a b c, T.Adj a b ∧ T.Adj b c) → ContainsSubdigraph D T

theorem main : H1 → H2 → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3_H2_R1
