import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    13 ≤ Erdos151.H n →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧
      ∀ v ∈ S, 8 ≤ (S.filter (G.Adj v)).card) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    13 ≤ Erdos151.H n →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧
      ∀ v ∈ S, 8 ≤ (S.filter (G.Adj v)).card) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
