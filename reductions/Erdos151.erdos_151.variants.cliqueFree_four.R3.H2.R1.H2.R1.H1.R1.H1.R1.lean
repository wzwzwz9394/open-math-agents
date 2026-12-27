import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R1_H2_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R1_H2_R1_H1_R1_H1_R1

open Finset SimpleGraph
open scoped BigOperators Classical
open Finset SimpleGraph
open scoped Classical BigOperators
open SimpleGraph Finset
open scoped BigOperators Classical
open Finset SimpleGraph Erdos151Boundary
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    Erdos151.H n = 13 → Erdos151.H (n-9) ≤ 11 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∀ A B : Finset (Fin n), B.Nonempty → 2 * B.card ≤ n → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (n - B.card) < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S,
      8 ≤ (S.filter (G.Adj v)).card ∧
      20 ≤ ∑ u ∈ S.filter (G.Adj v), ((S.filter (G.Adj v)).filter (G.Adj u)).card) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 57 ≤ C.card) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    Erdos151.H n = 13 → Erdos151.H (n-9) ≤ 11 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∀ A B : Finset (Fin n), B.Nonempty → 2 * B.card ≤ n → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (n - B.card) < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S,
      8 ≤ (S.filter (G.Adj v)).card ∧
      20 ≤ ∑ u ∈ S.filter (G.Adj v), ((S.filter (G.Adj v)).filter (G.Adj u)).card) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 57 ≤ C.card) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R1_H2_R1_H1_R1_H1_R1
