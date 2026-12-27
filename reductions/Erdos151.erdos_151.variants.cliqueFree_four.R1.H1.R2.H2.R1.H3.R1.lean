import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1_H3_R1

open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph Erdos151DegreeEight
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph Erdos151Peeling Erdos151Slack
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph Erdos151FreeSets Erdos151DegreeEight
open Erdos151Peeling Erdos151Slack
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph Erdos151FreeSets Erdos151Sparse Erdos151DegreeEight
open Erdos151Peeling Erdos151Slack
open scoped Classical
open Finset SimpleGraph Erdos151FreeSets Erdos151Sparse
open scoped Classical
open Finset SimpleGraph Erdos151FreeSets Erdos151Sparse
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph Erdos151FreeSets Erdos151Sparse
open Erdos151Peeling Erdos151Slack Erdos151DegreeEight
open scoped Classical
open Finset SimpleGraph Erdos151FreeSets
open scoped Classical
open Finset SimpleGraph Erdos151FreeSets Erdos151ExchangeFibers
open scoped Classical
open Finset SimpleGraph Erdos151FreeSets Erdos151ExchangeFibers Erdos151PivotCharges
open scoped Classical
open Finset SimpleGraph Erdos151FreeSets Erdos151DegreeEight
open Erdos151PivotGraph Erdos151Sparse
open scoped Classical
open Finset SimpleGraph Erdos151DegreeEight
open scoped Classical
open Finset SimpleGraph Erdos151FreeSets Erdos151DegreeEight
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open Finset SimpleGraph
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph Erdos151Peeling Erdos151Slack Erdos151FreeSets
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph Erdos151FreeSets Erdos151DegreeEight
open Erdos151PivotGraph Erdos151Sparse
open scoped Classical
open Finset SimpleGraph Erdos151Peeling Erdos151Slack Erdos151FreeSets
open scoped Classical
open Finset SimpleGraph Erdos151FreeSets Erdos151Sparse
open Erdos151Peeling Erdos151Slack Erdos151DegreeEight
open scoped Classical
open Finset SimpleGraph Erdos151FreeSets Erdos151DegreeEight
open Erdos151Peeling Erdos151Slack
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph Erdos151Peeling Erdos151Slack Erdos151FreeSets
open scoped Classical
open Finset SimpleGraph Erdos151Peeling Erdos151Slack Erdos151FreeSets
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph Erdos151Peeling Erdos151Slack
open scoped Classical
open Finset SimpleGraph Erdos151Peeling Erdos151Slack Erdos151FreeSets
open scoped Classical
open Finset SimpleGraph Erdos151Peeling Erdos151Slack Erdos151FreeSets
open scoped Classical
open Finset SimpleGraph Erdos151FreeSets Erdos151Peeling Erdos151Slack
open scoped Classical
open Finset SimpleGraph Erdos151FreeSets
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph Erdos151Peeling Erdos151Slack Erdos151FreeSets Erdos151DegreeEight
open scoped Classical
open Finset SimpleGraph Erdos151Peeling Erdos151Slack Erdos151FreeSets Erdos151DegreeEight
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    (n < 64 ∨ Erdos151.H n ≠ 13) →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S, 7 ≤ (S.filter (G.Adj v)).card) →
    (¬ ∃ (F : SimpleGraph (Fin n)) (r : Fin n → ℕ), F.CliqueFree 3 ∧
      (∀ u v, G.Adj u v → (∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) → F.Adj u v) ∧
      ∀ t : Finset (Fin n), G.IsNClique 3 t → F.IsIndepSet (t : Set (Fin n)) →
        ∃ x ∈ t, ∃ p, F.Adj x p ∧ r p < r x ∧
          ∀ q, F.Adj p q → q = x ∨ ∃ y ∈ t, y ≠ x ∧ F.Adj y q) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    (n < 64 ∨ Erdos151.H n ≠ 13) →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S, 7 ≤ (S.filter (G.Adj v)).card) →
    (¬ ∃ (F : SimpleGraph (Fin n)) (r : Fin n → ℕ), F.CliqueFree 3 ∧
      (∀ u v, G.Adj u v → (∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) → F.Adj u v) ∧
      ∀ t : Finset (Fin n), G.IsNClique 3 t → F.IsIndepSet (t : Set (Fin n)) →
        ∃ x ∈ t, ∃ p, F.Adj x p ∧ r p < r x ∧
          ∀ q, F.Adj p q → q = x ∨ ∃ y ∈ t, y ≠ x ∧ F.Adj y q) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1.H3 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1_H3_R1
