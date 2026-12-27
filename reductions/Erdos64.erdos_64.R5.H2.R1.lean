import OMAReductions.R_Erdos64_erdos_64_R5

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Erdos64_erdos_64_R5_H2_R1

open SimpleGraph Finset
open scoped Classical
open SimpleGraph Finset
open scoped Classical
open Erdos64HighVertices (cycle_of_ring square_of_four)
open Finset
open scoped symmDiff
open SimpleGraph Finset
open Classical in
open SimpleGraph Finset
open Finset SimpleGraph Erdos64Bipartition Erdos64Parity
open Classical in
open Finset MvPolynomial
open scoped Classical
open SimpleGraph Finset
open Classical in
open Classical in
open Classical in
open Classical in
open Classical in
open Finset SimpleGraph
open scoped Classical
open SimpleGraph Finset Erdos64Parity
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (G : SimpleGraph (Fin n)), 3 ≤ G.minDegree → (∃ v, 3 < G.degree v) →
    (∀ S : Set (Fin n), S.Nonempty → S ≠ Set.univ → (G.induce S).minDegree < 3) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    2 * n + 3 ≤ 3 * (univ.filter (fun x => G.degree x = 3)).card →
    (∀ S : Finset (Fin n), S.Nonempty →
      2 * (univ.filter (fun v => v ∉ S ∧ 3 ≤ (G.neighborFinset v ∩ S).card)).card +
        (univ.filter (fun v => v ∉ S ∧ (G.neighborFinset v ∩ S).card = 2)).card + 2 ≤
        2 * S.card) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (G : SimpleGraph (Fin n)), 3 ≤ G.minDegree → (∃ v, 3 < G.degree v) →
    (∀ S : Set (Fin n), S.Nonempty → S ≠ Set.univ → (G.induce S).minDegree < 3) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    2 * n + 3 ≤ 3 * (univ.filter (fun x => G.degree x = 3)).card →
    (∀ S : Finset (Fin n), S.Nonempty →
      2 * (univ.filter (fun v => v ∉ S ∧ 3 ≤ (G.neighborFinset v ∩ S).card)).card +
        (univ.filter (fun v => v ∉ S ∧ (G.neighborFinset v ∩ S).card = 2)).card + 2 ≤
        2 * S.card) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R5.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R5_H2_R1
