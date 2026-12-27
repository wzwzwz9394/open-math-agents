import OMAReductions.R_graham_haggkvist_conjecture_R1_H1_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_graham_haggkvist_conjecture_R1_H1_R1_H2_R1

open scoped BigOperators
open OMA.S_graham_haggkvist_conjecture
open OMA.R_graham_haggkvist_conjecture_R1

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → 5 ≤ m → ∀ (T : SimpleGraph (Fin (m + 1))), T.IsTree →
    (∃ x y : Fin (m + 1), 4 ≤ T.dist x y) →
    ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → Nonempty (G.Coloring (Fin 2)) →
      (∀ v, (G.neighborSet v).ncard = 2 * m) →
      (∃ (u : V) (c : G.Walk u u) (x y : Fin (m + 1)),
        c.IsCycle ∧ 4 ≤ c.length ∧ c.length ≤ T.dist x y) →
      HasTDecomposition T G

def H2 : Prop :=
  ∀ (m : ℕ), 300 < m → 5 ≤ m → ∀ (T : SimpleGraph (Fin (m + 1))), T.IsTree →
    (∃ x y : Fin (m + 1), 4 ≤ T.dist x y) →
    ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.Connected → Nonempty (G.Coloring (Fin 2)) →
      (∀ v, (G.neighborSet v).ncard = 2 * m) →
      (∃ (u : V) (c : G.Walk u u) (x y : Fin (m + 1)),
        c.IsCycle ∧ 4 ≤ c.length ∧ c.length ≤ T.dist x y) →
      HasTDecomposition T G

theorem main : H1 → H2 → OMA.R_graham_haggkvist_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 m
  by_cases h : m ≤ 300
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_graham_haggkvist_conjecture_R1_H1_R1_H2_R1
