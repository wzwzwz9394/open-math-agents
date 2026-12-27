import FormalConjectures.Wikipedia.LovaszPlummerConjecture

/-!
# Bipartite vs. Non-Bipartite Split for Sheehan's 4-Regular Second-Hamiltonian-Cycle Conjecture (`R3`)

Splits `LovaszPlummerConjecture.sheehan_conjecture` into bipartite 4-regular Hamiltonian graphs
(`H1`) and non-bipartite 4-regular Hamiltonian graphs (`H2`).
-/

open LovaszPlummerConjecture

namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R3

/-- Sheehan's conjecture for bipartite 4-regular Hamiltonian graphs. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v = 4) → G.IsBipartite →
    ∀ (v : V) (c : G.Walk v v), IsHamiltonianCycle G c →
      ∃ (w : V) (c' : G.Walk w w), IsHamiltonianCycle G c' ∧
        c'.edges.toFinset ≠ c.edges.toFinset

/-- Sheehan's conjecture for non-bipartite 4-regular Hamiltonian graphs. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v = 4) → ¬ G.IsBipartite →
    ∀ (v : V) (c : G.Walk v v), IsHamiltonianCycle G c →
      ∃ (w : V) (c' : G.Walk w w), IsHamiltonianCycle G c' ∧
        c'.edges.toFinset ≠ c.edges.toFinset

theorem main : H1 → H2 → type_of% @LovaszPlummerConjecture.sheehan_conjecture := by
  intro h1 h2 V _ _ G _ hdeg v c hc
  by_cases hb : G.IsBipartite
  · exact h1 G hdeg hb v c hc
  · exact h2 G hdeg hb v c hc

end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R3
