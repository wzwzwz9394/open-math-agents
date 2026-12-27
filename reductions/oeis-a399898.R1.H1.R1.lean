import OMAReductions.R_oeis_a399898_R1

/-!
Split H1 at g 0 0 = 300.
-/

namespace OMA.R_oeis_a399898_R1_H1_R1

open OMA.S_oeis_a399898 Finset Filter
open scoped Topology Classical
open OMA.S_oeis_a399898 ParallelA399898 Finset Filter
open scoped Topology Classical

def H1 : Prop :=
  ∀ g : ℕ → ℕ → ℕ, g 0 0 ≤ 300 → IsConstruction g → ∀ᶠ R : ℕ in atTop, 2*(∑ i∈range R,((Ico 1 (g R 0)).filter (fun s => ∃ c∈Icc 1 (g R 0), sumPrefix g i c=s)).card/2)+R ≤ g R 0

def H2 : Prop :=
  ∀ g : ℕ → ℕ → ℕ, 300 < g 0 0 → IsConstruction g → ∀ᶠ R : ℕ in atTop, 2*(∑ i∈range R,((Ico 1 (g R 0)).filter (fun s => ∃ c∈Icc 1 (g R 0), sumPrefix g i c=s)).card/2)+R ≤ g R 0

theorem main : H1 → H2 → OMA.R_oeis_a399898_R1.H1 := by
  intro h1 h2 g
  by_cases h : g 0 0 ≤ 300
  · exact h1 g h
  · exact h2 g (Nat.lt_of_not_ge h)

end OMA.R_oeis_a399898_R1_H1_R1
