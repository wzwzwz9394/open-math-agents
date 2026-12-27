import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v : Fin n, G.degree v = 7) → G.totalChromaticNumber ≤ 9

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v : Fin n, G.degree v = 7) → G.totalChromaticNumber ≤ 9

theorem main : H1 → H2 → OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H2_R1
