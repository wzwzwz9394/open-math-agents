import OMAReductions.R_oeis_a100826_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_oeis_a100826_R1_H2_R1

open OMA.S_oeis_a100826 Filter
open scoped Topology
open OMA.S_oeis_a100826 ParallelA100826 Filter
open scoped Topology

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ M : ℕ, ∀ n ≥ M, (1 ≤ n ∧ n.gcd (a n) = 1) → dist (((((Finset.Icc 1 n).filter (fun i => i.gcd (a i)=1)).card : ℝ)/n)) (6 / Real.pi^2) < ε

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ M : ℕ, ∀ n ≥ M, (1 ≤ n ∧ n.gcd (a n) = 1) → dist (((((Finset.Icc 1 n).filter (fun i => i.gcd (a i)=1)).card : ℝ)/n)) (6 / Real.pi^2) < ε

theorem main : H1 → H2 → OMA.R_oeis_a100826_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a100826_R1_H2_R1
