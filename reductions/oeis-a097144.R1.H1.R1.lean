import OMAReductions.R_oeis_a097144_R1

/-!
# Reduction of oeis-a097144.R1.H1 via exact prefix evaluation `chosenPrime = (0, 2, 7, 11)`

Evaluating the greedy Jacobi recurrence on the first steps yields `chosenPrime 2 = 7` (skipping `3`
and `5` since `(2 / 3) = (2 / 5) = -1`) and `chosenPrime 3 = 11` (`(3 / 11) = 1`). Over `p < 12`,
the four nonsquare Jacobi contributions at `p = 3, 5, 7, 11` sum to `(-1) + (-1) + 1 + 1 = 0`
identically, shifting the nonsquare cancellation sum to `p ∈ Finset.Ico 12 x` where `3 ≤ C p`.
-/

namespace OMA.R_oeis_a097144_R1_H1_R1

open OMA.S_oeis_a097144 Filter Topology

/-- Exact evaluation of `chosenPrime 2 = 7`, `chosenPrime 3 = 11`, and zero nonsquare sum below `12`. -/
def H1 : Prop := by
  classical
  let C := Nat.count (fun p => p.Prime ∧ p ∈ Set.range chosenPrime)
  exact chosenPrime 2 = 7 ∧ chosenPrime 3 = 11 ∧ C 12 = 3 ∧
    (∑ p ∈ Finset.range 12,
      if p.Prime ∧ (C p + 1).sqrt ^ 2 ≠ C p + 1 then jacobiSym (C p + 1 : ℕ) p else (0 : ℤ)) = 0

/-- Nonsquare Jacobi cancellation over primes `p ≥ 12` (where `3 ≤ C p`). -/
def H2 : Prop := by
  classical
  let C := Nat.count (fun p => p.Prime ∧ p ∈ Set.range chosenPrime)
  exact Tendsto (fun x : ℕ => ((∑ p ∈ Finset.Ico 12 x,
      if p.Prime ∧ (C p + 1).sqrt ^ 2 ≠ C p + 1 then jacobiSym (C p + 1 : ℕ) p else 0 : ℤ) : ℝ) /
      Nat.primeCounting' x) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_oeis_a097144_R1.H1 := by
  classical
  rintro ⟨_, _, _, hzero⟩ htail
  refine htail.congr' ?_
  filter_upwards [eventually_ge_atTop (12 : ℕ)] with x hx
  have hsplit : Finset.range x = Finset.range 12 ∪ Finset.Ico 12 x := by
    ext p
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range 12) (Finset.Ico 12 x) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_range, Finset.mem_Ico] at hp1 hp2
    omega
  rw [hsplit, Finset.sum_union hdisj, hzero, zero_add]

end OMA.R_oeis_a097144_R1_H1_R1
