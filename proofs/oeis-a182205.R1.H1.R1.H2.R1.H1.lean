import OMAReductions.R_oeis_a182205_R1_H1_R1_H2_R1
import Mathlib

open OMA.S_oeis_a182205 Finset

theorem OMA.solution : OMA.R_oeis_a182205_R1_H1_R1_H2_R1.H1 := by
  intro K hK n hn
  let k := n / 12
  have hk : K ≤ k := by dsimp [k]; omega
  have h12k_le : 12 * k ≤ n := Nat.mul_div_le n 12
  have hn_lt : n < 12 * k + 12 := by dsimp [k]; omega
  have hchk := hK k hk
  have hmono :
      (∑ i ∈ range (12 * k), if a i % 2 = 0 then 1 else 0) ≤
      (∑ i ∈ range n, if a i % 2 = 0 then 1 else 0) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono h12k_le)
  have h1 : 5 * n ≤ 12 * (5 * k + 5) := by omega
  have h2 : 12 * (5 * k + 5) ≤ 12 * (∑ i ∈ range n, if a i % 2 = 0 then 1 else 0) :=
    Nat.mul_le_mul_left 12 (le_trans hchk hmono)
  exact le_trans h1 h2
