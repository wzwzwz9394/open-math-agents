import OMAReductions.R_oeis_a055023_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a055023.R1.H2.R1 at n = 35; the finite range is checked by computation. -/

namespace OMA.R_oeis_a055023_R1_H2_R1_H2_R1

open OMA.R_oeis_a055023_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 10 < n → n ≤ 35 → Squarefree n → n ∣ (∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1)) + 1 → n.Prime

def H2 : Prop := ∀ n : ℕ, 35 < n → Squarefree n → n ∣ (∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1)) + 1 → n.Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a055023_R1_H2_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 35
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_oeis_a055023_R1_H2_R1_H2_R1
