import OMAReductions.R_oeis_a338472_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a338472.R1.H2.R1 at n = 26; the finite range is checked by computation. -/

namespace OMA.R_oeis_a338472_R1_H2_R1_H2_R1

open OMA.R_oeis_a338472_R1_H2_R1
open Finset

def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 26 → Odd n → ¬ 3 ∣ n → n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i^(n-1) → n.Prime

def H2 : Prop := ∀ n : ℕ, 26 < n → Odd n → ¬ 3 ∣ n → n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i^(n-1) → n.Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a338472_R1_H2_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 26
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_oeis_a338472_R1_H2_R1_H2_R1
