import OMAReductions.R_oeis_a397903_R1_H2_R1_H4_R1
import Mathlib

/-! Threshold split of H2 of oeis-a397903.R1.H2.R1.H4.R1 at n = 325; the finite range is checked by computation. -/

namespace OMA.R_oeis_a397903_R1_H2_R1_H4_R1_H2_R1

open OMA.R_oeis_a397903_R1_H2_R1_H4_R1
open OMA.S_oeis_a397903 ParallelA397903 Finset

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 325 → Odd n → 10 ^ 27 < n → 12 * n < ((Finset.range n ×ˢ Finset.range n).filter (fun p : ℕ × ℕ => p.1 + p.2 ≤ n ∧ p.1.Prime ∧ 2 < p.1 ∧ p.2.Prime ∧ 2 < p.2 ∧ (n - p.1 - p.2).Prime ∧ 2 < n - p.1 - p.2)).card

def H2 : Prop := ∀ n : ℕ, 325 < n → Odd n → 10 ^ 27 < n → 12 * n < ((Finset.range n ×ˢ Finset.range n).filter (fun p : ℕ × ℕ => p.1 + p.2 ≤ n ∧ p.1.Prime ∧ 2 < p.1 ∧ p.2.Prime ∧ 2 < p.2 ∧ (n - p.1 - p.2).Prime ∧ 2 < n - p.1 - p.2)).card

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a397903_R1_H2_R1_H4_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 325
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_oeis_a397903_R1_H2_R1_H4_R1_H2_R1
