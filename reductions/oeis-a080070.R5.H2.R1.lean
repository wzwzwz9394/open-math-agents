import OMAReductions.R_oeis_a080070_R5
import Mathlib

/-! Threshold split of H2 of oeis-a080070.R5 at n = 42; the finite range is checked by computation. -/

namespace OMA.R_oeis_a080070_R5_H2_R1

open OMA.R_oeis_a080070_R5
open OMA.S_oeis_a080070
open OMA.S_oeis_a080070 OMA.S_oeis_a080070.BT

def H1 : Prop := ∀ n : ℕ, 17 < n → n ≤ 42 → 3 * ((Finset.range (n+1)).filter (fun i => (seqT i).refl matches node leaf _)).card ≤ n

def H2 : Prop := ∀ n : ℕ, 42 < n → 3 * ((Finset.range (n+1)).filter (fun i => (seqT i).refl matches node leaf _)).card ≤ n

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a080070_R5.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 42
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_oeis_a080070_R5_H2_R1
