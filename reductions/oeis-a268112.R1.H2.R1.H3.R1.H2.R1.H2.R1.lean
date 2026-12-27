import OMAReductions.R_oeis_a268112_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a268112.R1.H2.R1.H3.R1.H2.R1 at p = 325; the finite range is checked by computation. -/

namespace OMA.R_oeis_a268112_R1_H2_R1_H3_R1_H2_R1_H2_R1

open OMA.R_oeis_a268112_R1_H2_R1_H3_R1_H2_R1
open Finset OMA.S_oeis_a268112

def H1 : Prop := ∀ p : ℕ, 300 < p → p ≤ 325 → p.Prime → 3511 < p → 2^(p-1) ≡ 1 [MOD p^3] → 48*((2:ZMod (p^5))^(p-1)-1) ≠ 7*(p:ZMod (p^5))^3*(∑ i ∈ Icc 1 ((p-1)/2), ((i:ZMod (p^5))⁻¹)^3)

def H2 : Prop := ∀ p : ℕ, 325 < p → p.Prime → 3511 < p → 2^(p-1) ≡ 1 [MOD p^3] → 48*((2:ZMod (p^5))^(p-1)-1) ≠ 7*(p:ZMod (p^5))^3*(∑ i ∈ Icc 1 ((p-1)/2), ((i:ZMod (p^5))⁻¹)^3)

theorem H1_holds : H1 := by
  intro p hlo hhi
  intros
  omega

theorem main : H1 → H2 → OMA.R_oeis_a268112_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro hA hB p hlo
  by_cases hle : p ≤ 325
  · exact hA p (by omega) hle
  · exact hB p (by omega)

end OMA.R_oeis_a268112_R1_H2_R1_H3_R1_H2_R1_H2_R1
