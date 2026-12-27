import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R2
import Mathlib

/-! Threshold split of H2 of CarmichaelTotient.charmichaelTotient.R1.H4.R2 at n = 25; the finite range is checked by computation. -/

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R2_H2_R1

open OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R2
open CarmichaelTotient Nat
open CarmichaelExchangeR2
open CarmichaelTotient CarmichaelExchangeR2

def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 25 → 108 ∣ n → 49 ∣ n → 1849 ∣ n → 361 ∣ n → 16129 ∣ n → 2287^2 ∣ n → 4903^2 ∣ n → 5419^2 ∣ n → 13723^2 ∣ n → CarmichaelTotientFor n

def H2 : Prop := ∀ n : ℕ, 25 < n → 108 ∣ n → 49 ∣ n → 1849 ∣ n → 361 ∣ n → 16129 ∣ n → 2287^2 ∣ n → 4903^2 ∣ n → 5419^2 ∣ n → 13723^2 ∣ n → CarmichaelTotientFor n

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R2.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 25
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R2_H2_R1
