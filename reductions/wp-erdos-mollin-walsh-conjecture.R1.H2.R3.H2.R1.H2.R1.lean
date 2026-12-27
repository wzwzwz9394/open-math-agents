import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R3_H2_R1
import Mathlib

/-! Threshold split of H2 of wp-erdos-mollin-walsh-conjecture.R1.H2.R3.H2.R1 at j = 325; the finite range is checked by computation. -/

namespace OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R3_H2_R1_H2_R1

open OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R3_H2_R1
open Pell.Solution₁ OMA.S_wp_erdos_mollin_walsh_conjecture

def H1 : Prop := ∀ j : ℕ, 300 < j → j ≤ 325 → 63099718248586895676354911 ∣ 2*j+1 → ¬ Powerful ((Pell.Solution₁.mk (d := 7) 8 3 (by norm_num))^(2*j+1)).x.toNat

def H2 : Prop := ∀ j : ℕ, 325 < j → 63099718248586895676354911 ∣ 2*j+1 → ¬ Powerful ((Pell.Solution₁.mk (d := 7) 8 3 (by norm_num))^(2*j+1)).x.toNat

theorem H1_holds : H1 := by
  intro j hlo hhi
  interval_cases j <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R3_H2_R1.H2 := by
  intro hA hB j hlo
  by_cases hle : j ≤ 325
  · exact hA j (by omega) hle
  · exact hB j (by omega)

end OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R3_H2_R1_H2_R1
