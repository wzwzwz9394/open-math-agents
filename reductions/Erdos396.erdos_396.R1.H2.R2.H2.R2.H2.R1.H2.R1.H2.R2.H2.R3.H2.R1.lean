import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R3
import Mathlib

open Finset

/-! Split at the least admissible value. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R3_H2_R1

def H1 : Prop := ∀ r : ℕ, 18 < r → r = 19 → ∃ a L : ℕ, r*((Finset.range L).lcm (fun j => (a+j+1)/((a+j+1).gcd (a+j+1).centralBinom))) ≤ L
def H2 : Prop := ∀ r : ℕ, 18 < r → r ≠ 19 → ∃ a L : ℕ, r*((Finset.range L).lcm (fun j => (a+j+1)/((a+j+1).gcd (a+j+1).centralBinom))) ≤ L
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R3.H2 := by
  intro hA hB r
  intro h1
  by_cases h : r = 19
  · exact hA r h1 h
  · exact hB r h1 h
end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R3_H2_R1
