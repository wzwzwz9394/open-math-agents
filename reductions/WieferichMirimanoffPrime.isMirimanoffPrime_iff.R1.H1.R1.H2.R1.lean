import OMAReductions.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H1_R1
import Mathlib

/-! Threshold split of H2 of WieferichMirimanoffPrime.isMirimanoffPrime_iff.R1.H1.R1 at p = 325; the finite range is checked by computation. -/

namespace OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H1_R1_H2_R1

open OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H1_R1

def H1 : Prop := ∀ p : ℕ, 300 < p → p ≤ 325 → p < 970000000000000 → IsMirimanoffPrime p → p = 11 ∨ p = 1006003

def H2 : Prop := ∀ p : ℕ, 325 < p → p < 970000000000000 → IsMirimanoffPrime p → p = 11 ∨ p = 1006003

theorem H1_holds : H1 := by
  intro p hlo hhi
  interval_cases p <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H1_R1.H2 := by
  intro hA hB p hlo
  by_cases hle : p ≤ 325
  · exact hA p (by omega) hle
  · exact hB p (by omega)

end OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H1_R1_H2_R1
