import OMAReductions.R_Kurepa_kurepa_conjecture_variants_prime_R2_H2_R1
import Mathlib

/-! Threshold split of H2 of Kurepa.kurepa_conjecture.variants.prime.R2.H2.R1 at p = 11025; the finite range is checked by computation. -/

namespace OMA.R_Kurepa_kurepa_conjecture_variants_prime_R2_H2_R1_H2_R1

open OMA.R_Kurepa_kurepa_conjecture_variants_prime_R2_H2_R1

def H1 : Prop := ∀ p : ℕ, 11000 < p → p ≤ 11025 → p.Prime → Kurepa.left_factorial p % p ≠ 0

def H2 : Prop := ∀ p : ℕ, 11025 < p → p.Prime → Kurepa.left_factorial p % p ≠ 0

theorem H1_holds : H1 := by
  intro p hlo hhi
  interval_cases p <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_variants_prime_R2_H2_R1.H2 := by
  intro hA hB p hlo
  by_cases hle : p ≤ 11025
  · exact hA p (by omega) hle
  · exact hB p (by omega)

end OMA.R_Kurepa_kurepa_conjecture_variants_prime_R2_H2_R1_H2_R1
