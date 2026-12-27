import OMAReductions.R_oeis_a282410_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a282410.R1.H2.R1.H2.R1 at p = 325; the finite range is checked by computation. -/

namespace OMA.R_oeis_a282410_R1_H2_R1_H2_R1_H2_R1

open OMA.R_oeis_a282410_R1_H2_R1_H2_R1

def H1 : Prop := ∀ p : ℕ, 300 < p → p ≤ 325 → p.Prime → 1000 < p → p % 4 = 3 → Nat.choose (2 * p - 1) (p - 1) % p ^ 5 ≠ 1

def H2 : Prop := ∀ p : ℕ, 325 < p → p.Prime → 1000 < p → p % 4 = 3 → Nat.choose (2 * p - 1) (p - 1) % p ^ 5 ≠ 1

theorem H1_holds : H1 := by
  intro p hlo hhi
  intros
  omega

theorem main : H1 → H2 → OMA.R_oeis_a282410_R1_H2_R1_H2_R1.H2 := by
  intro hA hB p hlo
  by_cases hle : p ≤ 325
  · exact hA p (by omega) hle
  · exact hB p (by omega)

end OMA.R_oeis_a282410_R1_H2_R1_H2_R1_H2_R1
