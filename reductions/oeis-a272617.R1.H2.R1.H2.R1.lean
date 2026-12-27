import OMAReductions.R_oeis_a272617_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a272617.R1.H2.R1 at n = 1024; the finite range is checked by computation. -/

namespace OMA.R_oeis_a272617_R1_H2_R1_H2_R1

open OMA.R_oeis_a272617_R1_H2_R1
open OMA.S_oeis_a272617
open OMA.S_oeis_a272617
open ConcatPalindromeModEleven

def H1 : Prop := ∀ n : ℕ, 999 < n → n ≤ 1024 → n % 6 = 1 → n % 5 ≠ 0 → Odd (Nat.digits 10 n).length → ¬ 11 ∣ ((Nat.digits 10 n).length - 1) → ¬ (a n).Prime

def H2 : Prop := ∀ n : ℕ, 1024 < n → n % 6 = 1 → n % 5 ≠ 0 → Odd (Nat.digits 10 n).length → ¬ 11 ∣ ((Nat.digits 10 n).length - 1) → ¬ (a n).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a272617_R1_H2_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 1024
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_oeis_a272617_R1_H2_R1_H2_R1
