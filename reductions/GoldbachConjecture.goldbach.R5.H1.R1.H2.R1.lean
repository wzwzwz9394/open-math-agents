import OMAReductions.R_GoldbachConjecture_goldbach_R5_H1_R1
import Mathlib

/-! Threshold split of H2 of GoldbachConjecture.goldbach.R5.H1.R1 at N = 48; the finite range is checked by computation. -/

namespace OMA.R_GoldbachConjecture_goldbach_R5_H1_R1_H2_R1

open OMA.R_GoldbachConjecture_goldbach_R5_H1_R1
open Finset

def H1 : Prop := ∀ N : ℕ, 23 < N → N ≤ 48 → 4 ∣ N → N.totient * (Nat.log 2 N)^2 * (((Nat.primesLE N) ×ˢ (Nat.primesLE N)).filter fun z => z.1 ≤ z.2 ∧ N^2 ≤ z.1^5 ∧ (N-z.1*z.2).Prime).card ≤ N^2

def H2 : Prop := ∀ N : ℕ, 48 < N → 4 ∣ N → N.totient * (Nat.log 2 N)^2 * (((Nat.primesLE N) ×ˢ (Nat.primesLE N)).filter fun z => z.1 ≤ z.2 ∧ N^2 ≤ z.1^5 ∧ (N-z.1*z.2).Prime).card ≤ N^2

theorem H1_holds : H1 := by
  intro N hlo hhi
  interval_cases N <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R5_H1_R1.H2 := by
  intro hA hB N hlo
  by_cases hle : N ≤ 48
  · exact hA N (by omega) hle
  · exact hB N (by omega)

end OMA.R_GoldbachConjecture_goldbach_R5_H1_R1_H2_R1
