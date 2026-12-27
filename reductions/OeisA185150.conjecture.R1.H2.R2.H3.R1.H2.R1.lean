import OMAReductions.R_OeisA185150_conjecture_R1_H2_R2_H3_R1
import Mathlib

/-! Threshold split of H2 of OeisA185150.conjecture.R1.H2.R2.H3.R1 at n = 325; the finite range is checked by computation. -/

namespace OMA.R_OeisA185150_conjecture_R1_H2_R2_H3_R1_H2_R1

open OMA.R_OeisA185150_conjecture_R1_H2_R2_H3_R1
open Finset

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 325 → 10 ^ 9 + 100 < n → 20 * (∑ p ∈ n.primesLE.filter (fun p => (n+1)^2 ≤ p^3), (Nat.primeCounting ((n^2 + 2*n) / p) - Nat.primeCounting (n^2 / p))) ≤ 21 * (n / n.log2)

def H2 : Prop := ∀ n : ℕ, 325 < n → 10 ^ 9 + 100 < n → 20 * (∑ p ∈ n.primesLE.filter (fun p => (n+1)^2 ≤ p^3), (Nat.primeCounting ((n^2 + 2*n) / p) - Nat.primeCounting (n^2 / p))) ≤ 21 * (n / n.log2)

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_OeisA185150_conjecture_R1_H2_R2_H3_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 325
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_OeisA185150_conjecture_R1_H2_R2_H3_R1_H2_R1
