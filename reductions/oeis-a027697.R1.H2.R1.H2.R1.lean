import OMAReductions.R_oeis_a027697_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a027697.R1.H2.R1 at x = 325; the finite range is checked by computation. -/

namespace OMA.R_oeis_a027697_R1_H2_R1_H2_R1

open OMA.R_oeis_a027697_R1_H2_R1
open Filter OMA.S_oeis_a027697

def H1 : Prop := ∀ x : ℕ, 300 < x → x ≤ 325 → x.Prime ∧ Even (s2 x) → Nat.count (fun p => p.Prime ∧ Even (s2 p)) x ≠ 1 → Nat.count (fun p => p.Prime ∧ Even (s2 p)) x < Nat.count (fun p => p.Prime ∧ Odd (s2 p)) x

def H2 : Prop := ∀ x : ℕ, 325 < x → x.Prime ∧ Even (s2 x) → Nat.count (fun p => p.Prime ∧ Even (s2 p)) x ≠ 1 → Nat.count (fun p => p.Prime ∧ Even (s2 p)) x < Nat.count (fun p => p.Prime ∧ Odd (s2 p)) x

theorem H1_holds : H1 := by
  intro x hlo hhi
  interval_cases x <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a027697_R1_H2_R1.H2 := by
  intro hA hB x hlo
  by_cases hle : x ≤ 325
  · exact hA x (by omega) hle
  · exact hB x (by omega)

end OMA.R_oeis_a027697_R1_H2_R1_H2_R1
