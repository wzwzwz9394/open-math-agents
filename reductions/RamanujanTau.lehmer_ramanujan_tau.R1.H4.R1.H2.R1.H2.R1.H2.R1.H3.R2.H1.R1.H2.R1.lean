import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1
import Mathlib

/-! Threshold split of H2 of RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1.H2.R1.H2.R1.H3.R2.H1.R1 at p = 325; the finite range is checked by computation. -/

namespace OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H2_R1

open OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1
open RamanujanTau

def H1 : Prop := ∀ p : ℕ, 300 < p → p ≤ 325 → p.Prime → 3316799 ≤ p → p % 331680 = 331679 → τ p = 0 → 1213229187071999 ≤ p ∧ p % 3094972416000 = 3094972415999 ∧ (p % 49 = 19 ∨ p % 49 = 31 ∨ p % 49 = 48) ∧ (p % 23)^11 % 23 = 22

def H2 : Prop := ∀ p : ℕ, 325 < p → p.Prime → 3316799 ≤ p → p % 331680 = 331679 → τ p = 0 → 1213229187071999 ≤ p ∧ p % 3094972416000 = 3094972415999 ∧ (p % 49 = 19 ∨ p % 49 = 31 ∨ p % 49 = 48) ∧ (p % 23)^11 % 23 = 22

theorem H1_holds : H1 := by
  intro p hlo hhi
  intros
  omega

theorem main : H1 → H2 → OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1.H2 := by
  intro hA hB p hlo
  by_cases hle : p ≤ 325
  · exact hA p (by omega) hle
  · exact hB p (by omega)

end OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H2_R1
