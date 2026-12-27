import OMAReductions.R_oeis_a110074_R1_H1_R1_H1_R1
import Mathlib

/-! Threshold split of H2 of oeis-a110074.R1.H1.R1.H1.R1 at v = 326; the finite range is checked by computation. -/

namespace OMA.R_oeis_a110074_R1_H1_R1_H1_R1_H2_R1

open OMA.R_oeis_a110074_R1_H1_R1_H1_R1

def H1 : Prop := ∀ v : ℕ, 301 < v → v ≤ 326 → Nat.Coprime 6 v → Squarefree v → ¬ v.Prime → v % 16 = 1 → 2 * v.totient + 1 = v → ¬ (6 * v + 1).Prime

def H2 : Prop := ∀ v : ℕ, 326 < v → Nat.Coprime 6 v → Squarefree v → ¬ v.Prime → v % 16 = 1 → 2 * v.totient + 1 = v → ¬ (6 * v + 1).Prime

theorem H1_holds : H1 := by
  intro v hlo hhi
  interval_cases v <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a110074_R1_H1_R1_H1_R1.H2 := by
  intro hA hB v hlo
  by_cases hle : v ≤ 326
  · exact hA v (by omega) hle
  · exact hB v (by omega)

end OMA.R_oeis_a110074_R1_H1_R1_H1_R1_H2_R1
