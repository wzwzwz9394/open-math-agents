import OMAReductions.R_Erdos406_erdos_406_variants_one_two_R2
import Mathlib

/-! Threshold split of H2 of Erdos406.erdos_406.variants.one_two.R2 at k = 40; the finite range is checked by computation. -/

namespace OMA.R_Erdos406_erdos_406_variants_one_two_R2_H2_R1

open OMA.R_Erdos406_erdos_406_variants_one_two_R2

def H1 : Prop := ∀ k : ℕ, 15 < k → k ≤ 40 → k % 18 ∈ [4, 8, 9, 10, 11, 14, 15, 17] → 0 ∈ Nat.digits 3 (2 ^ k)

def H2 : Prop := ∀ k : ℕ, 40 < k → k % 18 ∈ [4, 8, 9, 10, 11, 14, 15, 17] → 0 ∈ Nat.digits 3 (2 ^ k)

theorem H1_holds : H1 := by
  intro k hlo hhi
  interval_cases k <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_Erdos406_erdos_406_variants_one_two_R2.H2 := by
  intro hA hB k hlo
  by_cases hle : k ≤ 40
  · exact hA k (by omega) hle
  · exact hB k (by omega)

end OMA.R_Erdos406_erdos_406_variants_one_two_R2_H2_R1
