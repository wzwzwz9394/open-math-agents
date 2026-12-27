import OMAReductions.R_theta_sum_odd_part_positive_for_every_modulus_R1
import Mathlib

/-! Threshold split of H2 of theta-sum-odd-part-positive-for-every-modulus.R1 at n = 28; the finite range is checked by computation. -/

namespace OMA.R_theta_sum_odd_part_positive_for_every_modulus_R1_H2_R1

open OMA.R_theta_sum_odd_part_positive_for_every_modulus_R1
open OMA.S_theta_sum_odd_part_positive_for_every_modulus
open Finset
open OMA.S_theta_sum_odd_part_positive_for_every_modulus

def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 28 → ¬ n.Prime → 0 < ∑ h ∈ (Ico 1 n).filter (fun h => Nat.Coprime h n ∧ Odd (h + n)), S h n

def H2 : Prop := ∀ n : ℕ, 28 < n → ¬ n.Prime → 0 < ∑ h ∈ (Ico 1 n).filter (fun h => Nat.Coprime h n ∧ Odd (h + n)), S h n

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_theta_sum_odd_part_positive_for_every_modulus_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 28
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_theta_sum_odd_part_positive_for_every_modulus_R1_H2_R1
