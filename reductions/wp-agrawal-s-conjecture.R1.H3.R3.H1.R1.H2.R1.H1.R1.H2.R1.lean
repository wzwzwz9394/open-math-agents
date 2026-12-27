import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R3_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split of H2 of wp-agrawal-s-conjecture.R1.H3.R3.H1.R1.H2.R1.H1.R1 at q = 325; the finite range is checked by computation. -/

namespace OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H1_R1_H2_R1_H1_R1_H2_R1

open OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H1_R1_H2_R1_H1_R1
open Polynomial

def H1 : Prop := ∀ q : ℕ, 300 < q → q ≤ 325 → q.Prime → (q % 5 = 1 ∨ q % 5 = 4) → Nat.fib (q - 1) + Nat.fib (q + 1) ≡ 1 [MOD q ^ 2] → ¬ 5 ^ (q - 1) ≡ 1 [MOD q ^ 2]

def H2 : Prop := ∀ q : ℕ, 325 < q → q.Prime → (q % 5 = 1 ∨ q % 5 = 4) → Nat.fib (q - 1) + Nat.fib (q + 1) ≡ 1 [MOD q ^ 2] → ¬ 5 ^ (q - 1) ≡ 1 [MOD q ^ 2]

theorem H1_holds : H1 := by
  intro q hlo hhi
  interval_cases q <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H1_R1_H2_R1_H1_R1.H2 := by
  intro hA hB q hlo
  by_cases hle : q ≤ 325
  · exact hA q (by omega) hle
  · exact hB q (by omega)

end OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H1_R1_H2_R1_H1_R1_H2_R1
