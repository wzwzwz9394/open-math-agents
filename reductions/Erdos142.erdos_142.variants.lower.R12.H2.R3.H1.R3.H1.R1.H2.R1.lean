import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3_H1_R1

/-!
Split H2 at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3_H1_R1_H2_R1

open Erdos142

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ¬ Nat.Prime k →
    Summable (fun m : ℕ ↦ (2 : ℝ) ^ (3 * m) *
      ((r k (2 ^ (2 ^ m + 1)) : ℝ) / 2 ^ (2 ^ m : ℕ)))

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ¬ Nat.Prime k →
    Summable (fun m : ℕ ↦ (2 : ℝ) ^ (3 * m) *
      ((r k (2 ^ (2 ^ m + 1)) : ℝ) / 2 ^ (2 ^ m : ℕ)))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3_H1_R1.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 304
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3_H1_R1_H2_R1
