import OMAReductions.R_Erdos769_erdos_769_variants_growth_rate_R2

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_Erdos769_erdos_769_variants_growth_rate_R2_H1_R1

open Finset
open Filter Erdos769
open scoped Topology

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ᶠ n : ℕ in atTop, Odd n →
    ∃ B : ℕ, 2 ≤ B ∧
      (Finset.Icc 2 B).gcd (fun a : ℕ => a ^ n - 1) = 1 ∧
      Real.log (((B + 1) * (2 ^ n - 1) * B ^ n + 1 : ℕ) : ℝ) /
        (n * Real.log n) ≤ ε

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ᶠ n : ℕ in atTop, Odd n →
    ∃ B : ℕ, 2 ≤ B ∧
      (Finset.Icc 2 B).gcd (fun a : ℕ => a ^ n - 1) = 1 ∧
      Real.log (((B + 1) * (2 ^ n - 1) * B ^ n + 1 : ℕ) : ℝ) /
        (n * Real.log n) ≤ ε

theorem main : H1 → H2 → OMA.R_Erdos769_erdos_769_variants_growth_rate_R2.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos769_erdos_769_variants_growth_rate_R2_H1_R1
