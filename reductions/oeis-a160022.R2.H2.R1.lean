import OMAReductions.R_oeis_a160022_R2

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_oeis_a160022_R2_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧
    -ε * (t : ℝ) ^ 10 ≤ Real.log t *
      ∑ p ∈ (Icc (6 * t ^ 10) (7 * t ^ 10)).filter (fun p => Nat.Prime p ∧ p % 7 = 3),
        ∑ x ∈ (Nat.divisorsAntidiagonal (p ^ 4 + 706)).filter (fun x => t ^ 2 < x.1),
          (μ x.1 : ℝ) * Real.log x.2

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧
    -ε * (t : ℝ) ^ 10 ≤ Real.log t *
      ∑ p ∈ (Icc (6 * t ^ 10) (7 * t ^ 10)).filter (fun p => Nat.Prime p ∧ p % 7 = 3),
        ∑ x ∈ (Nat.divisorsAntidiagonal (p ^ 4 + 706)).filter (fun x => t ^ 2 < x.1),
          (μ x.1 : ℝ) * Real.log x.2

theorem main : H1 → H2 → OMA.R_oeis_a160022_R2.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a160022_R2_H2_R1
