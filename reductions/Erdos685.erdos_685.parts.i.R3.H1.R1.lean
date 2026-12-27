import OMAReductions.R_Erdos685_erdos_685_parts_i_R3

/-!
Split H1 at ε = 1.
-/

namespace OMA.R_Erdos685_erdos_685_parts_i_R3_H1_R1

open Filter
open scoped ArithmeticFunction.omega
open Filter
open MeasureTheory
open scoped Nat.Prime

def H1 : Prop :=
  ∀ ε > (0 : ℝ), ε ≤ 1 → ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      (((n.choose k).primeFactors.filter (fun p => k < p)).card : ℝ) ≤
        (1 + δ) * ((k : ℝ) * Erdos685.primeRecipSum k n)

def H2 : Prop :=
  ∀ ε > (0 : ℝ), 1 < ε → ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      (((n.choose k).primeFactors.filter (fun p => k < p)).card : ℝ) ≤
        (1 + δ) * ((k : ℝ) * Erdos685.primeRecipSum k n)

theorem main : H1 → H2 → OMA.R_Erdos685_erdos_685_parts_i_R3.H1 := by
  intro h1 h2 ε hpos
  rcases le_or_gt ε 1 with hle | hgt
  · exact h1 ε hpos hle
  · exact h2 ε hpos hgt

end OMA.R_Erdos685_erdos_685_parts_i_R3_H1_R1
