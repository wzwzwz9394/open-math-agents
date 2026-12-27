import OMAReductions.R_Erdos685_erdos_685_parts_i_R3_H2_R1

/-!
Split H2 at ε = 1.
-/

namespace OMA.R_Erdos685_erdos_685_parts_i_R3_H2_R1_H2_R1

open Filter Finset Real
open ArithmeticFunction hiding log
open OMA.R_Erdos685_erdos_685_parts_i_R3 in

def H1 : Prop :=
  ∀ ε > (0 : ℝ), ε ≤ 1 → ∀ τ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → k ^ 4 < n →
      ((((Ioo k n).filter Nat.Prime).filter (fun p => n % (p ^ 2) < k)).card : ℝ)
        ≤ τ * k

def H2 : Prop :=
  ∀ ε > (0 : ℝ), 1 < ε → ∀ τ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → k ^ 4 < n →
      ((((Ioo k n).filter Nat.Prime).filter (fun p => n % (p ^ 2) < k)).card : ℝ)
        ≤ τ * k

theorem main : H1 → H2 → OMA.R_Erdos685_erdos_685_parts_i_R3_H2_R1.H2 := by
  intro h1 h2 ε hpos
  rcases le_or_gt ε 1 with hle | hgt
  · exact h1 ε hpos hle
  · exact h2 ε hpos hgt

end OMA.R_Erdos685_erdos_685_parts_i_R3_H2_R1_H2_R1
