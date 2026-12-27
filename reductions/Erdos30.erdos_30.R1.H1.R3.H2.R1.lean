import OMAReductions.R_Erdos30_erdos_30_R1_H1_R3

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H1_R3_H2_R1

open Complex MeasureTheory FourierTransform SchwartzMap
open scoped ContDiff ComplexConjugate
open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform LSeries SchwartzMap
open scoped Topology ArithmeticFunction.vonMangoldt
open Filter

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → (1 : ℝ) / 2 < ε → ε < (21 : ℝ) / 40 → ∀ᶠ n : ℕ in Filter.atTop,
    (n : ℝ) ^ ε / 2 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ ε)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → (1 : ℝ) / 2 < ε → ε < (21 : ℝ) / 40 → ∀ᶠ n : ℕ in Filter.atTop,
    (n : ℝ) ^ ε / 2 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H1_R3.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos30_erdos_30_R1_H1_R3_H2_R1
