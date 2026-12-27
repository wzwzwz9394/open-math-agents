import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R2

/-!
Split H2 at η = 0.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H2_R1

open Complex MeasureTheory FourierTransform SchwartzMap
open scoped ContDiff ComplexConjugate
open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform LSeries SchwartzMap
open scoped Topology ArithmeticFunction.vonMangoldt
open Filter

def H1 : Prop :=
  ∀ η : ℝ, η ≤ 0 → (1 : ℝ) / 2 < η → η < (21 : ℝ) / 40 → ∀ᶠ n : ℕ in Filter.atTop,
    (n : ℝ) ^ η / 2 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ η)

def H2 : Prop :=
  ∀ η : ℝ, 0 < η → (1 : ℝ) / 2 < η → η < (21 : ℝ) / 40 → ∀ᶠ n : ℕ in Filter.atTop,
    (n : ℝ) ^ η / 2 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ η)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R2.H2 := by
  intro h1 h2 η
  rcases le_or_gt η 0 with hle | hgt
  · exact h1 η hle
  · exact h2 η hgt

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H2_R1
