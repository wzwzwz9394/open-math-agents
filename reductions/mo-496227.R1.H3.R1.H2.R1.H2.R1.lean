import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MatrixGroups OMA.S_mo_496227 MeasureTheory Set Finset Polynomial

namespace OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1

/-- The constant coefficient dominates the sum of the negative nonconstant coefficients. -/
def H1 : Prop :=
  ∀ (m : ℕ) (M : ℕ → ℝ) (A : ℝ),
    A + (∑ j ∈ range m, max (-M (j + 1)) 0) < M 0 →
    ∃ b : Fin (m + 1) → ℝ, (∀ i, 0 < b i) ∧
      (∑ j ∈ range (m + 1), C (M j) * X ^ j) - C A =
        ∑ i : Fin (m + 1), C (b i) * X ^ (i : ℕ) * (1 - X) ^ (m - (i : ℕ))

/-- At some truncation, the central moment exceeds the negative moments and the error bound. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) → k % 4 = 0 →
    ∃ (f : LevelOneCuspForm k) (c : ℝ) (m : ℕ), IsNormalizedHeckeEigenform f ∧
      let D (t : ℝ) := c * (t ^ ((k : ℝ) / 2 - 1) *
        (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re)
      let M (j : ℕ) := ∫ t in Ioi (0 : ℝ), D t *
        ((|Real.log t| / 2) ^ (2 * j) / ((2 * j).factorial : ℝ))
      let A := (1 / 4 : ℝ) ^ (m + 1) * ∫ t in Ioi (0 : ℝ), |D t| * Real.cosh |Real.log t|
      A + (∑ j ∈ range m, max (-M (j + 1)) 0) < M 0

theorem main : H1 → H2 → OMA.R_mo_496227_R1_H3_R1_H2_R1.H2 := by
  intro hBasis hMargin k hk hd hk4
  obtain ⟨f, c, m, hf, hp⟩ := hMargin k hk hd hk4
  let D (t : ℝ) := c * (t ^ ((k : ℝ) / 2 - 1) *
    (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re)
  let M (j : ℕ) := ∫ t in Ioi (0 : ℝ), D t *
    ((|Real.log t| / 2) ^ (2 * j) / ((2 * j).factorial : ℝ))
  let A := (1 / 4 : ℝ) ^ (m + 1) * ∫ t in Ioi (0 : ℝ), |D t| * Real.cosh |Real.log t|
  obtain ⟨b, hb, heq⟩ := hBasis m M A hp
  exact ⟨f, c, m + 1, m, b, hf, hb, heq⟩

end OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1
