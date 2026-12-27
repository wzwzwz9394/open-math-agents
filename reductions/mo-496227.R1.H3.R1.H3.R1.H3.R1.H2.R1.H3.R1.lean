import OMAReductions.R_mo_496227_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-! Split the finite Fourier prefix certificate: Hecke existence of a normalized
eigenform, a finite weight range where every normalized eigenform has a certificate,
and the large weight core. Numerical probe: every eigenform of weight 42 to 110 has
true moment ratio at most 0.65, so the finite range is a computation. -/

-- Credit: @bigdegenenergy

open MatrixGroups MeasureTheory Set OMA.S_mo_496227

namespace OMA.R_mo_496227_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1

/-- Hecke theory: the cusp space has a normalized eigenform. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) → k % 4 = 2 →
    ∃ f : LevelOneCuspForm k, IsNormalizedHeckeEigenform f

/-- Finite weight range: every normalized eigenform of weight at most 110 has a
finite prefix certificate. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) → k % 4 = 2 →
    k ≤ 110 → ∀ f : LevelOneCuspForm k, IsNormalizedHeckeEigenform f →
      ∃ N m : ℕ,
        let coefficient (n : ℕ) : ℝ := (fourierCoefficient f (n + 1)).re
        let mode (n : ℕ) (t : ℝ) : ℝ := Real.exp (-2 * Real.pi * (n + 1 : ℕ) * t)
        let kernel (t : ℝ) (j : ℕ) : ℝ :=
          |Real.log t| ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)
        let P (t : ℝ) : ℝ :=
          t ^ ((k : ℝ) / 2 - 1) * ∑ n ∈ Finset.range N, coefficient n * mode n t
        let A : ℝ := ∑ n ∈ Finset.range N, |coefficient n| * mode n 1
        let E : ℝ := (∑' n : ℕ, |coefficient n| * mode n (1 / 2)) *
          Real.exp (-Real.pi * (N + 1 : ℕ))
        let W : ℝ := ∫ t in Ioi (1 : ℝ), (t ^ ((k : ℝ) / 2 - 1) *
          Real.exp (-2 * Real.pi * (t - 1))) * Real.cosh (2 * |Real.log t|)
        let moment (j : ℕ) : ℝ := ∫ t in Ioi (1 : ℝ), P t * kernel t j
        let ends : ℝ := moment 0 + ∫ t in Ioi (1 : ℝ), P t * Real.sinh |Real.log t|
        (∑ j ∈ Finset.range m, |moment (j + 1)|) +
          ((1 / 4 : ℝ) ^ (m + 1) * (A + E) + 3 * E) * W < |ends|

/-- Large weight core: above weight 110 one normalized eigenform has a finite
prefix certificate. -/
def H3 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) → k % 4 = 2 →
    110 < k → ∃ (f : LevelOneCuspForm k) (N m : ℕ), IsNormalizedHeckeEigenform f ∧
        let coefficient (n : ℕ) : ℝ := (fourierCoefficient f (n + 1)).re
        let mode (n : ℕ) (t : ℝ) : ℝ := Real.exp (-2 * Real.pi * (n + 1 : ℕ) * t)
        let kernel (t : ℝ) (j : ℕ) : ℝ :=
          |Real.log t| ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)
        let P (t : ℝ) : ℝ :=
          t ^ ((k : ℝ) / 2 - 1) * ∑ n ∈ Finset.range N, coefficient n * mode n t
        let A : ℝ := ∑ n ∈ Finset.range N, |coefficient n| * mode n 1
        let E : ℝ := (∑' n : ℕ, |coefficient n| * mode n (1 / 2)) *
          Real.exp (-Real.pi * (N + 1 : ℕ))
        let W : ℝ := ∫ t in Ioi (1 : ℝ), (t ^ ((k : ℝ) / 2 - 1) *
          Real.exp (-2 * Real.pi * (t - 1))) * Real.cosh (2 * |Real.log t|)
        let moment (j : ℕ) : ℝ := ∫ t in Ioi (1 : ℝ), P t * kernel t j
        let ends : ℝ := moment 0 + ∫ t in Ioi (1 : ℝ), P t * Real.sinh |Real.log t|
        (∑ j ∈ Finset.range m, |moment (j + 1)|) +
          ((1 / 4 : ℝ) ^ (m + 1) * (A + E) + 3 * E) * W < |ends|

theorem main : H1 → H2 → H3 → OMA.R_mo_496227_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 k hk hd hk4
  by_cases hs : k ≤ 110
  · obtain ⟨f, hf⟩ := h1 k hk hd hk4
    obtain ⟨N, m, hc⟩ := h2 k hk hd hk4 hs f hf
    exact ⟨f, N, m, hf, hc⟩
  · obtain ⟨f, N, m, hf, hc⟩ := h3 k hk hd hk4 (by omega)
    exact ⟨f, N, m, hf, hc⟩

end OMA.R_mo_496227_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
