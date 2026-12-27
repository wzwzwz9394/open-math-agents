import OMAReductions.R_mse_470527_R1

/-!
# Reduction of mse-470527.R1.H1 to nearest-integer fractional distance `|q * π - round (q * π)|`

For any integer `p ≠ round (q * π)`, the triangle inequality with `|q * π - round (q * π)| ≤ 1 / 2`
yields `|q * π - p| ≥ 1 / 2`, so `|π - p / q| ≥ 1 / (2 * q) ≥ q ^ (-ν)` unconditionally whenever
`q ≥ 2` and `ν ≥ 2`. This eliminates the numerator variable `p` and leaves a single-variable
nearest-integer distance bound in `q`.
-/

namespace OMA.R_mse_470527_R1_H1_R1

/-- Unconditional Diophantine lower bound for all non-nearest numerators `p ≠ round (q * π)` when `ν ≥ 2` and `q ≥ 2`. -/
def H1 : Prop :=
  ∀ (ν : ℝ) (p : ℤ) (q : ℕ), 2 ≤ ν → 2 ≤ q → p ≠ round ((q : ℝ) * Real.pi) →
    (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|

/-- Nearest-integer Diophantine bound `q ^ (1 - ν) ≤ |q * π - round (q * π)|` for some `ν ∈ [2, 3)`. -/
def H2 : Prop :=
  ∃ ν : ℝ, 2 ≤ ν ∧ ν < 3 ∧ ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q →
    (q : ℝ) ^ (1 - ν) ≤ |(q : ℝ) * Real.pi - (round ((q : ℝ) * Real.pi) : ℝ)|

theorem main : H1 → H2 → OMA.R_mse_470527_R1.H1 := by
  intro hoff ⟨ν, hν2, hν3, Q, hQ2, hnear⟩
  refine ⟨ν, hν3, Q, fun p q hq => ?_⟩
  have hq2 : 2 ≤ q := hQ2.trans hq
  by_cases hp : p = round ((q : ℝ) * Real.pi)
  · subst hp
    have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    have h1 := hnear q hq
    have heq : |(q : ℝ) * Real.pi - (round ((q : ℝ) * Real.pi) : ℝ)| =
        (q : ℝ) * |Real.pi - (round ((q : ℝ) * Real.pi) : ℝ) / (q : ℝ)| := by
      calc
        |(q : ℝ) * Real.pi - (round ((q : ℝ) * Real.pi) : ℝ)|
            = |(q : ℝ) * (Real.pi - (round ((q : ℝ) * Real.pi) : ℝ) / (q : ℝ))| := by
              congr 1; field_simp [hqR.ne']
        _ = (q : ℝ) * |Real.pi - (round ((q : ℝ) * Real.pi) : ℝ) / (q : ℝ)| := by
              rw [abs_mul, abs_of_pos hqR]
    rw [heq] at h1
    have hpow : (q : ℝ) ^ (1 - ν) = (q : ℝ) * (q : ℝ) ^ (-ν) := by
      rw [show (1 : ℝ) - ν = 1 + (-ν) by ring, Real.rpow_add hqR, Real.rpow_one]
    rw [hpow] at h1
    exact le_of_mul_le_mul_left h1 hqR
  · exact hoff ν p q hν2 hq2 hp

end OMA.R_mse_470527_R1_H1_R1
