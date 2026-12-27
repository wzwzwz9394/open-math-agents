import OMAReductions.R_mse_922134_R1

/-!
# Reduction of mse-922134.R1.H1 to the unshifted inverse Riemann-von Mangoldt scale `n / log n`

Every sequence satisfying `IsZetaZeroOrdinates γ` is strictly positive at every index, and the
unshifted scale `n / log n` is asymptotically equivalent to `(n + 2) / log (n + 2)` as `n → ∞`.
-/

namespace OMA.R_mse_922134_R1_H1_R1

open Filter Topology

/-- Positivity of every zeta-zero ordinate and asymptotic equivalence of `n / log n` with `(n + 2) / log (n + 2)`. -/
def H1 : Prop :=
  (∀ γ : ℕ → ℝ, OMA.S_mse_922134.IsZetaZeroOrdinates γ → ∀ n : ℕ, 0 < γ n) ∧
    Tendsto (fun n : ℕ => ((n : ℝ) / Real.log (n : ℝ)) /
      (((n : ℝ) + 2) / Real.log ((n : ℝ) + 2))) atTop (𝓝 1)

/-- Inverse Riemann-von Mangoldt asymptotic on the unshifted `n / log n` scale for positive ordinates. -/
def H2 : Prop :=
  ∀ γ : ℕ → ℝ, OMA.S_mse_922134.IsZetaZeroOrdinates γ → (∀ n : ℕ, 0 < γ n) →
    Tendsto (fun n : ℕ => γ n / (2 * Real.pi * ((n : ℝ) / Real.log (n : ℝ)))) atTop (𝓝 1)

theorem main : H1 → H2 → OMA.R_mse_922134_R1.H1 := by
  rintro ⟨hpos, hratio⟩ hmain γ hγ
  have h1 := (hmain γ hγ (hpos γ hγ)).mul hratio
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp [hpi, hlog.ne', hlog2.ne', (show (n : ℝ) ≠ 0 by linarith),
    (show (n : ℝ) + 2 ≠ 0 by linarith)]

end OMA.R_mse_922134_R1_H1_R1
