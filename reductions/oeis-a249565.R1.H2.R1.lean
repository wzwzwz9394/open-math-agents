import OMAReductions.R_oeis_a249565_R1

/-!
Split H2 at μ = 0.
-/

namespace OMA.R_oeis_a249565_R1_H2_R1

open OMA.S_oeis_a249565

def H1 : Prop :=
  ∀ μ : ℝ, μ ≤ 0 → 0 < μ →
    Filter.Tendsto (fun n : ℕ => Real.rpow (a n : ℝ) (1 / (n : ℝ))) Filter.atTop (nhds μ) →
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (μ ^ n * Real.rpow (n : ℝ) (11 / 32)))
        Filter.atTop (nhds c)

def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → 0 < μ →
    Filter.Tendsto (fun n : ℕ => Real.rpow (a n : ℝ) (1 / (n : ℝ))) Filter.atTop (nhds μ) →
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (μ ^ n * Real.rpow (n : ℝ) (11 / 32)))
        Filter.atTop (nhds c)

theorem main : H1 → H2 → OMA.R_oeis_a249565_R1.H2 := by
  intro h1 h2 μ
  rcases le_or_gt μ 0 with hle | hgt
  · exact h1 μ hle
  · exact h2 μ hgt

end OMA.R_oeis_a249565_R1_H2_R1
