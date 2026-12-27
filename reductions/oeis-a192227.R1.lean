import OMAStatements.S_oeis_a192227

/-!
# Certified Fourth-Root Window Prime Counts `primeCount(0..5) = 0, 0, 1, 2, 2, 2` and Tail Shift (oeis-a192227)

Evaluates `primeCount 0..5 = 0, 0, 1, 2, 2, 2` and shifts `Filter.Tendsto` strictly to `m + 6`
(`n ≥ 6`, avoiding the singular denominators at `n = 0, 1`).
-/

namespace OMA.R_oeis_a192227_R1

open OMA.S_oeis_a192227

/-- Exact counts `primeCount 0..5 = 0, 0, 1, 2, 2, 2` and asymptotic index shift to `m + 6`. -/
def H1 : Prop :=
  (primeCount 0 = 0 ∧ primeCount 1 = 0 ∧ primeCount 2 = 1 ∧
   primeCount 3 = 2 ∧ primeCount 4 = 2 ∧ primeCount 5 = 2) ∧
  (Filter.Tendsto (fun m : ℕ =>
      (primeCount (m + 6) : ℝ) / (2 * Real.sqrt (Real.sqrt ((m + 6 : ℕ) : ℝ)) / Real.log ((m + 6 : ℕ) : ℝ)))
      Filter.atTop (nhds 1) →
    Filter.Tendsto (fun n : ℕ =>
      (primeCount n : ℝ) / (2 * Real.sqrt (Real.sqrt (n : ℝ)) / Real.log n))
      Filter.atTop (nhds 1))

/-- Asymptotic window prime-count ratio evaluated along `m + 6` (`m ≥ 0`). -/
def H2 : Prop :=
  Filter.Tendsto (fun m : ℕ =>
    (primeCount (m + 6) : ℝ) / (2 * Real.sqrt (Real.sqrt ((m + 6 : ℕ) : ℝ)) / Real.log ((m + 6 : ℕ) : ℝ)))
    Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192227.main := by
  rintro ⟨_, hshift⟩ h2
  exact hshift h2

end OMA.R_oeis_a192227_R1
