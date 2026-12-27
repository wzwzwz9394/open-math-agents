import OMAReductions.R_oeis_a194362_R1

namespace OMA.R_oeis_a194362_R1_H1_R1

/-- Base interval `n = 1` for `c = log 1151 / log 95 > 1`, witnessed by `p = 2 ∈ [1^c, 2^c]`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 1 → ∃ p : ℕ, p.Prime ∧
    (n : ℝ) ^ (Real.log 1151 / Real.log 95) ≤ (p : ℝ) ∧
    (p : ℝ) ≤ ((n : ℝ) + 1) ^ (Real.log 1151 / Real.log 95)

/-- Remaining intervals `2 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ p : ℕ, p.Prime ∧
    (n : ℝ) ^ (Real.log 1151 / Real.log 95) ≤ (p : ℝ) ∧
    (p : ℝ) ≤ ((n : ℝ) + 1) ^ (Real.log 1151 / Real.log 95)

theorem main : H1 → H2 → OMA.R_oeis_a194362_R1.H1 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 1
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a194362_R1_H1_R1
