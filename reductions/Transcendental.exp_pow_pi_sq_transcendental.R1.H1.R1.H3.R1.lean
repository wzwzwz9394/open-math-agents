import OMAReductions.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H1_R1

/-!
Split H3 at k = 300.
-/

namespace OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 300 → ∀ (q : ℚ), 3 ≤ k → 1 < q → (k : ℝ) * Real.pi ^ 2 ≠ Real.log (q : ℝ)

def H2 : Prop :=
  ∀ (k : ℕ), 300 < k → ∀ (q : ℚ), 3 ≤ k → 1 < q → (k : ℝ) * Real.pi ^ 2 ≠ Real.log (q : ℝ)

theorem main : H1 → H2 → OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H1_R1.H3 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H1_R1_H3_R1
