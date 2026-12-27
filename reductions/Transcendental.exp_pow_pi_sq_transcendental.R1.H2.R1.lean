import OMAReductions.R_Transcendental_exp_pow_pi_sq_transcendental_R1

/-!
Split H2 at a = 0.
-/

namespace OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ a : ℝ, a ≤ 0 → 1 < a → IsIntegral ℚ a →
    ∀ z : ℂ, aeval z (minpoly ℚ a) = 0 →
    (∀ k : ℕ, 0 < k → z^k ≠ (a : ℂ)^k) → Real.log a ≠ Real.pi^2

def H2 : Prop :=
  ∀ a : ℝ, 0 < a → 1 < a → IsIntegral ℚ a →
    ∀ z : ℂ, aeval z (minpoly ℚ a) = 0 →
    (∀ k : ℕ, 0 < k → z^k ≠ (a : ℂ)^k) → Real.log a ≠ Real.pi^2

theorem main : H1 → H2 → OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1.H2 := by
  intro h1 h2 a
  rcases le_or_gt a 0 with hle | hgt
  · exact h1 a hle
  · exact h2 a hgt

end OMA.R_Transcendental_exp_pow_pi_sq_transcendental_R1_H2_R1
