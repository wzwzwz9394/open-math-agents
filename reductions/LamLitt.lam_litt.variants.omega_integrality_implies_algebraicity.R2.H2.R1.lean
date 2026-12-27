import OMAReductions.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R2_H2_R1

open LamLitt (IsCoeffIntegralAdjointInvNat IsSolutionOfAlgebraicODE omegaIntegral omegaSuperlinear)

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (f : PowerSeries ℚ) (g : MvRatFunc (Fin (n + 1)) ℚ),
    IsSolutionOfAlgebraicODE n f g →
    ∀ ω : Nat.Primes → ℤ, omegaSuperlinear ω →
      omegaIntegral ω (fun j => PowerSeries.coeff j f) →
      ∃ (d : ℕ) (y : Fin d → PowerSeries ℚ) (P : Fin d → MvPolynomial (Fin d) ℚ)
        (i : Fin d) (η : Nat.Primes → ℤ),
        y i = f ∧
        (∀ j : Fin d, PowerSeries.derivative ℚ (y j) = MvPolynomial.aeval y (P j)) ∧
        omegaSuperlinear η ∧
        ∀ j : Fin d, omegaIntegral η (fun k => PowerSeries.coeff k (y j))

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (f : PowerSeries ℚ) (g : MvRatFunc (Fin (n + 1)) ℚ),
    IsSolutionOfAlgebraicODE n f g →
    ∀ ω : Nat.Primes → ℤ, omegaSuperlinear ω →
      omegaIntegral ω (fun j => PowerSeries.coeff j f) →
      ∃ (d : ℕ) (y : Fin d → PowerSeries ℚ) (P : Fin d → MvPolynomial (Fin d) ℚ)
        (i : Fin d) (η : Nat.Primes → ℤ),
        y i = f ∧
        (∀ j : Fin d, PowerSeries.derivative ℚ (y j) = MvPolynomial.aeval y (P j)) ∧
        omegaSuperlinear η ∧
        ∀ j : Fin d, omegaIntegral η (fun k => PowerSeries.coeff k (y j))

theorem main : H1 → H2 → OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R2.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R2_H2_R1
