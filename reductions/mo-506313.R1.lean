import OMAStatements.S_mo_506313

/-!
# Degree-Zero and Endpoint Identities `L_0^{(2)}(t) = 1`, `L_n^{(2)}(0) = (n + 1)(n + 2)/2` for mo-506313

Evaluates `laguerreTwo 0 t = 1` for all `t : ℝ` and `laguerreTwo n 0 = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2`
at the lower integration boundary `x = 1` (`Real.log 1 = 0`).
-/

namespace OMA.R_mo_506313_R1

open Filter MeasureTheory OMA.S_mo_506313
open scoped Topology

/-- Closed forms `laguerreTwo 0 t = 1` and `laguerreTwo n 0 = (n + 1)(n + 2) / 2`. -/
def H1 : Prop :=
  (∀ t : ℝ, laguerreTwo 0 t = 1) ∧
  ∀ n : ℕ, laguerreTwo n 0 = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2

/-- Convergence and `-1` asymptotic slope of the Laguerre–Chebyshev improper integrals. -/
def H2 : Prop :=
  (∀ t : ℝ, laguerreTwo 0 t = 1) →
  (∀ n : ℕ, laguerreTwo n 0 = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) →
  ∃ I : ℕ → ℝ,
    (∀ n : ℕ, Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R, integrand n x)
      atTop (𝓝 (I n))) ∧
    Tendsto (fun n : ℕ => I n / ((n : ℝ) + 1)) atTop (𝓝 (-1 : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_mo_506313.main := by
  rintro ⟨hl0, hln0⟩ h2
  exact h2 hl0 hln0

end OMA.R_mo_506313_R1
