import FormalConjectures.Wikipedia.MaximalPrimeGap

/-!
# Upper vs. Lower Asymptotic Bound Split for Shanks's Maximal Prime-Gap Conjecture (`R2`)

Splits `sup_primeGap x ~[atTop] (log x)^2` into:
- `H1`: upper asymptotic bound (`∀ ε > 0, ∀ᶠ x, sup_primeGap x ≤ (1 + ε) * (log x)^2`),
- `H2`: lower asymptotic bound (`∀ ε > 0, ∀ᶠ x, (1 - ε) * (log x)^2 ≤ sup_primeGap x`),
recombining via `Asymptotics.isLittleO_iff`.
-/

open Filter Asymptotics MaximalPrimeGap

namespace OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R2

/-- Upper asymptotic bound `sup_primeGap x ≤ (1 + ε) * (log x) ^ 2` eventually for every `ε > 0`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    (sup_primeGap x : ℝ) ≤ (1 + ε) * (Real.log x) ^ 2

/-- Lower asymptotic bound `(1 - ε) * (log x) ^ 2 ≤ sup_primeGap x` eventually for every `ε > 0`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    (1 - ε) * (Real.log x) ^ 2 ≤ (sup_primeGap x : ℝ)

theorem main : H1 → H2 → type_of% @MaximalPrimeGap.shanks_maximal_prime_gap_conjecture := by
  intro h1 h2
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [h1 ε hε, h2 ε hε] with x hup hlo
  have hsq : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsq, abs_le]
  simp only [Pi.sub_apply]
  constructor <;> linarith

end OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R2
