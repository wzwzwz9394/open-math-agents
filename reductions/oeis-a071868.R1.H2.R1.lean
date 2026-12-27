import OMAReductions.R_oeis_a071868_R1

/-!
# Reduction of oeis-a071868.R1.H2 via positivity `c > 0` and square-grid Tauberian interpolation

Every partial product `constPartialProd N` is non-negative because each odd-prime factor is at least
`1 - 1 / (p - 1) ≥ 1 / 2 > 0`; hence any nonzero limit `c` satisfies `0 < c`. Furthermore, `a` is
monotone, so convergence of `a (m ^ 2) / (c * m ^ 2 / (4 * log m)) → 1` along squares `n = m ^ 2`
implies the full Hardy-Littlewood asymptotic for all `n`.
-/

namespace OMA.R_oeis_a071868_R1_H2_R1

open Filter Topology

/-- Positivity of any nonzero limit of `constPartialProd` and square-subsequence Tauberian sandwich for `a`. -/
def H1 : Prop :=
  (∀ c : ℝ, c ≠ 0 → Tendsto OMA.S_oeis_a071868.constPartialProd atTop (𝓝 c) → 0 < c) ∧
    (∀ c : ℝ, 0 < c →
      Tendsto (fun m : ℕ =>
        (OMA.S_oeis_a071868.a (m ^ 2) : ℝ) /
          (c * ((m ^ 2 : ℕ) : ℝ) / (4 * Real.log (m : ℝ)))) atTop (𝓝 1) →
      Tendsto (fun n : ℕ =>
        (OMA.S_oeis_a071868.a n : ℝ) /
          (c * (n : ℝ) / (2 * Real.log (n : ℝ)))) atTop (𝓝 1))

/-- Hardy-Littlewood asymptotic restricted to positive `c` and the sparse square subsequence `n = m ^ 2`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c →
    Tendsto OMA.S_oeis_a071868.constPartialProd atTop (𝓝 c) →
    Tendsto (fun m : ℕ =>
      (OMA.S_oeis_a071868.a (m ^ 2) : ℝ) /
        (c * ((m ^ 2 : ℕ) : ℝ) / (4 * Real.log (m : ℝ)))) atTop (𝓝 1)

theorem main : H1 → H2 → OMA.R_oeis_a071868_R1.H2 := by
  rintro ⟨hpos, htaub⟩ hsq c hc0 hlim
  have hc : 0 < c := hpos c hc0 hlim
  exact htaub c hc (hsq c hc hlim)

end OMA.R_oeis_a071868_R1_H2_R1
