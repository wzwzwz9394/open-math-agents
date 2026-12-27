import OMAReductions.R_arxiv_2009_05000_R1

/-!
# Reduction of arxiv-2009.05000.R1.H2 to countable rational margins `c = (m + 2) / (m + 1)`

Every real threshold `c > 1` dominates `(m + 2) / (m + 1)` for a natural integer `m`, and for
`n(x) → ∞` both `log x > 0` and `min (log (log x)) (n(x)^2) ≥ 1` hold eventually, clearing denominators.
-/

namespace OMA.R_arxiv_2009_05000_R1_H2_R1

open OMA.S_arxiv_2009_05000 Filter Topology Real

/-- Rational upper-margin discretization of `(1, ∞)` and eventual positivity of `log x` and `z(x)`. -/
def H1 : Prop :=
  (∀ c : ℝ, 1 < c → ∃ m : ℕ, ((m : ℝ) + 2) / ((m : ℝ) + 1) ≤ c) ∧
  (∀ n : ℝ → ℕ, Tendsto n atTop atTop →
    ∀ᶠ x in atTop, 0 < Real.log x ∧ 1 ≤ min (Real.log (Real.log x)) ((n x : ℝ) ^ 2))

/-- Division-free integer-margin upper bound on `maxPrimeCount` over the clipped square grid. -/
def H2 : Prop :=
  ∀ n : ℝ → ℕ, Tendsto n atTop atTop →
    ∀ m : ℕ, ∀ᶠ x in atTop,
      let z := min (Real.log (Real.log x)) ((n x : ℝ) ^ 2)
      let y := (Real.log x) ^ 2 / Real.exp z
      1 ≤ z →
      ((m : ℝ) + 1) * (maxPrimeCount x y : ℝ) * z < ((m : ℝ) + 2) * Real.log x

theorem main : H1 → H2 → OMA.R_arxiv_2009_05000_R1.H2 := by
  rintro ⟨harch, hev⟩ hgrid n hn c hc
  obtain ⟨m, hm⟩ := harch c hc
  filter_upwards [hev n hn, hgrid n hn m] with x ⟨hlog, hz1⟩ hlt
  dsimp only at hlt ⊢
  have h1 := hlt hz1
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hden : (0 : ℝ) < ((m : ℝ) + 1) * Real.log x := mul_pos hm_pos hlog
  have hdiv : (maxPrimeCount x ((Real.log x) ^ 2 / Real.exp (min (Real.log (Real.log x)) ((n x : ℝ) ^ 2))) : ℝ) /
      Real.log x * min (Real.log (Real.log x)) ((n x : ℝ) ^ 2) <
      ((m : ℝ) + 2) / ((m : ℝ) + 1) := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hlog hm_pos]
    linarith
  exact lt_of_lt_of_le hdiv hm

end OMA.R_arxiv_2009_05000_R1_H2_R1
