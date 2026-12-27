import OMAReductions.R_oeis_a390642_R1

/-!
# Reduction of oeis-a390642.R1.H1 to a one-sided pure `ℕ` gap inequality

From `greedy_invariants`, `a` is strictly increasing and satisfies the exact contact equation
`pairs(n) + (n + 1) = a (n + 1)`, giving `n + 1 ≤ a (n + 1) ≤ n ^ 2 + n + 1` and
`1 < (a (n + 2) : ℝ) / (a (n + 1) : ℝ)` unconditionally for all `n`. Thus convergence of the ratio
to `1` reduces to the one-sided integer inequality `k * (a (n + 2) - a (n + 1)) ≤ a (n + 1)`.
-/

namespace OMA.R_oeis_a390642_R1_H1_R1

open OMA.S_oeis_a390642 Filter
open scoped Topology

/-- Quadratic sandwich on `a (n + 1)` and reduction of `a (n + 2) / a (n + 1) → 1` to pure `ℕ` upper gaps. -/
def H1 : Prop :=
  (∀ n : ℕ, a (n + 1) < a (n + 2) ∧ n + 1 ≤ a (n + 1) ∧ a (n + 1) ≤ n ^ 2 + n + 1) ∧
    ((∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop, k * (a (n + 2) - a (n + 1)) ≤ a (n + 1)) →
      Tendsto (fun n : ℕ => (a (n + 2) : ℝ) / (a (n + 1) : ℝ)) atTop (𝓝 1))

/-- One-sided pure `ℕ` relative gap vanishing `k * (a (n + 2) - a (n + 1)) ≤ a (n + 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop, k * (a (n + 2) - a (n + 1)) ≤ a (n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a390642_R1.H1 := by
  rintro ⟨_, hbridge⟩ hgap
  exact hbridge hgap

end OMA.R_oeis_a390642_R1_H1_R1
