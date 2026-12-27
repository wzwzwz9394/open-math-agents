import FormalConjectures.ErdosProblems.«243»

/-!
# Initial-Value Split (`a 1 ≤ 2` vs. `3 ≤ a 1`) for Erdős Problem 243 (`R2`)

Splits `Erdos243.erdos_243` (eventual Sylvester recurrence for doubly exponential rational-sum
sequences) into:
- `H1`: sequences with `a 1 ≤ 2`,
- `H2`: sequences with `3 ≤ a 1`.
-/

namespace OMA.R_Erdos243_erdos_243_R2

open Filter Topology

/-- Small initial-term regime (`a 1 ≤ 2`) of Erdős Problem 243. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 1 ≤ 2 → StrictMono a →
    Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) atTop (𝓝 1) →
    Summable (fun n => (1 : ℚ) / (a n : ℚ)) →
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1

/-- Larger initial-term regime (`3 ≤ a 1`) of Erdős Problem 243. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, 3 ≤ a 1 → StrictMono a →
    Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) atTop (𝓝 1) →
    Summable (fun n => (1 : ℚ) / (a n : ℚ)) →
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1

theorem main : H1 → H2 → type_of% @Erdos243.erdos_243 := by
  intro h1 h2 a ha0 ha1 ha2
  by_cases hle : a 1 ≤ 2
  · exact h1 a hle ha0 ha1 ha2
  · exact h2 a (by omega) ha0 ha1 ha2

end OMA.R_Erdos243_erdos_243_R2
