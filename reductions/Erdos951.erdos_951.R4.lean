import FormalConjectures.ErdosProblems.«951»

/-!
# Initial-Term Split (`a 0 < 2` vs. `2 ≤ a 0`) for Erdős Problem 951 (`R4`)

Splits `Erdos951.erdos_951` into:
- `H1`: sequences with initial Beurling prime in `(1, 2)` (`1 < a 0 ∧ a 0 < 2`),
- `H2`: sequences with initial Beurling prime at least `2` (`2 ≤ a 0`).
-/

namespace OMA.R_Erdos951_erdos_951_R4

open Filter Erdos951
open scoped Nat.Prime

/-- Initial-term regime `1 < a 0 < 2` of Erdős Problem 951. -/
def H1 : Prop :=
  ∀ a : ℕ → ℝ, 1 < a 0 → a 0 < 2 → StrictMono a → Erdos951Prop a →
    ∀ᶠ (x : ℝ) in atTop, {i : ℕ | a i ≤ x}.ncard ≤ Nat.primeCounting ⌊x⌋₊

/-- Initial-term regime `2 ≤ a 0` of Erdős Problem 951. -/
def H2 : Prop :=
  ∀ a : ℕ → ℝ, 2 ≤ a 0 → StrictMono a → Erdos951Prop a →
    ∀ᶠ (x : ℝ) in atTop, {i : ℕ | a i ≤ x}.ncard ≤ Nat.primeCounting ⌊x⌋₊

theorem main : H1 → H2 → type_of% @Erdos951.erdos_951 := by
  intro h1 h2 a ha1 hmono hprop
  by_cases hlt : a 0 < 2
  · exact h1 a ha1 hlt hmono hprop
  · exact h2 a (le_of_not_gt hlt) hmono hprop

end OMA.R_Erdos951_erdos_951_R4
