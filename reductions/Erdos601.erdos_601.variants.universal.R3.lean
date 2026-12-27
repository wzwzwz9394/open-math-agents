import FormalConjectures.ErdosProblems.«601»

/-!
# Split at the Erdős–Hajnal–Milner Threshold `ω_1 ^ (ω + 2)` for Erdős Problem 601 (`R3`)

Splits `Erdos601.erdos_601.variants.universal` into:
- `H1`: limit ordinals `α < ω_1 ^ (ω + 2)` (the Erdős–Hajnal–Milner 1970 regime),
- `H2`: limit ordinals `ω_1 ^ (ω + 2) ≤ α` (the open regime starting at `ω_1 ^ (ω + 2)`).
-/

namespace OMA.R_Erdos601_erdos_601_variants_universal_R3

open Ordinal Erdos601

/-- Known Erdős–Hajnal–Milner regime (`α < ω_1 ^ (ω + 2)`). -/
def H1 : Prop :=
  ∀ α : Ordinal.{0}, Order.IsSuccLimit α → α < ω_ 1 ^ (ω + 2) → HasPathOrIndepSetOfType α

/-- Open regime (`ω_1 ^ (ω + 2) ≤ α`) of Erdős Problem 601. -/
def H2 : Prop :=
  ∀ α : Ordinal.{0}, Order.IsSuccLimit α → ω_ 1 ^ (ω + 2) ≤ α → HasPathOrIndepSetOfType α

theorem main : H1 → H2 → type_of% @Erdos601.erdos_601.variants.universal := by
  intro h1 h2 α hlim
  by_cases hlt : α < ω_ 1 ^ (ω + 2)
  · exact h1 α hlim hlt
  · exact h2 α hlim (le_of_not_gt hlt)

end OMA.R_Erdos601_erdos_601_variants_universal_R3
