import OMAStatements.S_mo_508230
import Mathlib

/-!
# Boundary Compactness `IsCompact (frontier K)` and Infinite Dense-Orbit Range for mo-508230

For every compact set `K ⊆ ℝ³`, `frontier K` is compact; moreover, on any infinite `T₁` space `X`,
every sequence `orbit : ℕ → X` with `DenseRange orbit` has `(Set.range orbit).Infinite`.
-/

namespace OMA.R_mo_508230_R1

open OMA.S_mo_508230

/-- Boundary compactness `IsCompact (frontier K)` and range-infinitude of dense sequences on `T₁` spaces. -/
def H1 : Prop :=
  (∀ K : Set Space, IsCompact K → IsCompact (frontier K)) ∧
  ∀ (X : Type) [TopologicalSpace X] [T1Space X] [Infinite X] (orbit : ℕ → X),
    DenseRange orbit → (Set.range orbit).Infinite

/-- Existence of a compact convex body in `ℝ³` admitting a dense farthest-point boundary orbit. -/
def H2 : Prop :=
  (∀ K : Set Space, IsCompact K → IsCompact (frontier K)) →
  ∃ K : Set Space, IsCompact K ∧ IsCompact (frontier K) ∧ Convex ℝ K ∧
    (interior K).Nonempty ∧ ∃ orbit : ℕ → frontier K,
    DenseRange orbit ∧ ∀ (n : ℕ) (z : frontier K),
      surfaceDistance K (orbit n) z ≤ surfaceDistance K (orbit n) (orbit (n + 1))

theorem main : H1 → H2 → type_of% @OMA.S_mo_508230.main := by
  rintro ⟨hcomp, _⟩ h2
  obtain ⟨K, hK, _, hconv, hint, horb⟩ := h2 hcomp
  exact ⟨K, hK, hconv, hint, horb⟩

end OMA.R_mo_508230_R1
