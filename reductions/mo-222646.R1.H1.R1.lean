import OMAReductions.R_mo_222646_R1

/-!
# Reduction of mo-222646.R1.H1 using `2`-adic parity rigidity `v₂(y₃) = v₂(y₁)` and `v₂(y₁) + 2 ≤ v₂(y₂)`

Whenever `y₁^2 + y₂^2 = y₃^2` with `0 < y₁, y₂, y₃` and `v₂(y₁) < v₂(y₂)`, dividing out `2^(v₂(y₁))`
produces `u₁^2 + u₂^2 = u₃^2` with `u₁` odd and `u₂` even, forcing `u₃` odd (`v₂(y₃) = v₂(y₁)`) and
`8 ∣ u₃^2 - u₁^2 = u₂^2` (`4 ∣ u₂`, hence `v₂(y₁) + 2 ≤ v₂(y₂)`).
-/

namespace OMA.R_mo_222646_R1_H1_R1

/-- Exact `2`-adic valuation gap `v₂(y₁) + 2 ≤ v₂(y₂)` and equality `v₂(y₃) = v₂(y₁)`. -/
def H1 : Prop :=
  ∀ y₁ y₂ y₃ : ℕ, 0 < y₁ → 0 < y₂ → 0 < y₃ →
    y₁ ^ 2 + y₂ ^ 2 = y₃ ^ 2 →
    padicValNat 2 y₁ < padicValNat 2 y₂ →
    padicValNat 2 y₃ = padicValNat 2 y₁ ∧ padicValNat 2 y₁ + 2 ≤ padicValNat 2 y₂

/-- Finite coloring avoiding skew Type-I Pythagorean triples under `v₂(y₃) = v₂(y₁)` and `v₂(y₁) + 2 ≤ v₂(y₂)`. -/
def H2 : Prop :=
  ∃ (r : ℕ) (χ : ℕ → Fin r), ∀ y₁ y₂ y₃ : ℕ, 0 < y₁ → 0 < y₂ → 0 < y₃ →
    y₁ ^ 2 + y₂ ^ 2 = y₃ ^ 2 → 2 * y₁ < y₂ →
    padicValNat 2 y₃ = padicValNat 2 y₁ →
    padicValNat 2 y₁ + 2 ≤ padicValNat 2 y₂ →
    ¬ (χ (y₁ ^ 2) = χ (y₂ ^ 2) ∧ χ (y₂ ^ 2) = χ (y₃ ^ 2))

theorem main : H1 → H2 → OMA.R_mo_222646_R1.H1 := by
  rintro h1 ⟨r, χ, hχ⟩
  refine ⟨r, χ, fun y₁ y₂ y₃ hy₁ hy₂ hy₃ hpyth hskew hv => ?_⟩
  rcases h1 y₁ y₂ y₃ hy₁ hy₂ hy₃ hpyth hv with ⟨hv3, hv2⟩
  exact hχ y₁ y₂ y₃ hy₁ hy₂ hy₃ hpyth hskew hv3 hv2

end OMA.R_mo_222646_R1_H1_R1
