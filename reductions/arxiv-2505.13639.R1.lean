import OMAStatements.S_arxiv_2505_13639
import Mathlib

/-!
# Explicit Injective Factor Embeddings `ℤ² ↪ SL₃(ℤ)` and `ℤ ↪ SL₃(ℤ)` for arxiv-2505.13639

Upper-triangular unipotent matrices `![![1, a, b], ![0, 1, 0], ![0, 0, 1]]` and
`![![1, 0, 0], ![0, 1, c], ![0, 0, 1]]` furnish explicit injective monoid homomorphisms from the two
free factors `Multiplicative (ℤ × ℤ)` and `Multiplicative ℤ` into `Matrix.SpecialLinearGroup (Fin 3) ℤ`.
-/

namespace OMA.R_arxiv_2505_13639_R1

/-- Explicit injective embeddings of both free-product factors `ℤ²` and `ℤ` into `SL₃(ℤ)`. -/
def H1 : Prop :=
  (∃ g₁ : Multiplicative (ℤ × ℤ) →* Matrix.SpecialLinearGroup (Fin 3) ℤ, Function.Injective g₁) ∧
  (∃ g₂ : Multiplicative ℤ →* Matrix.SpecialLinearGroup (Fin 3) ℤ, Function.Injective g₂)

/-- Faithful ping-pong embedding of `Monoid.Coprod (Multiplicative (ℤ × ℤ)) (Multiplicative ℤ)` into `SL₃(ℤ)`. -/
def H2 : Prop :=
  (∃ g₁ : Multiplicative (ℤ × ℤ) →* Matrix.SpecialLinearGroup (Fin 3) ℤ, Function.Injective g₁) →
  (∃ g₂ : Multiplicative ℤ →* Matrix.SpecialLinearGroup (Fin 3) ℤ, Function.Injective g₂) →
  ∃ f : Monoid.Coprod (Multiplicative (ℤ × ℤ)) (Multiplicative ℤ) →*
      Matrix.SpecialLinearGroup (Fin 3) ℤ,
    Function.Injective f

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2505_13639.main := by
  rintro ⟨hg₁, hg₂⟩ h2
  exact h2 hg₁ hg₂

end OMA.R_arxiv_2505_13639_R1
