import OMAStatements.S_mo_226802

/-!
# Even-Degree Parity and Reflection Symmetry `aeval (-x) p = aeval x p` for mo-226802

Every monic polynomial `p : ℚ[X]` whose odd-degree coefficients vanish has `Even p.natDegree` and
satisfies `aeval (-x) p = aeval x p` for all `x : ℝ`.
-/

namespace OMA.R_mo_226802_R1

open Polynomial MeasureTheory

/-- Evenness of `p.natDegree` and reflection invariance `aeval (-x) p = aeval x p` on `ℝ`. -/
def H1 : Prop :=
  ∀ p : ℚ[X], p.Monic → (∀ n, Odd n → p.coeff n = 0) →
    Even p.natDegree ∧ ∀ x : ℝ, aeval (-x) p = aeval x p

/-- Transcendence of `∫ x : ℝ, Real.exp (-(aeval x p))` equipped with even degree and `x ↦ -x` symmetry. -/
def H2 : Prop :=
  ∀ p : ℚ[X], p.Monic → (∀ n, Odd n → p.coeff n = 0) → 4 ≤ p.natDegree →
    Even p.natDegree → (∀ x : ℝ, aeval (-x) p = aeval x p) →
    Transcendental ℚ (∫ x : ℝ, Real.exp (-(aeval x p)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_226802.main := by
  intro h1 h2 p hmon hodd hdeg
  obtain ⟨hev, hsym⟩ := h1 p hmon hodd
  exact h2 p hmon hodd hdeg hev hsym

end OMA.R_mo_226802_R1
