import OMAStatements.S_mo_467292

-- Reduction mo-467292.R2 of mo-467292 (Orthogonal Cartan decompositions of su(6))
-- Credit: @laurilehtinen
-- Attribution: Follows Yang, Liu, Li, and Deng (arXiv:2611.19809) and OpenAI (2026), formalized independently in Lean 4.33.1.

namespace OMA.R_mo_467292_R2

def H1 : Prop :=
  ∀ H : Fin 7 → LieSubalgebra ℝ OMA.S_mo_467292.suSix,
    OMA.S_mo_467292.IsOrthogonalDecomposition H →
    ∃ U : Fin 7 → Matrix (Fin 6) (Fin 6) ℂ,
      (∀ r, Matrix.conjTranspose (U r) * U r = 1) ∧
      (∀ r s, r ≠ s → ∀ j k : Fin 6, ‖(Matrix.conjTranspose (U r) * U s) j k‖ ^ 2 = (1 : ℝ) / 6)

def H2 : Prop :=
  ∀ U : Fin 7 → Matrix (Fin 6) (Fin 6) ℂ,
    (∀ r, Matrix.conjTranspose (U r) * U r = 1) →
    (∀ r s, r ≠ s → ∀ j k : Fin 6, ‖(Matrix.conjTranspose (U r) * U s) j k‖ ^ 2 = (1 : ℝ) / 6) →
    ∀ (r : Fin 7) (x : Fin 6 ≃ {t : Fin 7 // t ≠ r}) (a : Fin 6 → ℤ),
      ∑ k : Fin 6, a k = 0 →
      (∑ k : Fin 6, (a k).toNat) = 2 →
      ∑ s : Fin 6, ((1 : ℂ) / 6) * ∑ j : Fin 6,
        ∏ k : Fin 6, ((Real.sqrt 6 : ℂ) * (Matrix.conjTranspose (U r) * U (x s).1) k j) ^ (a k) = 0

def H3 : Prop :=
  ¬ ∃ U : Fin 7 → Matrix (Fin 6) (Fin 6) ℂ,
      (∀ r, Matrix.conjTranspose (U r) * U r = 1) ∧
      (∀ r s, r ≠ s → ∀ j k : Fin 6, ‖(Matrix.conjTranspose (U r) * U s) j k‖ ^ 2 = (1 : ℝ) / 6) ∧
      ∀ (r : Fin 7) (x : Fin 6 ≃ {t : Fin 7 // t ≠ r}) (a : Fin 6 → ℤ),
        ∑ k : Fin 6, a k = 0 →
        (∑ k : Fin 6, (a k).toNat) = 2 →
        ∑ s : Fin 6, ((1 : ℂ) / 6) * ∑ j : Fin 6,
          ∏ k : Fin 6, ((Real.sqrt 6 : ℂ) * (Matrix.conjTranspose (U r) * U (x s).1) k j) ^ (a k) = 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_467292.main := by
  intro h1 h2 h3 H hH
  obtain ⟨U, hu, hb⟩ := h1 H hH
  exact h3 ⟨U, hu, hb, h2 U hu hb⟩

end OMA.R_mo_467292_R2
