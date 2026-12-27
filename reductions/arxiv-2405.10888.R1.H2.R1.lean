import OMAReductions.R_arxiv_2405_10888_R1

/-!
# Reduction of arxiv-2405.10888.R1.H2 via strict interior shift `α < 1` and minimal-polynomial irreducibility

Every algebraic irrational `α ∈ (0, 1]` satisfies `α < 1` strictly, and `minpoly ℚ α` is monic and
irreducible over `ℚ`.
-/

namespace OMA.R_arxiv_2405_10888_R1_H2_R1

open Filter MeasureTheory
open scoped Topology

/-- Strict bound `α < 1` and monic irreducibility of `minpoly ℚ α` for algebraic irrationals in `(0, 1]`. -/
def H1 : Prop :=
  ∀ α : ℝ, α ≤ 1 → Irrational α → IsAlgebraic ℚ α →
    α < 1 ∧ (minpoly ℚ α).Monic ∧ Irreducible (minpoly ℚ α)

/-- Higher even Hurwitz-zeta moments for algebraic irrationals strictly inside `(0, 1)` with monic irreducible `minpoly`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ α : ℝ, 0 < α → α < 1 → Irrational α → IsAlgebraic ℚ α →
    (minpoly ℚ α).Monic → Irreducible (minpoly ℚ α) →
    k ≤ (minpoly ℚ α).natDegree →
    Tendsto (fun T : ℝ =>
      (∫ t in T..(2 * T),
        ‖HurwitzZeta.hurwitzZeta (α : UnitAddCircle) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ (2 * k)) /
        (T * (Real.log T) ^ k)) atTop (𝓝 (k.factorial : ℝ))

theorem main : H1 → H2 → OMA.R_arxiv_2405_10888_R1.H2 := by
  intro h1 h2 k hk3 α hα0 hα1 hirr halg hdeg
  obtain ⟨hlt1, hmon, hirred⟩ := h1 α hα1 hirr halg
  exact h2 k hk3 α hα0 hlt1 hirr halg hmon hirred hdeg

end OMA.R_arxiv_2405_10888_R1_H2_R1
