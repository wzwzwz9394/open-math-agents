import OMAStatements.S_wp_harborth_s_conjecture

/-!
# Acyclic (Forest) vs. Cyclic Split for Harborth's Integral-Edge Planar Drawing Conjecture (`R2`)

Splits finite planar graphs into acyclic graphs / forests (`H1`, tractable tree/forest integral
drawings) and cyclic planar graphs (`H2`).
-/

open OMA.S_wp_harborth_s_conjecture

namespace OMA.R_wp_harborth_s_conjecture_R2

/-- Integral straight-line planar drawings for finite forests (`G.IsAcyclic`). -/
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsPlanar G → G.IsAcyclic →
    ∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos ∧
      ∀ u v, G.Adj u v → ∃ n : ℕ, dist (pos u) (pos v) = (n : ℝ)

/-- Integral straight-line planar drawings for cyclic finite planar graphs (`¬ G.IsAcyclic`). -/
def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsPlanar G → ¬ G.IsAcyclic →
    ∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos ∧
      ∀ u v, G.Adj u v → ∃ n : ℕ, dist (pos u) (pos v) = (n : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_wp_harborth_s_conjecture.main := by
  intro h1 h2 V _ G hp
  by_cases ha : G.IsAcyclic
  · exact h1 V G hp ha
  · exact h2 V G hp ha

end OMA.R_wp_harborth_s_conjecture_R2
