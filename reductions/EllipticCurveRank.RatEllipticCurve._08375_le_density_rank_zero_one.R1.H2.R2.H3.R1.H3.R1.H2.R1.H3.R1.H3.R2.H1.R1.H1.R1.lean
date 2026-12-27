import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1
import Mathlib

/-! The stabilizer statement splits into two parts. First, every stabilizer element maps
points of the embedded curve to points of the embedded curve, because the curve is the
locus where the alternating matrix of the model has rank two. Second, a determinant-one
stabilizer element that permutes the points of the curve is a translation. -/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1
noncomputable section

open Matrix EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine Polynomial
open scoped BigOperators Classical

private def affineRow {K : Type} [Field K] (x y : K) : Fin 5 → K :=
  ![1, x, y, x ^ 2, x * y]

private abbrev Qbar := AlgebraicClosure ℚ
private abbrev F5 := Fin 5
private abbrev M5 (K : Type) := Matrix F5 F5 K
private abbrev G5 (K : Type) [CommRing K] := GL F5 K × GL F5 K

private def embedE (E : RatEllipticCurve) : (E.toWeierstrass.baseChange Qbar).Point → (F5 → Qbar)
  | .zero => ![0, 0, 0, 0, 1]
  | .some x y _ => affineRow x y

private def wedge {K : Type} [Field K] (i j : Fin 5) (a : K) :
    Matrix (Fin 5) (Fin 5) K :=
  single i j a - single j i a

private def act {R : Type} [CommRing R] (g : G5 R) (v : F5 → M5 R) : F5 → M5 R :=
  fun i => ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)

private def model (E : RatEllipticCurve) (i : F5) : M5 Qbar :=
  (![wedge 0 2 1 + wedge 2 4 (-(E.A : ℚ)) + wedge 3 4 (E.B : ℚ),
      wedge 0 3 1 + wedge 1 2 1, wedge 0 4 1 + wedge 2 3 (-1),
      wedge 1 3 1 + wedge 2 4 (-1), wedge 1 4 1] i).map (Rat.castHom Qbar)

private def specialLinear (g : G5 Qbar) : Prop :=
  g.1.det * g.2.det ^ 2 = 1

/-- Every stabilizer element maps each point of the embedded curve to a point of it. -/
def H1 : Prop :=
  ∀ (E : RatEllipticCurve) (g : G5 Qbar), act g (model E) = model E →
    ∀ P : (E.toWeierstrass.baseChange Qbar).Point,
      ∃ Q : (E.toWeierstrass.baseChange Qbar).Point,
        ∃ c : Qbar, c ≠ 0 ∧ embedE E P ᵥ* g.1⁻¹.1 = c • embedE E Q

/-- A determinant-one stabilizer element that permutes the curve points is a translation. -/
def H2 : Prop :=
  ∀ (E : RatEllipticCurve) (g : G5 Qbar), specialLinear g →
    act g (model E) = model E →
    (∀ P : (E.toWeierstrass.baseChange Qbar).Point,
      ∃ Q : (E.toWeierstrass.baseChange Qbar).Point,
        ∃ c : Qbar, c ≠ 0 ∧ embedE E P ᵥ* g.1⁻¹.1 = c • embedE E Q) →
    ∃ T : (E.toWeierstrass.baseChange Qbar).Point, ∀ P,
      ∃ c : Qbar, c ≠ 0 ∧ embedE E P ᵥ* g.1⁻¹.1 = c • embedE E (P + T)

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1.H1 := by
  intro hpoints hrigid E g hs hv
  exact hrigid E g hs hv (hpoints E g hv)

end
end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1
