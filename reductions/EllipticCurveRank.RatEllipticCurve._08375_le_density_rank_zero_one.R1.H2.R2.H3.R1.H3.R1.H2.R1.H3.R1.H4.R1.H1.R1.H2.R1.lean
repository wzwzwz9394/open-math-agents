import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! Determinant-one stabilizers fixing the origin: weighted diagonal form and its
determinant character. -/

-- Credit: @bigdegenenergy

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve
open Matrix Finset
open scoped BigOperators Classical

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1

noncomputable section

private abbrev K := AlgebraicClosure ℚ
private abbrev F := Fin 5
private abbrev Point (E : RatEllipticCurve) := (E.toWeierstrass.baseChange K).Point
private abbrev G := GL F K × GL F K

local instance baseElliptic (E : RatEllipticCurve) : (E.toWeierstrass.baseChange K).IsElliptic := by
  change (E.toWeierstrass.map (algebraMap ℚ K)).IsElliptic
  infer_instance

private def entry (p q : F) (c : ℚ) : Matrix F F ℚ :=
  single p q c - single q p c

private def base (a b : ℤ) : F → Matrix F F ℚ :=
  ![entry 0 2 1 + entry 2 4 (-a) + entry 3 4 b, entry 0 3 1 + entry 1 2 1,
    entry 0 4 1 + entry 2 3 (-1), entry 1 3 1 + entry 2 4 (-1), entry 1 4 1]

private def model (E : RatEllipticCurve) (i : F) : Matrix F F K :=
  (base E.A E.B i).map (Rat.castHom K)

private def acts (g : G) (v : F → Matrix F F K) : F → Matrix F F K :=
  fun i => ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)

private noncomputable def embed (E : RatEllipticCurve) : Point E → (F → K)
  | .zero => ![0, 0, 0, 0, 1]
  | .some x y _ => ![1, x, y, x ^ 2, x * y]

private def transform (g : G) (z : F → K) : F → K := z ᵥ* g.1⁻¹.1

private def detOne (g : G) : Prop :=
  g.1.det * g.2.det ^ 2 = 1

private def Stabilizes (E : RatEllipticCurve) (g : G) : Prop :=
  detOne g ∧ acts g (model E) = model E

private def Sends (E : RatEllipticCurve) (g : G) (P Q : Point E) : Prop :=
  ∃ c : K, c ≠ 0 ∧ transform g (embed E P) = c • embed E Q

private def ConstantAffineCoordinate (E : RatEllipticCurve) (g : G) : Prop :=
  ∃ a : K, a ≠ 0 ∧ ∀ (x y : K) (hn : (E.toWeierstrass.baseChange K).Nonsingular x y),
    transform g (embed E (.some x y hn)) 0 = a

/-- The weighted diagonal matrix of the automorphism `(x, y) ↦ (u^2 x, u^3 y)`
in the coordinates `(1, x, y, x^2, x y)`. -/
private def weighted (u : K) : Matrix F F K :=
  diagonal ![1, u ^ 2, u ^ 3, u ^ 4, u ^ 5]

/-- A stabilizer of the model that fixes the origin and the hyperplane of the
first coordinate acts on the coordinates as an automorphism `(x, y) ↦ (u^2 x, u^3 y)`
of the Weierstrass equation, up to a scalar. -/
def H1 : Prop :=
  ∀ (E : RatEllipticCurve) (g : G), acts g (model E) = model E → Sends E g 0 0 →
    ConstantAffineCoordinate E g →
      ∃ l u : K, l ≠ 0 ∧ u ≠ 0 ∧ g.1⁻¹.1 = l • weighted u

/-- The determinant character: on a stabilizer acting by `l • weighted u`, the
second factor has squared determinant `l^5 u^15`. -/
def H2 : Prop :=
  ∀ (E : RatEllipticCurve) (g : G) (l u : K), acts g (model E) = model E →
    g.1⁻¹.1 = l • weighted u → g.2.1.det ^ 2 = l ^ 5 * u ^ 15

lemma det_weighted (l u : K) : (l • weighted u).det = l ^ 5 * u ^ 14 := by
  rw [Matrix.det_smul, weighted, Matrix.det_diagonal, Fin.prod_univ_five]
  simp only [Fintype.card_fin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma weighted_one : weighted (1 : K) = 1 := by
  rw [weighted, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem assemble : H1 → H2 →
    ∀ (E : RatEllipticCurve) (g : G), Stabilizes E g → Sends E g 0 0 →
      ConstantAffineCoordinate E g → ∀ P : Point E, Sends E g P P := by
  intro h1 h2 E g hst hO hc P
  obtain ⟨hd, ha⟩ := hst
  obtain ⟨l, u, hl, hu, hR⟩ := h1 E g ha hO hc
  have hD := h2 E g l u ha hR
  have hinv : g.1.1.det * (l ^ 5 * u ^ 14) = 1 := by
    rw [← det_weighted, ← hR, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.det_one]
  have hd' : g.1.1.det * (l ^ 5 * u ^ 15) = 1 := by
    have h := congrArg Units.val hd
    simp only [detOne, Units.val_mul, Units.val_pow_eq_pow_val,
      Matrix.GeneralLinearGroup.val_det_apply, Units.val_one] at h
    rw [← hD]
    exact h
  have hu1 : u = 1 := by linear_combination hd' - u * hinv
  subst hu1
  refine ⟨l, hl, ?_⟩
  rw [transform, hR, weighted_one, Matrix.vecMul_smul, Matrix.vecMul_one]

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  exact assemble

end
end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
