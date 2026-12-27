import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy


namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1_H1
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

private def phi (E : RatEllipticCurve) (z : F5 → Qbar) : M5 Qbar := ∑ i, z i • model E i

private lemma transform (E : RatEllipticCurve) (g : G5 Qbar) (hv : act g (model E) = model E)
    (z : F5 → Qbar) : phi E (z ᵥ* g.1⁻¹.1) = g.2.1 * phi E z * g.2.1ᵀ := by
  have key : ∀ i, model E i = ∑ j, g.1.1 i j • (g.2.1 * model E j * g.2.1ᵀ) :=
    fun i => (congrFun hv i).symm
  have hinv : (g.1⁻¹.1 : M5 Qbar) * g.1.1 = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]
    rfl
  calc phi E (z ᵥ* g.1⁻¹.1)
      = ∑ i, (z ᵥ* g.1⁻¹.1) i • ∑ j, g.1.1 i j • (g.2.1 * model E j * g.2.1ᵀ) := by
        unfold phi
        exact Finset.sum_congr rfl fun i _ => by rw [← key i]
    _ = ∑ j, ((z ᵥ* g.1⁻¹.1) ᵥ* g.1.1) j • (g.2.1 * model E j * g.2.1ᵀ) := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_smul]
        congr 1
    _ = ∑ j, z j • (g.2.1 * model E j * g.2.1ᵀ) := by
        rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
    _ = g.2.1 * phi E z * g.2.1ᵀ := by
        unfold phi
        rw [Finset.mul_sum, Finset.sum_mul]
        simp [Matrix.mul_smul, Matrix.smul_mul]

private lemma wedge_conj (B : M5 Qbar) (p q : F5 → Qbar) :
    B * (vecMulVec p q - vecMulVec q p) * Bᵀ =
      vecMulVec (B *ᵥ p) (B *ᵥ q) - vecMulVec (B *ᵥ q) (B *ᵥ p) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, mul_vecMulVec, vecMulVec_mul,
    vecMulVec_mul, vecMul_transpose, vecMul_transpose]

private lemma curveEq (E : RatEllipticCurve) {x y : Qbar}
    (h : (E.toWeierstrass.baseChange Qbar).Nonsingular x y) :
    y ^ 2 = x ^ 3 + (E.A : Qbar) * x + (E.B : Qbar) := by
  have h1 := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at h1
  simp only [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
    RatEllipticCurve.toWeierstrass, WeierstrassCurve.map, map_zero, map_intCast] at h1
  linear_combination h1

private lemma decomp (E : RatEllipticCurve) (P : (E.toWeierstrass.baseChange Qbar).Point) :
    ∃ p q : F5 → Qbar, phi E (embedE E P) = vecMulVec p q - vecMulVec q p := by
  cases P with
  | zero =>
    refine ⟨![0, 1, 0, 0, 0], ![0, 0, 0, 0, 1], ?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [phi, model, wedge, embedE, Fin.sum_univ_five]
  | some x y h =>
    have hy := curveEq E h
    refine ⟨![0, 0, -1, -x, -y], ![1, x, 0, y, (E.A : Qbar) + x ^ 2], ?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [phi, model, wedge, embedE, affineRow, Fin.sum_univ_five, Matrix.single_apply,
        vecMulVec_apply] <;>
      first | ring1 | linear_combination hy | linear_combination -hy

private lemma pfaff {A B : Qbar} (w p q : F5 → Qbar)
    (f01 : (0 : Qbar) = p 0 * q 1 - q 0 * p 1) (f02 : w 0 = p 0 * q 2 - q 0 * p 2)
    (f03 : w 1 = p 0 * q 3 - q 0 * p 3) (f04 : w 2 = p 0 * q 4 - q 0 * p 4)
    (f12 : w 1 = p 1 * q 2 - q 1 * p 2) (f13 : w 3 = p 1 * q 3 - q 1 * p 3)
    (f14 : w 4 = p 1 * q 4 - q 1 * p 4) (f23 : -w 2 = p 2 * q 3 - q 2 * p 3)
    (f24 : -(A * w 0) - w 3 = p 2 * q 4 - q 2 * p 4) (f34 : B * w 0 = p 3 * q 4 - q 3 * p 4) :
    w 1 * w 1 - w 0 * w 3 = 0 ∧ w 1 * w 2 - w 0 * w 4 = 0 ∧
    B * w 0 ^ 2 + A * w 0 * w 1 + w 1 * w 3 - w 2 ^ 2 = 0 ∧
    B * w 0 * w 1 + A * w 0 * w 3 + w 3 ^ 2 - w 2 * w 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination ((-w 2) * f01 + (p 0 * q 1 - q 0 * p 1) * f23) - (w 3 * f02 + (p 0 * q 2 - q 0 * p 2) * f13) + (w 1 * f03 + (p 0 * q 3 - q 0 * p 3) * f12)
  · linear_combination ((-(A * w 0) - w 3) * f01 + (p 0 * q 1 - q 0 * p 1) * f24) - (w 4 * f02 + (p 0 * q 2 - q 0 * p 2) * f14) + (w 1 * f04 + (p 0 * q 4 - q 0 * p 4) * f12)
  · linear_combination ((B * w 0) * f02 + (p 0 * q 2 - q 0 * p 2) * f34) - ((-(A * w 0) - w 3) * f03 + (p 0 * q 3 - q 0 * p 3) * f24) + ((-w 2) * f04 + (p 0 * q 4 - q 0 * p 4) * f23)
  · linear_combination ((B * w 0) * f12 + (p 1 * q 2 - q 1 * p 2) * f34) - ((-(A * w 0) - w 3) * f13 + (p 1 * q 3 - q 1 * p 3) * f24) + ((-w 2) * f14 + (p 1 * q 4 - q 1 * p 4) * f23)

private lemma embed_ne (E : RatEllipticCurve) (P : (E.toWeierstrass.baseChange Qbar).Point) :
    embedE E P ≠ 0 := by
  intro h
  cases P with
  | zero =>
    have := congrFun h 4
    simp [embedE] at this
  | some x y _ =>
    have := congrFun h 0
    simp [embedE, affineRow] at this

private lemma entries (E : RatEllipticCurve) (w p q : F5 → Qbar)
    (h : phi E w = vecMulVec p q - vecMulVec q p) (a b : F5) :
    phi E w a b = p a * q b - q a * p b := by
  rw [h]
  simp [vecMulVec_apply]

private lemma points (E : RatEllipticCurve) (g : G5 Qbar) (hv : act g (model E) = model E)
    (P : (E.toWeierstrass.baseChange Qbar).Point) :
    ∃ Q : (E.toWeierstrass.baseChange Qbar).Point,
      ∃ c : Qbar, c ≠ 0 ∧ embedE E P ᵥ* g.1⁻¹.1 = c • embedE E Q := by
  obtain ⟨p, q, hpq⟩ := decomp E P
  have hinv : (g.1⁻¹.1 : M5 Qbar) * g.1.1 = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]
    rfl
  have hphi : phi E (embedE E P ᵥ* g.1⁻¹.1) =
      vecMulVec (g.2.1 *ᵥ p) (g.2.1 *ᵥ q) - vecMulVec (g.2.1 *ᵥ q) (g.2.1 *ᵥ p) := by
    rw [transform E g hv, hpq, wedge_conj]
  have hne : embedE E P ᵥ* g.1⁻¹.1 ≠ 0 := by
    intro h0
    have hback : embedE E P = (embedE E P ᵥ* g.1⁻¹.1) ᵥ* g.1.1 := by
      rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
    rw [h0, Matrix.zero_vecMul] at hback
    exact embed_ne E P hback
  generalize embedE E P ᵥ* g.1⁻¹.1 = w at hphi hne ⊢
  generalize g.2.1 *ᵥ p = p' at hphi
  generalize g.2.1 *ᵥ q = q' at hphi
  have ent := entries E w p' q' hphi
  have f01 : (0 : Qbar) = p' 0 * q' 1 - q' 0 * p' 1 := by
    have := ent 0 1
    simp [phi, model, wedge, Fin.sum_univ_five] at this
    linear_combination this
  have f02 : w 0 = p' 0 * q' 2 - q' 0 * p' 2 := by
    have := ent 0 2
    simp [phi, model, wedge, Fin.sum_univ_five] at this
    linear_combination this
  have f03 : w 1 = p' 0 * q' 3 - q' 0 * p' 3 := by
    have := ent 0 3
    simp [phi, model, wedge, Fin.sum_univ_five] at this
    linear_combination this
  have f04 : w 2 = p' 0 * q' 4 - q' 0 * p' 4 := by
    have := ent 0 4
    simp [phi, model, wedge, Fin.sum_univ_five] at this
    linear_combination this
  have f12 : w 1 = p' 1 * q' 2 - q' 1 * p' 2 := by
    have := ent 1 2
    simp [phi, model, wedge, Fin.sum_univ_five] at this
    linear_combination this
  have f13 : w 3 = p' 1 * q' 3 - q' 1 * p' 3 := by
    have := ent 1 3
    simp [phi, model, wedge, Fin.sum_univ_five] at this
    linear_combination this
  have f14 : w 4 = p' 1 * q' 4 - q' 1 * p' 4 := by
    have := ent 1 4
    simp [phi, model, wedge, Fin.sum_univ_five] at this
    linear_combination this
  have f23 : -w 2 = p' 2 * q' 3 - q' 2 * p' 3 := by
    have := ent 2 3
    simp [phi, model, wedge, Fin.sum_univ_five] at this
    linear_combination this
  have f24 : -((E.A : Qbar) * w 0) - w 3 = p' 2 * q' 4 - q' 2 * p' 4 := by
    have := ent 2 4
    simp [phi, model, wedge, Fin.sum_univ_five] at this
    linear_combination this
  have f34 : (E.B : Qbar) * w 0 = p' 3 * q' 4 - q' 3 * p' 4 := by
    have := ent 3 4
    simp [phi, model, wedge, Fin.sum_univ_five] at this
    linear_combination this
  obtain ⟨P1, P2, P4, P5⟩ := pfaff w p' q' f01 f02 f03 f04 f12 f13 f14 f23 f24 f34
  by_cases h0 : w 0 = 0
  · have h1 : w 1 = 0 := by
      have : w 1 * w 1 = 0 := by rw [h0] at P1; linear_combination P1
      exact mul_self_eq_zero.mp this
    have h2 : w 2 = 0 := by
      have : w 2 ^ 2 = 0 := by rw [h0, h1] at P4; linear_combination -P4
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    have h3 : w 3 = 0 := by
      have : w 3 ^ 2 = 0 := by rw [h0, h2] at P5; linear_combination P5
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    have h4 : w 4 ≠ 0 := by
      intro h4
      apply hne
      funext i
      fin_cases i <;> simp [h0, h1, h2, h3, h4]
    refine ⟨.zero, w 4, h4, ?_⟩
    funext i
    fin_cases i <;> simp [embedE, h0, h1, h2, h3]
  · obtain ⟨X, hX⟩ : ∃ X : Qbar, w 1 = w 0 * X := ⟨w 1 / w 0, by field_simp⟩
    obtain ⟨Y, hY⟩ : ∃ Y : Qbar, w 2 = w 0 * Y := ⟨w 2 / w 0, by field_simp⟩
    have h3 : w 3 = w 0 * X ^ 2 := by
      have : w 0 * (w 3 - w 0 * X ^ 2) = 0 := by
        linear_combination -P1 + (w 1 + w 0 * X) * hX
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h0)
    have h4 : w 4 = w 0 * X * Y := by
      have : w 0 * (w 4 - w 0 * X * Y) = 0 := by
        linear_combination -P2 + w 2 * hX + w 0 * X * hY
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h0)
    have hy : Y ^ 2 = X ^ 3 + (E.A : Qbar) * X + (E.B : Qbar) := by
      have : w 0 ^ 2 * (Y ^ 2 - (X ^ 3 + (E.A : Qbar) * X + (E.B : Qbar))) = 0 := by
        linear_combination -P4 - (w 2 + w 0 * Y) * hY + ((E.A : Qbar) * w 0 + w 3) * hX +
          w 0 * X * h3
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 h0))
    have heq : (E.toWeierstrass.baseChange Qbar).Equation X Y := by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
        RatEllipticCurve.toWeierstrass, WeierstrassCurve.map, map_zero, map_intCast]
      linear_combination hy
    let _ : (E.toWeierstrass.baseChange Qbar).IsElliptic := by
      change (E.toWeierstrass.map (algebraMap ℚ Qbar)).IsElliptic
      infer_instance
    refine ⟨.some X Y (equation_iff_nonsingular.mp heq), w 0, h0, ?_⟩
    funext i
    fin_cases i <;> simp [embedE, affineRow, hX, hY, h3, h4] <;> ring

end
end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1_H1

open OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1.H1 := by
  intro E g hv P
  exact points E g hv P
