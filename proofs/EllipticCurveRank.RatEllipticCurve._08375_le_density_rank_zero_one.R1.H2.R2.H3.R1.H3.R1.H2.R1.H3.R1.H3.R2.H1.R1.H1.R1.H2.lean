import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy


namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1_H2.ReusedPoints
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
end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1_H2.ReusedPoints

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1_H2.ReusedContact

open Polynomial Matrix EllipticCurveRank EllipticCurveRank.RatEllipticCurve
open WeierstrassCurve.Affine
open scoped Classical BigOperators

private lemma monic_single_root {K : Type} [Field K] [IsAlgClosed K] {f : K[X]}
    (hf : f.Monic) (hr : ∀ x, f.eval x = 0 → x = 0) :
    f = X ^ f.natDegree := by
  have hz : ∀ x ∈ f.roots, x = 0 := fun x hx => hr x ((mem_roots hf.ne_zero).mp hx)
  have hs := IsAlgClosed.splits f
  conv_lhs => rw [hs.eq_prod_roots_of_monic hf]
  have hmap : f.roots.map (fun x => X - C x) = f.roots.map (fun _ => (X : K[X])) := by
    apply Multiset.map_congr rfl
    intro x hx
    simp [hz x hx]
  rw [hmap, Multiset.map_const', Multiset.prod_replicate, ← hs.natDegree_eq_card_roots]

private lemma contact_algebra {K : Type} [Field K] [CharZero K] {u v A q s k β : K}
    (hv : v ≠ 0) (hq : q ≠ 0)
    (hs : 2*v*s = 3*u^2+A) (hβ : β = 3*u-s^2)
    (e0 : β*q^2+2*k*v*q = 0)
    (e1 : q^2+2*β*q+2*k*(v+s*q) = 0)
    (e2 : β+2*q+2*k*s-k^2 = 0) :
    β ≠ 0 ∧ s*β-v ≠ 0 ∧
      (2*v/β-s)*(2*(s*β-v)) = 3*(u-β)^2+A ∧ (2*v/β-s)^2 = s^2-β := by
  have p0 : 2*v*k + β*q = 0 := by
    apply (mul_eq_zero.mp (show q*(2*v*k+β*q)=0 by linear_combination e0)).resolve_left hq
  have dq : (β*s-v)*q = β*v := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show q*((β*s-v)*q-β*v)=0 by
      linear_combination (v+s*q)*p0-v*e1)).resolve_left hq
  have hb : β ≠ 0 := by
    intro hz
    have hh : (-v)*q = 0 := by simpa [hz] using dq
    exact (mul_ne_zero (neg_ne_zero.mpr hv) hq) hh
  have b2q : β^2*q = 4*v^2 := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show q*(β^2*q-4*v^2)=0 by
      linear_combination (β*q-2*v*k)*p0 - 4*v^2*e2 + 4*v*s*p0 - 4*v*dq)).resolve_left hq
  have b3 : β^3 = 4*v*(s*β-v) := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show v*(β^3-4*v*(s*β-v))=0 by
      linear_combination (s*β-v)*b2q-β^2*dq)).resolve_left hv
  have hy2 : s*β-v ≠ 0 := by
    intro hz
    exact (pow_ne_zero 3 hb) (by simpa [hz] using b3)
  let m := 2*v/β-s
  have hm : β*m = 2*v-β*s := by
    dsimp [m]
    field_simp
    <;> ring
  refine ⟨hb, hy2, ?_, ?_⟩
  · apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show β*(m*(2*(s*β-v))-(3*(u-β)^2+A))=0 by
      linear_combination 2*(s*β-v)*hm + β*hs - 2*β^2*hβ - b3)).resolve_left hb
  · apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show β^2*(m^2-(s^2-β))=0 by
      linear_combination (β*m+2*v-β*s)*hm+b3)).resolve_left (pow_ne_zero 2 hb)

private lemma double_coordinates (E : RatEllipticCurve) {x y : AlgebraicClosure ℚ}
    (h : (E.toWeierstrass.baseChange (AlgebraicClosure ℚ)).Nonsingular x y) (hy : y ≠ 0)
    (s : AlgebraicClosure ℚ) (hs : 2*y*s = 3*x^2+(E.A : AlgebraicClosure ℚ)) :
    ∃ (h' : (E.toWeierstrass.baseChange (AlgebraicClosure ℚ)).Nonsingular
      (s^2-2*x) (s*(x-(s^2-2*x))-y)),
      Point.some x y h + Point.some x y h = Point.some _ _ h' := by
  let W := E.toWeierstrass.baseChange (AlgebraicClosure ℚ)
  letI : W.IsElliptic := by
    change (E.toWeierstrass.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
    infer_instance
  have hy' : y ≠ W.negY x y := by
    simp [W, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
      RatEllipticCurve.toWeierstrass, WeierstrassCurve.map, WeierstrassCurve.Affine.negY]
    intro he
    exact hy (by linear_combination he / 2)
  have hs' : W.slope x x y y = s := by
    rw [slope_of_Y_ne rfl hy']
    simp [W, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
      RatEllipticCurve.toWeierstrass, WeierstrassCurve.map, WeierstrassCurve.Affine.negY]
    have hden : y + y ≠ 0 := by
      rw [← two_mul]
      exact mul_ne_zero (by norm_num) hy
    apply (div_eq_iff hden).2
    linear_combination -hs
  rw [Point.add_self_of_Y_ne hy']
  change ∃ h', Point.some (W.addX x x (W.slope x x y y))
    (W.addY x x y (W.slope x x y y)) _ = Point.some _ _ h'
  have hx : W.addX x x (W.slope x x y y) = s^2-2*x := by
    rw [hs']
    simp [W, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
      RatEllipticCurve.toWeierstrass, WeierstrassCurve.map, WeierstrassCurve.Affine.addX]
    ring
  have hy'' : W.addY x x y (W.slope x x y y) = s*(x-(s^2-2*x))-y := by
    rw [hs']
    simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, W,
      WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
      RatEllipticCurve.toWeierstrass, WeierstrassCurve.map, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.addX]
    ring
  have hp : W.Nonsingular (s^2-2*x) (s*(x-(s^2-2*x))-y) := by
    rw [← hy'', ← hx]
    exact nonsingular_add h h (fun hxy => hy' hxy.2)
  refine ⟨hp, ?_⟩
  rw [Point.some.injEq]
  exact ⟨hx, hy''⟩

private abbrev Q := AlgebraicClosure ℚ

private noncomputable def pointRow (E : RatEllipticCurve) :
    (E.toWeierstrass.baseChange Q).Point → (Fin 5 → Q)
  | .zero => ![0, 0, 0, 0, 1]
  | .some x y _ => ![1, x, y, x^2, x*y]

private lemma expanded_norm' {K : Type} [Field K] (a b c d q r z : K)
    (P : K[X]) (F : K[X])
    (hP : P = C a + C b * X + C c * X^2)
    (hF : F = X^3 + C r * X^2 + C d * X + C z) :
    F*(C q+X)^2-P^2 = X^5 +
      (C (2*q+r-c^2)*X^4 + C (q^2+2*r*q+d-2*b*c)*X^3 +
       C (r*q^2+2*d*q+z-b^2-2*a*c)*X^2 +
       C (d*q^2+2*z*q-2*a*b)*X + C (z*q^2-a^2)) := by
  rw [hP, hF]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

private lemma monic_degree_five {K : Type} [Field K] (a b c d e : K) :
    let p : K[X] := X^5 + (C a*X^4+C b*X^3+C c*X^2+C d*X+C e)
    p.Monic ∧ p.natDegree = 5 := by
  let U : K[X] := C a*X^4+C b*X^3+C c*X^2+C d*X+C e
  change ((X : K[X])^5+U).Monic ∧ ((X : K[X])^5+U).natDegree = 5
  have h4 := degree_C_mul_X_pow_le 4 a
  have h3 := (degree_C_mul_X_pow_le 3 b).trans
    (WithBot.coe_le_coe.mpr (by decide : (3 : ℕ) ≤ 4))
  have h2 := (degree_C_mul_X_pow_le 2 c).trans
    (WithBot.coe_le_coe.mpr (by decide : (2 : ℕ) ≤ 4))
  have h1 := (degree_C_mul_X_le d).trans
    (WithBot.coe_le_coe.mpr (by decide : (1 : ℕ) ≤ 4))
  have h0 := (degree_C_le (a := e)).trans
    (WithBot.coe_le_coe.mpr (by decide : (0 : ℕ) ≤ 4))
  have hU : U.degree ≤ (4 : ℕ) :=
    degree_add_le_of_degree_le (degree_add_le_of_degree_le
      (degree_add_le_of_degree_le (degree_add_le_of_degree_le h4 h3) h2) h1) h0
  have hlt : U.degree < (5 : ℕ) := hU.trans_lt (WithBot.coe_lt_coe.mpr (by decide : (4 : ℕ) < 5))
  have hlt' : U.degree < ((X : K[X])^5).degree := by
    rw [degree_X_pow]
    exact hlt
  exact ⟨monic_X_pow_add hlt, (natDegree_add_eq_left_of_degree_lt hlt').trans (natDegree_X_pow 5)⟩

set_option maxHeartbeats 1600000 in
private lemma hyperplane_contact (E : RatEllipticCurve) (T : (E.toWeierstrass.baseChange Q).Point)
    (L : Fin 5 → Q) (hL : ∀ P, pointRow E P ⬝ᵥ L = 0 ↔ P = T) : (5 : ℤ) • T = 0 := by
  let W := E.toWeierstrass.baseChange Q
  letI : W.IsElliptic := by
    change (E.toWeierstrass.map (algebraMap ℚ Q)).IsElliptic
    infer_instance
  cases T with
  | zero =>
    change (5 : ℤ) • (0 : W.Point) = 0
    exact zsmul_zero _
  | some u v hT =>
    have hL4 : L 4 ≠ 0 := by
      intro h4
      have hzero : pointRow E 0 ⬝ᵥ L = 0 := by
        simpa [Point.zero_def, pointRow, dotProduct, Fin.sum_univ_five] using h4
      exact Point.some_ne_zero hT ((hL 0).mp hzero).symm
    let A : Q := E.A
    let B : Q := E.B
    have hcurve (x y : Q) : W.Equation x y ↔ y^2 = x^3+A*x+B := by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp [W, A, B, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
        RatEllipticCurve.toWeierstrass, WeierstrassCurve.map]
      <;> ring_nf
    have hvEq : v^2 = u^3+A*u+B := (hcurve u v).mp hT.1
    have pointTest (x y : Q) (he : y^2=x^3+A*x+B) :
        L 0+x*L 1+y*L 2+x^2*L 3+x*y*L 4=0 ↔ x=u ∧ y=v := by
      have hxy : W.Nonsingular x y := equation_iff_nonsingular.mp ((hcurve x y).mpr he)
      simpa [pointRow, dotProduct, Fin.sum_univ_five, Point.some.injEq] using
        hL (Point.some x y hxy)
    let a := (L 0 + u*L 1 + u^2*L 3) / L 4
    let b := (L 1 + 2*u*L 3) / L 4
    let c := L 3 / L 4
    let q := L 2 / L 4 + u
    let d := 3*u^2+A
    let r := 3*u
    let z := v^2
    let P : Q[X] := C a + C b * X + C c * X^2
    let F : Q[X] := X^3 + C r * X^2 + C d * X + C z
    let N : Q[X] := F*(C q+X)^2-P^2
    have hFval (x : Q) : F.eval x = (u+x)^3+A*(u+x)+B := by
      simp [F, r, d, z]
      linear_combination hvEq
    have hPval (x y : Q) :
        (P.eval x+(q+x)*y)*(L 4) =
        L 0+(u+x)*L 1+y*L 2+(u+x)^2*L 3+(u+x)*y*L 4 := by
      simp [P, a, b, c, q]
      field_simp
      <;> ring
    have htest (x y : Q) (he : y^2=F.eval x) :
        P.eval x+(q+x)*y=0 ↔ x=0 ∧ y=v := by
      rw [hFval] at he
      have hp := pointTest (u+x) y he
      have hx : u+x=u ↔ x=0 := by simp
      rw [hx, ← hPval, mul_eq_zero, or_iff_left hL4] at hp
      exact hp
    have hxN : ∀ x, N.eval x = 0 → x=0 := by
      intro x hx
      have hs : F.eval x * (q+x)^2 = (P.eval x)^2 := by simpa [N, sub_eq_zero] using hx
      by_cases hqx : q+x=0
      · have hp : P.eval x=0 := by
          have hh : (P.eval x)^2=0 := by simpa [hqx] using hs.symm
          by_contra hp0
          exact (pow_ne_zero 2 hp0) hh
        obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (F.eval x) (n := 2) (by norm_num : 0 < 2)
        exact ((htest x y hy).mp (by simp [hp, hqx])).1
      · let y := -(P.eval x)/(q+x)
        have he : y^2=F.eval x := by
          dsimp [y]
          rw [div_pow, neg_sq]
          exact (div_eq_iff (pow_ne_zero 2 hqx)).mpr (by simpa [mul_comm] using hs.symm)
        have he' : P.eval x+(q+x)*y=0 := by
          dsimp [y]
          rw [mul_div_cancel₀ _ hqx, add_neg_cancel]
        exact ((htest x y he).mp he').1
    have hn := expanded_norm' a b c d q r z P F rfl rfl
    change N = _ at hn
    obtain ⟨hmon, hdeg⟩ : N.Monic ∧ N.natDegree = 5 := by
      rw [hn]
      exact monic_degree_five _ _ _ _ _
    have hN : N = X ^ 5 := by simpa [hdeg] using monic_single_root hmon hxN
    have e1 : d*q^2+2*z*q-2*a*b=0 := by
      have hh := congrArg (fun f : Q[X] => f.coeff 1) (hn.symm.trans hN)
      norm_num only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C] at hh
      simpa only [if_true, if_false, zero_add, add_zero] using hh
    have e2 : r*q^2+2*d*q+z-b^2-2*a*c=0 := by
      have hh := congrArg (fun f : Q[X] => f.coeff 2) (hn.symm.trans hN)
      norm_num only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C] at hh
      simpa only [if_true, if_false, zero_add, add_zero] using hh
    have e3 : q^2+2*r*q+d-2*b*c=0 := by
      have hh := congrArg (fun f : Q[X] => f.coeff 3) (hn.symm.trans hN)
      norm_num only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C] at hh
      simpa only [if_true, if_false, zero_add, add_zero] using hh
    have e4 : 2*q+r-c^2=0 := by
      have hh := congrArg (fun f : Q[X] => f.coeff 4) (hn.symm.trans hN)
      norm_num only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C] at hh
      simpa only [if_true, if_false, zero_add, add_zero] using hh
    have ha : a+q*v=0 := by
      have hf0 : F.eval 0=v^2 := by simp [F,z]
      simpa [P] using (htest 0 v hf0.symm).mpr ⟨rfl,rfl⟩
    have hq : q ≠ 0 := by
      intro hq0
      have ha0 : a=0 := by simpa [hq0] using ha
      have hf0 : F.eval 0=v^2 := by simp [F,z]
      have hv0 : -v = v := ((htest 0 (-v) (by simp [hf0])).mp (by simp [P,hq0,ha0])).2
      have hvz : v=0 := by linear_combination -hv0 / 2
      have hb : b=0 := by simpa [z,hvz,hq0,ha0, pow_eq_zero_iff] using e2
      have hd : d=0 := by simpa [hq0,hb] using e3
      have hh := ((nonsingular_iff' _ _).mp hT).2
      simpa [W,A,d,hvz,hd, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
        RatEllipticCurve.toWeierstrass, WeierstrassCurve.map] using hh
    have hv : v ≠ 0 := by
      intro hv0
      have hA : a=0 := by simpa [hv0] using ha
      have hd : d≠0 := by
        have hh := ((nonsingular_iff' _ _).mp hT).2
        simp [W,hv0,WeierstrassCurve.baseChange,
          RatEllipticCurve.toWeierstrass,WeierstrassCurve.map] at hh
        intro hd0
        apply hh
        change 3*u^2+(E.A : Q) = 0 at hd0
        linear_combination -hd0
      apply mul_ne_zero hd (pow_ne_zero 2 hq)
      simpa only [z,hv0,zero_pow two_ne_zero,zero_mul,mul_zero,hA,add_zero,sub_zero] using e1
    let s := d/(2*v)
    let β := r-s^2
    let k := c+s
    have hsd : 2*v*s = d := by
      dsimp [s]
      field_simp
    have hl1 : b+v+q*s = 0 := by
      apply (mul_eq_zero.mp (show (2*v*q)*(b+v+q*s)=0 by
        linear_combination e1+2*b*ha+q^2*hsd)).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) hv) hq)
    have eq0 : β*q^2+2*k*v*q = 0 := by
      dsimp only [β,k,z] at e2 ⊢
      linear_combination e2 + (b-v-q*s)*hl1 + 2*c*ha + 2*q*hsd
    have eq1 : q^2+2*β*q+2*k*(v+s*q) = 0 := by
      dsimp [β,k]
      linear_combination e3 + 2*c*hl1 + hsd
    have eq2 : β+2*q+2*k*s-k^2 = 0 := by
      dsimp [β,k]
      linear_combination e4
    obtain ⟨hβ, hy2, htan2, hsq2⟩ := contact_algebra hv hq hsd rfl eq0 eq1 eq2
    let m := 2*v/β-s
    have hx2 : s^2-2*u=u-β := by dsimp [β,r]; ring
    have hy2' : s*(u-(s^2-2*u))-v=s*β-v := by rw [hx2]; ring
    obtain ⟨h2, hdouble⟩ := double_coordinates E hT hv s hsd
    obtain ⟨h2', hdouble'⟩ :
        ∃ h2' : W.Nonsingular (u-β) (s*β-v),
          Point.some u v hT+Point.some u v hT=Point.some _ _ h2' :=
      by
        have ht' : W.Nonsingular (u-β) (s*β-v) := by rwa [← hy2', ← hx2]
        refine ⟨ht', hdouble.trans ?_⟩
        rw [Point.some.injEq]
        exact ⟨hx2,hy2'⟩
    have htan2' : 2*(s*β-v)*m = 3*(u-β)^2+(E.A : Q) := by
      rw [mul_comm (2*(s*β-v)) m]
      exact htan2
    obtain ⟨h4, hquad⟩ := double_coordinates E h2' hy2 m htan2'
    have hx4 : m^2-2*(u-β)=u := by dsimp [m]; rw [hsq2]; dsimp [β,r]; ring
    have hy4 : m*((u-β)-(m^2-2*(u-β)))-(s*β-v) = -v := by
      rw [hx4]
      have hmβ : m*β = 2*v-s*β := by
        dsimp [m]
        rw [sub_mul, div_mul_cancel₀ _ hβ]
      linear_combination -hmβ
    have hz : (Point.some u v hT+Point.some u v hT) +
        (Point.some u v hT+Point.some u v hT) + Point.some u v hT = 0 := by
      rw [hdouble', hquad]
      apply Point.add_of_Y_eq hx4
      rw [hy4]
      simp [W, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
        RatEllipticCurve.toWeierstrass, WeierstrassCurve.map, WeierstrassCurve.Affine.negY]
    calc
      _ = (Point.some u v hT+Point.some u v hT) +
        (Point.some u v hT+Point.some u v hT) + Point.some u v hT := by module
      _ = 0 := hz

end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1_H2.ReusedContact

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1_H2.ReusedTranslation

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Matrix
open scoped BigOperators Classical
noncomputable section


private abbrev K := AlgebraicClosure ℚ
private abbrev F := Fin 5
private abbrev M := Matrix F F K

private def elementary (i j : F) (c : ℚ) : Matrix F F ℚ :=
  single i j c - single j i c

private def model (E : RatEllipticCurve) : F → M :=
  let e := elementary
  let v : F → Matrix F F ℚ :=
    ![e 0 2 1 + e 2 4 (-E.A) + e 3 4 E.B, e 0 3 1 + e 1 2 1,
      e 0 4 1 + e 2 3 (-1), e 1 3 1 + e 2 4 (-1), e 1 4 1]
  fun i => (v i).map (Rat.castHom K)

private def pencil (E : RatEllipticCurve) (x : F → K) : M :=
  ∑ j, x j • model E j

private noncomputable def embed (E : RatEllipticCurve) :
    (E.toWeierstrass.baseChange K).Point → (F → K)
  | .zero => ![0, 0, 0, 0, 1]
  | .some x y _ => ![1, x, y, x ^ 2, x * y]

private def pfaffians (A : M) : F → K :=
  ![A 1 2 * A 3 4 - A 1 3 * A 2 4 + A 1 4 * A 2 3,
    -(A 0 2 * A 3 4 - A 0 3 * A 2 4 + A 0 4 * A 2 3),
    A 0 1 * A 3 4 - A 0 3 * A 1 4 + A 0 4 * A 1 3,
    -(A 0 1 * A 2 4 - A 0 2 * A 1 4 + A 0 4 * A 1 2),
    A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2]

private def translates (E : RatEllipticCurve) (T : (E.toWeierstrass.baseChange K).Point)
    (L : GL F K) : Prop :=
  ∀ P, ∃ c : K, c ≠ 0 ∧ embed E P ᵥ* L.val = c • embed E (P + T)

private def intertwines (E : RatEllipticCurve) (L C : GL F K) : Prop :=
  ∀ x : F → K, pfaffians (pencil E (x ᵥ* L.val)) = C.val *ᵥ pfaffians (pencil E x)

private def congruence (E : RatEllipticCurve) (L C : GL F K) (r : K) : Prop :=
  ∀ x : F → K, C.valᵀ * pencil E (x ᵥ* L.val) * C.val = r • pencil E x

-- Translation acts on the five embedding coordinates and on the five defining quadrics.
def H1 : Prop :=
  ∀ (E : RatEllipticCurve) (T : (E.toWeierstrass.baseChange K).Point),
    (5 : ℤ) • T = 0 → ∃ L C : GL F K, translates E T L ∧ intertwines E L C

-- The linear skew matrix of syzygies is unique up to scale after a change of basis.
def H2 : Prop :=
  ∀ (E : RatEllipticCurve) (L C : GL F K), intertwines E L C →
    ∃ r : K, congruence E L C r

section
set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma conjugate_pencil {E : RatEllipticCurve} {L C : GL F K} {r t : K}
    (hr : congruence E L C r) (ht : t ^ 2 = r) (x : F → K) :
    (t • (C⁻¹).valᵀ) * pencil E x * (t • (C⁻¹).valᵀ)ᵀ = pencil E (x ᵥ* L.val) := by
  have hC : C.val * (C⁻¹).val = 1 := by
    change (C * C⁻¹).val = 1
    rw [mul_inv_cancel]
    rfl
  have hCt : (C⁻¹).valᵀ * C.valᵀ = 1 := by
    rw [← transpose_mul, hC, transpose_one]
  have h := congrArg (fun m : M => (C⁻¹).valᵀ * m * (C⁻¹).val) (hr x)
  simp only [← Matrix.mul_assoc, hCt, one_mul] at h
  rw [Matrix.mul_assoc _ C.val, hC, mul_one] at h
  rw [h]
  simp only [transpose_smul, transpose_transpose, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [← pow_two, ht]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma act_eq_of_conjugate {E : RatEllipticCurve} {L : GL F K} {B : M}
    (h : ∀ x : F → K, B * pencil E x * Bᵀ = pencil E (x ᵥ* L.val)) :
    (fun i => ∑ j, (L⁻¹).val i j • (B * model E j * Bᵀ)) = model E := by
  funext i
  let x : F → K := fun j => (L⁻¹).val i j
  have hx : x ᵥ* L.val = (1 : M) i := by
    change ((L⁻¹).val * L.val) i = _
    change (L⁻¹ * L).val i = _
    rw [inv_mul_cancel]
    rfl
  have hh := h x
  rw [hx] at hh
  simpa [pencil, x, Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc,
    Matrix.one_apply, Finset.sum_ite_eq', eq_comm] using hh

private abbrev G := GL F K × GL F K

private def lifts (E : RatEllipticCurve) (g : G) : Prop :=
  ∀ x : F → K, g.2.val * pencil E x * g.2.valᵀ = pencil E (x ᵥ* (g.1⁻¹).val)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma gl_mul_inv_val (A : GL F K) : A.val * (A⁻¹).val = 1 := by
  change (A * A⁻¹).val = _
  rw [mul_inv_cancel]
  rfl

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma gl_inv_mul_val (A : GL F K) : (A⁻¹).val * A.val = 1 := by
  change (A⁻¹ * A).val = _
  rw [inv_mul_cancel]
  rfl

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma lifts_mul {E : RatEllipticCurve} {g h : G}
    (hg : lifts E g) (hh : lifts E h) : lifts E (g * h) := by
  intro x
  change (g.2.val * h.2.val) * pencil E x * (g.2.val * h.2.val)ᵀ =
    pencil E (x ᵥ* ((g.1 * h.1)⁻¹).val)
  rw [_root_.mul_inv_rev, Units.val_mul, ← vecMul_vecMul, transpose_mul]
  calc
    _ = g.2.val * (h.2.val * pencil E x * h.2.valᵀ) * g.2.valᵀ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hh, hg]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma lifts_inv {E : RatEllipticCurve} {g : G} (hg : lifts E g) : lifts E g⁻¹ := by
  intro x
  have h := hg (x ᵥ* g.1.val)
  rw [vecMul_vecMul, gl_mul_inv_val, vecMul_one] at h
  change (g.2⁻¹).val * pencil E x * (g.2⁻¹).valᵀ =
    pencil E (x ᵥ* ((g.1⁻¹)⁻¹).val)
  rw [inv_inv, ← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gl_inv_mul_val, one_mul,
    Matrix.mul_assoc, ← transpose_mul, gl_inv_mul_val, transpose_one, mul_one]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma lift_of_congruence {E : RatEllipticCurve} {L C : GL F K} {r : K}
    (hr : congruence E L C r) : ∃ B : GL F K, lifts E (L⁻¹, B) := by
  have hr0 : r ≠ 0 := by
    intro he
    let u : F → K := Pi.single (1 : F) 1
    have hu : pencil E u 0 3 = 1 := by
      have hp : pencil E u = model E 1 := by
        simp [pencil, u, Pi.single_apply, Finset.sum_ite_eq']
      rw [hp]
      norm_num [model, elementary, Matrix.single, Fin.ext_iff]
    have h := hr (u ᵥ* (L⁻¹).val)
    rw [vecMul_vecMul, gl_inv_mul_val, vecMul_one, he, zero_smul] at h
    have hzero := congrArg (fun m : M => (C⁻¹).valᵀ * m * (C⁻¹).val) h
    have hCt : (C⁻¹).valᵀ * C.valᵀ = 1 := by
      rw [← transpose_mul, gl_mul_inv_val, transpose_one]
    simp only [← Matrix.mul_assoc, hCt, one_mul, Matrix.mul_zero, Matrix.zero_mul] at hzero
    rw [Matrix.mul_assoc _ C.val, gl_mul_inv_val, mul_one] at hzero
    rw [hzero, Matrix.zero_apply] at hu
    exact zero_ne_one hu
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq r zero_lt_two
  have ht0 : t ≠ 0 := by
    intro he
    exact hr0 (by simpa [he] using ht.symm)
  let B : M := t • (C⁻¹).valᵀ
  have hB0 : B.det ≠ 0 := by
    change (t • (C⁻¹).valᵀ).det ≠ 0
    rw [Matrix.det_smul, det_transpose]
    exact mul_ne_zero (pow_ne_zero _ ht0) (GeneralLinearGroup.det_ne_zero (C⁻¹))
  refine ⟨GeneralLinearGroup.mkOfDetNeZero B hB0, fun x => ?_⟩
  change B * pencil E x * Bᵀ = pencil E (x ᵥ* ((L⁻¹)⁻¹).val)
  rw [inv_inv]
  exact conjugate_pencil hr ht x

private def projects (E : RatEllipticCurve) (g : G)
    (f : (E.toWeierstrass.baseChange K).Point → (E.toWeierstrass.baseChange K).Point) : Prop :=
  ∀ P, ∃ c : K, c ≠ 0 ∧ embed E P ᵥ* (g.1⁻¹).val = c • embed E (f P)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma projects_mul {E : RatEllipticCurve} {g h : G} {f k}
    (hg : projects E g f) (hh : projects E h k) :
    projects E (g * h) (fun P => f (k P)) := by
  intro P
  obtain ⟨c, hc, hec⟩ := hh P
  obtain ⟨d, hd, hed⟩ := hg (k P)
  refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
  change embed E P ᵥ* ((g.1 * h.1)⁻¹).val = _
  rw [_root_.mul_inv_rev, Units.val_mul, ← vecMul_vecMul, hec, smul_vecMul, hed, smul_smul]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma projects_inv {E : RatEllipticCurve} {g : G} {f k}
    (hg : projects E g f) (hf : ∀ P, f (k P) = P) : projects E g⁻¹ k := by
  intro P
  obtain ⟨c, hc, he⟩ := hg (k P)
  rw [hf P] at he
  have hh := congrArg (fun x : F → K => x ᵥ* g.1.val) he
  rw [vecMul_vecMul, gl_inv_mul_val, vecMul_one, smul_vecMul] at hh
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  change embed E P ᵥ* ((g.1⁻¹)⁻¹).val = _
  rw [inv_inv, hh, smul_smul, inv_mul_cancel₀ hc, one_smul]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma inversion (E : RatEllipticCurve) (h2 : H2) :
    ∃ j : G, lifts E j ∧ projects E j (fun P => -P) := by
  let d : F → K := ![1, 1, -1, 1, -1]
  let e : F → K := ![1, 1, -1, -1, 1]
  have hd : (diagonal d).det ≠ 0 := by
    norm_num [det_diagonal, d, Fin.prod_univ_succ]
  have he : (diagonal e).det ≠ 0 := by
    norm_num [det_diagonal, e, Fin.prod_univ_succ]
  let L := GeneralLinearGroup.mkOfDetNeZero (diagonal d) hd
  let C := GeneralLinearGroup.mkOfDetNeZero (diagonal e) he
  have hpf : intertwines E L C := by
    intro x
    change pfaffians (pencil E (x ᵥ* diagonal d)) = diagonal e *ᵥ pfaffians (pencil E x)
    funext i
    fin_cases i <;>
      norm_num [pfaffians, pencil, model, elementary, Matrix.single, Fin.ext_iff, Fin.sum_univ_succ,
        vecMul_diagonal, mulVec_diagonal, Matrix.smul_apply, smul_eq_mul, d, e] <;> ring
  obtain ⟨r, hr⟩ := h2 E L C hpf
  obtain ⟨B, hB⟩ := lift_of_congruence hr
  refine ⟨(L⁻¹, B), hB, fun P => ?_⟩
  change ∃ c : K, c ≠ 0 ∧ embed E P ᵥ* ((L⁻¹)⁻¹).val = c • embed E (-P)
  rw [inv_inv]
  change ∃ c : K, c ≠ 0 ∧ embed E P ᵥ* diagonal d = c • embed E (-P)
  cases P with
  | zero =>
    refine ⟨-1, by norm_num, ?_⟩
    rw [← WeierstrassCurve.Affine.Point.zero_def, neg_zero]
    funext i
    fin_cases i <;> norm_num [WeierstrassCurve.Affine.Point.zero_def, embed, d, vecMul_diagonal]
  | some x y hy =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [WeierstrassCurve.Affine.Point.neg_some, one_smul]
    funext i
    fin_cases i <;> simp [embed, d, vecMul_diagonal, WeierstrassCurve.Affine.negY,
      RatEllipticCurve.toWeierstrass, WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> ring

end

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 →
    ∀ (E : RatEllipticCurve) (T : (E.toWeierstrass.baseChange K).Point),
      (5 : ℤ) • T = 0 →
      ∃ w : G, w.1.det * w.2.det ^ 2 = 1 ∧
        (fun i => ∑ j, w.1.val i j • (w.2.val * model E j * w.2.valᵀ)) = model E ∧
        projects E w (fun P => P + T) := by
  intro h1 h2
  intro E T hT
  let S := (3 : ℤ) • T
  have hS : (5 : ℤ) • S = 0 := by
    change (5 : ℤ) • ((3 : ℤ) • T) = 0
    rw [zsmul_comm, hT]
    exact zsmul_zero 3
  have hST : S + S = T := by
    change (3 : ℤ) • T + (3 : ℤ) • T = T
    rw [← add_zsmul, show (3 : ℤ) + 3 = 5 + 1 by decide, add_zsmul, hT, zero_add, one_zsmul]
  obtain ⟨L, C, htrans, hpf⟩ := h1 E S hS
  obtain ⟨r, hr⟩ := h2 E L C hpf
  obtain ⟨B, hB⟩ := lift_of_congruence hr
  obtain ⟨j, hj, hjP⟩ := inversion E h2
  let g : G := (L⁻¹, B)
  have hgP : projects E g (fun P => P + S) := by
    intro P
    simpa only [g, inv_inv] using htrans P
  have hgI := projects_inv (k := fun P => P - S) hgP (by intro P; exact sub_add_cancel P S)
  have hjI := projects_inv (k := fun P => -P) hjP (by intro P; exact neg_neg P)
  let w := g * j * g⁻¹ * j⁻¹
  have hw : lifts E w := lifts_mul (lifts_mul (lifts_mul hB hj) (lifts_inv hB)) (lifts_inv hj)
  have hproj : projects E w (fun P => -(-P - S) + S) :=
    projects_mul (projects_mul (projects_mul hgP hjP) hgI) hjI
  have hd (a b : Kˣ) : a * b * a⁻¹ * b⁻¹ = 1 := by
    calc
      _ = (a * a⁻¹) * (b * b⁻¹) := by ac_rfl
      _ = 1 := by simp
  have hdet : w.1.det * w.2.det ^ 2 = 1 := by
    simp only [w, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, map_mul, map_inv]
    rw [hd, hd, one_pow, mul_one]
  have heq := act_eq_of_conjugate (L := w.1⁻¹) hw
  rw [inv_inv] at heq
  refine ⟨w, hdet, heq, fun P => ?_⟩
  have hpoint : -(-P - S) + S = P + T := by
    rw [neg_sub, sub_neg_eq_add, add_comm S P, add_assoc, hST]
  simpa only [hpoint] using hproj P

end

end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1_H2.ReusedTranslation



namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1_H2.ReusedTranslationCongruence

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Matrix
open scoped BigOperators
noncomputable section


private abbrev K := AlgebraicClosure ℚ
private abbrev F := Fin 5
private abbrev M := Matrix F F K

private def elementary (i j : F) (c : ℚ) : Matrix F F ℚ :=
  single i j c - single j i c

private def model (E : RatEllipticCurve) : F → M :=
  let e := elementary
  let v : F → Matrix F F ℚ :=
    ![e 0 2 1 + e 2 4 (-E.A) + e 3 4 E.B, e 0 3 1 + e 1 2 1,
      e 0 4 1 + e 2 3 (-1), e 1 3 1 + e 2 4 (-1), e 1 4 1]
  fun i => (v i).map (Rat.castHom K)

private def pencil (E : RatEllipticCurve) (x : F → K) : M :=
  ∑ j, x j • model E j

private def pfaffians (A : M) : F → K :=
  ![A 1 2 * A 3 4 - A 1 3 * A 2 4 + A 1 4 * A 2 3,
    -(A 0 2 * A 3 4 - A 0 3 * A 2 4 + A 0 4 * A 2 3),
    A 0 1 * A 3 4 - A 0 3 * A 1 4 + A 0 4 * A 1 3,
    -(A 0 1 * A 2 4 - A 0 2 * A 1 4 + A 0 4 * A 1 2),
    A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2]

private def intertwines (E : RatEllipticCurve) (L C : GL F K) : Prop :=
  ∀ x : F → K, pfaffians (pencil E (x ᵥ* L.val)) = C.val *ᵥ pfaffians (pencil E x)

private def congruence (E : RatEllipticCurve) (L C : GL F K) (r : K) : Prop :=
  ∀ x : F → K, C.valᵀ * pencil E (x ᵥ* L.val) * C.val = r • pencil E x

private def linearPencil (N : F → M) (x : F → K) : M :=
  ∑ j, x j • N j

private lemma sum_five {R : Type*} [AddCommMonoid R] (f : F → R) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  <;> rfl

@[simp] private lemma vector_at_0 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 0 = a := rfl

@[simp] private lemma vector_at_1 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 1 = b := rfl

@[simp] private lemma vector_at_2 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 2 = c := rfl

@[simp] private lemma vector_at_3 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 3 = d := rfl

@[simp] private lemma vector_at_4 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 4 = e := rfl

private lemma fin_five (i : F) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  have h : ∀ j : F, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide +kernel
  exact h i

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma pencil_explicit (E : RatEllipticCurve) (x : F → K) :
    pencil E x =
    !![0, 0, x 0, x 1, x 2;
      0, 0, x 1, x 3, x 4;
      -x 0, -x 1, 0, -x 2, -(E.A : K) * x 0 - x 3;
      -x 1, -x 3, x 2, 0, (E.B : K) * x 0;
      -x 2, -x 4, (E.A : K) * x 0 + x 3, -(E.B : K) * x 0, 0] := by
  ext i j
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin_five j with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [pencil, model, elementary, Matrix.single, Fin.ext_iff, sum_five,
      Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail] <;> ring

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma pencil_skew (E : RatEllipticCurve) (x : F → K) :
    (pencil E x)ᵀ = -pencil E x := by
  rw [pencil_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply] <;> ring

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma model_entry (E : RatEllipticCurve) : model E 1 0 3 = 1 := by
  norm_num [model, elementary, Matrix.single, Fin.ext_iff]

private def quadrics (a b : K) (x : F → K) : F → K :=
  ![b * x 0 * x 1 + a * x 0 * x 3 + x 3 ^ 2 - x 4 * x 2,
    x 2 ^ 2 - x 1 * x 3 - a * x 0 * x 1 - b * x 0 ^ 2,
    x 2 * x 3 - x 1 * x 4, x 0 * x 4 - x 1 * x 2, x 1 ^ 2 - x 0 * x 3]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma pfaffians_pencil (E : RatEllipticCurve) (x : F → K) :
    pfaffians (pencil E x) = quadrics E.A E.B x := by
  rw [pencil_explicit]
  funext i
  fin_cases i <;> simp [pfaffians, quadrics] <;> ring

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma pfaffian_kernel (A : M) (hA : Aᵀ = -A) :
    A *ᵥ pfaffians A = 0 := by
  have hs (i j : F) : A i j = -A j i := congrArg (fun M : M => M j i) hA
  have hd (i : F) : A i i = 0 := by
    have h := hs i i
    linear_combination (1 / 2 : K) * h
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, sum_five, pfaffians, hd,
    hs 1 0, hs 2 0, hs 3 0, hs 4 0, hs 2 1, hs 3 1, hs 4 1, hs 3 2, hs 4 2, hs 4 3] <;> ring

private lemma linearPencil_apply (N : F → M) (x : F → K) (i j : F) :
    linearPencil N x i j = x 0 * N 0 i j + (x 1 * N 1 i j +
      (x 2 * N 2 i j + (x 3 * N 3 i j + x 4 * N 4 i j))) := by
  simp [linearPencil, sum_five, Matrix.smul_apply, smul_eq_mul]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma rigid_at_infinity (D : F → M) (hz : D 1 0 3 = 0)
    (hs : ∀ k i j, D k i j = -D k j i)
    (h : ∀ x y z w : K,
      (linearPencil D ![0, x, y, z, w]) *ᵥ
        ![z ^ 2 - w * y, y ^ 2 - x * z, y * z - x * w, -x * y, x ^ 2] = 0) :
    ∀ k : F, k ≠ 0 → D k = 0 := by
  have hd (k i : F) : D k i i = 0 := by
    have hh := hs k i i
    linear_combination (1 / 2 : K) * hh
  have hs10 (k : F) : D k 1 0 = -D k 0 1 := hs k 1 0
  have hs20 (k : F) : D k 2 0 = -D k 0 2 := hs k 2 0
  have hs30 (k : F) : D k 3 0 = -D k 0 3 := hs k 3 0
  have hs40 (k : F) : D k 4 0 = -D k 0 4 := hs k 4 0
  have hs21 (k : F) : D k 2 1 = -D k 1 2 := hs k 2 1
  have hs31 (k : F) : D k 3 1 = -D k 1 3 := hs k 3 1
  have hs41 (k : F) : D k 4 1 = -D k 1 4 := hs k 4 1
  have hs32 (k : F) : D k 3 2 = -D k 2 3 := hs k 3 2
  have hs42 (k : F) : D k 4 2 = -D k 2 4 := hs k 4 2
  have hs43 (k : F) : D k 4 3 = -D k 3 4 := hs k 4 3
  have q1 := congrFun (h 0 0 1 0) (1 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q1
  have q2 := congrFun (h 0 0 1 0) (2 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q2
  have q3 := congrFun (h 0 0 1 0) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q3
  have q4 := congrFun (h 0 0 1 0) (4 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q4
  have q5 := congrFun (h 0 1 0 0) (0 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q5
  have q6 := congrFun (h 0 1 0 0) (2 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q6
  have q7 := congrFun (h 0 1 0 0) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q7
  have q8 := congrFun (h 0 1 0 0) (4 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q8
  have q9 := congrFun (h 1 0 0 0) (0 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q9
  have q10 := congrFun (h 1 0 0 0) (1 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q10
  have q11 := congrFun (h 1 0 0 0) (2 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q11
  have q12 := congrFun (h 1 0 0 0) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q12
  have q13 := congrFun (h 0 0 1 1) (1 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q13
  have q14 := congrFun (h 0 0 1 1) (2 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q14
  have q15 := congrFun (h 0 0 1 1) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q15
  have q16 := congrFun (h 0 0 1 1) (4 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q16
  have q17 := congrFun (h 1 0 0 1) (2 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q17
  have q18 := congrFun (h 0 1 1 1) (1 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q18
  have q19 := congrFun (h 0 1 (-1) 1) (1 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q19
  have q20 := congrFun (h 0 1 0 1) (2 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q20
  have q21 := congrFun (h 0 1 0 1) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q21
  have q22 := congrFun (h 0 1 0 1) (4 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q22
  have q23 := congrFun (h 1 0 0 1) (0 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q23
  have q24 := congrFun (h 1 0 0 1) (1 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q24
  have q25 := congrFun (h 1 0 0 1) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q25
  have q26 := congrFun (h 1 0 0 (-1)) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q26
  have q27 := congrFun (h 1 0 1 0) (0 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q27
  have q28 := congrFun (h 1 0 1 0) (1 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q28
  have q29 := congrFun (h 1 1 0 0) (1 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q29
  have q30 := congrFun (h 1 1 0 0) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q30
  have q31 := congrFun (h 1 1 1 1) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q31
  have q32 := congrFun (h 1 (-1) 1 (-1)) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q32
  have q33 := congrFun (h 0 1 1 0) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q33
  have q34 := congrFun (h 0 1 1 0) (4 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q34
  have q35 := congrFun (h 0 1 (-1) 0) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q35
  have q36 := congrFun (h 0 1 (-1) 0) (4 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q36
  have q37 := congrFun (h 1 0 1 0) (3 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q37
  have q38 := congrFun (h 1 1 0 0) (0 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q38
  have q39 := congrFun (h 1 1 0 0) (2 : F)
  norm_num only [linearPencil_apply, Matrix.mulVec, dotProduct, sum_five, Pi.zero_apply,
    vector_at_0, vector_at_1, vector_at_2, vector_at_3, vector_at_4,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43] at q39
  have d101 : D 1 0 1 = 0 := by
    linear_combination (1 : K) * q1 + (-1 : K) * q4 + (1 : K) * q9 + (-1 : K) * q27
  have d102 : D 1 0 2 = 0 := by
    linear_combination (-1 : K) * q2 + (1 : K) * q4 + (1 : K) * q9 + (1 : K) * q14 + (-1 : K) * q16 + (-1 : K) * q23
  have d103 : D 1 0 3 = 0 := by
    linear_combination (1 : K) * hz
  have d104 : D 1 0 4 = 0 := by
    linear_combination (1 : K) * q9
  have d112 : D 1 1 2 = 0 := by
    linear_combination (1 : K) * hz + (-2 : K) * q3 + (2 : K) * q4 + (1 : K) * q6 + (-1 : K) * q7 + (2 : K) * q8 + (-1 : K) * q9 + (-1 : K) * q10 + (1 : K) * q11 + (1 : K) * q12 + (-1/2 : K) * q25 + (1/2 : K) * q26 + (1 : K) * q27 + (-1 : K) * q28 + (2 : K) * q29 + (-1 : K) * q30 + (-1 : K) * q32 + (1/2 : K) * q33 + (-1/2 : K) * q34 + (-1/2 : K) * q35 + (1/2 : K) * q36 + (1 : K) * q37 + (-1 : K) * q39
  have d113 : D 1 1 3 = 0 := by
    linear_combination (1 : K) * q7 + (-1 : K) * q8 + (1 : K) * q10 + (-1 : K) * q29
  have d114 : D 1 1 4 = 0 := by
    linear_combination (1 : K) * q10
  have d123 : D 1 2 3 = 0 := by
    linear_combination (-1 : K) * q8 + (1 : K) * q10 + (-1 : K) * q12 + (1/2 : K) * q25 + (-1/2 : K) * q26 + (-1 : K) * q29 + (1 : K) * q30 + (-1/2 : K) * q31 + (1/2 : K) * q32
  have d124 : D 1 2 4 = 0 := by
    linear_combination (1 : K) * q11
  have d134 : D 1 3 4 = 0 := by
    linear_combination (1 : K) * q12
  have d201 : D 2 0 1 = 0 := by
    linear_combination (1 : K) * q5
  have d202 : D 2 0 2 = 0 := by
    linear_combination (-1 : K) * q2 + (1 : K) * q14 + (1/2 : K) * q18 + (-1/2 : K) * q19 + (1 : K) * q20
  have d203 : D 2 0 3 = 0 := by
    linear_combination (1 : K) * q1 + (-2 : K) * q3 + (1 : K) * q5 + (2 : K) * q6 + (-1 : K) * q7 + (1 : K) * q8 + (1 : K) * q9 + (-2 : K) * q10 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q16 + (1/2 : K) * q18 + (-1/2 : K) * q19 + (1 : K) * q22 + (1 : K) * q24 + (-1/2 : K) * q25 + (1/2 : K) * q26 + (-1 : K) * q28 + (2 : K) * q29 + (-1 : K) * q30 + (-1 : K) * q32 + (1/2 : K) * q33 + (-1/2 : K) * q34 + (-1/2 : K) * q35 + (1/2 : K) * q36 + (1 : K) * q37 + (-1 : K) * q38 + (-1 : K) * q39
  have d204 : D 2 0 4 = 0 := by
    linear_combination (1 : K) * hz + (-2 : K) * q3 + (1 : K) * q4 + (2 : K) * q6 + (-1 : K) * q7 + (1 : K) * q8 + (-1 : K) * q9 + (-2 : K) * q10 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q16 + (1/2 : K) * q18 + (-1/2 : K) * q19 + (1 : K) * q22 + (1 : K) * q24 + (-1/2 : K) * q25 + (1/2 : K) * q26 + (1 : K) * q27 + (-1 : K) * q28 + (2 : K) * q29 + (-1 : K) * q30 + (-1 : K) * q32 + (1/2 : K) * q33 + (-1/2 : K) * q34 + (-1/2 : K) * q35 + (1/2 : K) * q36 + (1 : K) * q37 + (-1 : K) * q39
  have d212 : D 2 1 2 = 0 := by
    linear_combination (-1 : K) * q6
  have d213 : D 2 1 3 = 0 := by
    linear_combination (-1 : K) * q7
  have d214 : D 2 1 4 = 0 := by
    linear_combination (-1 : K) * q8
  have d223 : D 2 2 3 = 0 := by
    linear_combination (-1 : K) * hz + (2 : K) * q3 + (1 : K) * q7 + (-1 : K) * q8 + (1 : K) * q10 + (-1 : K) * q29 + (1/2 : K) * q31 + (1/2 : K) * q32 + (-1/2 : K) * q33 + (1/2 : K) * q35 + (-1 : K) * q37
  have d224 : D 2 2 4 = 0 := by
    linear_combination (2 : K) * q4 + (-1 : K) * q9 + (1 : K) * q10 + (1 : K) * q27 + (-1 : K) * q28 + (-1/2 : K) * q34 + (1/2 : K) * q36
  have d234 : D 2 3 4 = 0 := by
    linear_combination (-1 : K) * q8 + (1 : K) * q10 + (-1 : K) * q12 + (-1 : K) * q29 + (1 : K) * q30
  have d301 : D 3 0 1 = 0 := by
    linear_combination (-1 : K) * q1
  have d302 : D 3 0 2 = 0 := by
    linear_combination (-1 : K) * q2
  have d303 : D 3 0 3 = 0 := by
    linear_combination (-1 : K) * q3
  have d304 : D 3 0 4 = 0 := by
    linear_combination (-1 : K) * q4
  have d312 : D 3 1 2 = 0 := by
    linear_combination (1/2 : K) * q18 + (1/2 : K) * q19
  have d313 : D 3 1 3 = 0 := by
    linear_combination (1 : K) * hz + (-1 : K) * q3 + (-1 : K) * q7 + (1 : K) * q8 + (-1 : K) * q10 + (1 : K) * q29 + (-1/2 : K) * q31 + (-1/2 : K) * q32 + (1 : K) * q37
  have d314 : D 3 1 4 = 0 := by
    linear_combination (-1 : K) * q4 + (1 : K) * q9 + (-1 : K) * q10 + (-1 : K) * q27 + (1 : K) * q28
  have d323 : D 3 2 3 = 0 := by
    linear_combination (-1 : K) * q1 + (2 : K) * q3 + (-1 : K) * q5 + (-2 : K) * q6 + (2 : K) * q7 + (-1 : K) * q8 + (-1 : K) * q9 + (2 : K) * q10 + (-1 : K) * q11 + (-1 : K) * q12 + (-1 : K) * q16 + (-1/2 : K) * q18 + (1/2 : K) * q19 + (-1 : K) * q22 + (-1 : K) * q24 + (1/2 : K) * q25 + (-1/2 : K) * q26 + (1 : K) * q28 + (-2 : K) * q29 + (1 : K) * q30 + (1 : K) * q32 + (-1 : K) * q33 + (1/2 : K) * q34 + (-1/2 : K) * q36 + (-1 : K) * q37 + (1 : K) * q38 + (1 : K) * q39
  have d324 : D 3 2 4 = 0 := by
    linear_combination (-1 : K) * hz + (2 : K) * q3 + (-1 : K) * q4 + (-2 : K) * q6 + (1 : K) * q7 + (1 : K) * q9 + (2 : K) * q10 + (-1 : K) * q11 + (-1 : K) * q12 + (-1 : K) * q16 + (-1/2 : K) * q18 + (1/2 : K) * q19 + (-1 : K) * q22 + (-1 : K) * q24 + (1/2 : K) * q25 + (-1/2 : K) * q26 + (-1 : K) * q27 + (1 : K) * q28 + (-2 : K) * q29 + (1 : K) * q30 + (1 : K) * q32 + (-1/2 : K) * q33 + (1/2 : K) * q35 + (-1 : K) * q36 + (-1 : K) * q37 + (1 : K) * q39
  have d334 : D 3 3 4 = 0 := by
    linear_combination (-1 : K) * q12 + (1/2 : K) * q31 + (1/2 : K) * q32
  have d401 : D 4 0 1 = 0 := by
    linear_combination (1 : K) * q1 + (-1 : K) * q13
  have d402 : D 4 0 2 = 0 := by
    linear_combination (1 : K) * q2 + (-1 : K) * q14
  have d403 : D 4 0 3 = 0 := by
    linear_combination (1 : K) * q3 + (-1 : K) * q15
  have d404 : D 4 0 4 = 0 := by
    linear_combination (1 : K) * q4 + (-1 : K) * q16
  have d412 : D 4 1 2 = 0 := by
    linear_combination (1 : K) * q6 + (1/2 : K) * q18 + (-1/2 : K) * q19
  have d413 : D 4 1 3 = 0 := by
    linear_combination (1 : K) * q1 + (-1 : K) * q3 + (1 : K) * q5 + (2 : K) * q6 + (1 : K) * q8 + (1 : K) * q9 + (-2 : K) * q10 + (1 : K) * q11 + (1 : K) * q12 + (-1 : K) * q15 + (1 : K) * q16 + (1/2 : K) * q18 + (-1/2 : K) * q19 + (-1 : K) * q21 + (1 : K) * q22 + (1 : K) * q24 + (-1/2 : K) * q25 + (1/2 : K) * q26 + (-1 : K) * q28 + (2 : K) * q29 + (-1 : K) * q30 + (-1 : K) * q32 + (1/2 : K) * q33 + (-1/2 : K) * q34 + (-1/2 : K) * q35 + (1/2 : K) * q36 + (1 : K) * q37 + (-1 : K) * q38 + (-1 : K) * q39
  have d414 : D 4 1 4 = 0 := by
    linear_combination (1 : K) * hz + (-2 : K) * q3 + (2 : K) * q4 + (2 : K) * q6 + (-1 : K) * q7 + (2 : K) * q8 + (-1 : K) * q9 + (-2 : K) * q10 + (1 : K) * q11 + (1 : K) * q12 + (1/2 : K) * q18 + (-1/2 : K) * q19 + (1 : K) * q24 + (-1/2 : K) * q25 + (1/2 : K) * q26 + (1 : K) * q27 + (-1 : K) * q28 + (2 : K) * q29 + (-1 : K) * q30 + (-1 : K) * q32 + (1/2 : K) * q33 + (-1/2 : K) * q34 + (-1/2 : K) * q35 + (1/2 : K) * q36 + (1 : K) * q37 + (-1 : K) * q39
  have d423 : D 4 2 3 = 0 := by
    linear_combination (-1 : K) * q12 + (1/2 : K) * q25 + (1/2 : K) * q26
  have d424 : D 4 2 4 = 0 := by
    linear_combination (-1 : K) * q11 + (1 : K) * q17
  have d434 : D 4 3 4 = 0 := by
    linear_combination (1 : K) * q8 + (-1 : K) * q10 + (1 : K) * q12 + (1 : K) * q29 + (-1 : K) * q30 + (1/2 : K) * q31 + (-1/2 : K) * q32
  intro k hk
  rcases fin_five k with rfl | rfl | rfl | rfl | rfl
  · exact (hk rfl).elim
  all_goals
    ext i j
    rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin_five j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Matrix.zero_apply, hd, hs10, hs20, hs30, hs40, hs21, hs31, hs41, hs32, hs42, hs43, neg_zero,
        d101, d102, d103, d104, d112, d113, d114, d123, d124, d134, d201, d202, d203, d204, d212, d213, d214, d223, d224, d234, d301, d302, d303, d304, d312, d313, d314, d323, d324, d334, d401, d402, d403, d404, d412, d413, d414, d423, d424, d434]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma rigid (a b : K) (D : F → M) (hz : D 1 0 3 = 0)
    (hs : ∀ k i j, D k i j = -D k j i)
    (h : ∀ x : F → K, linearPencil D x *ᵥ quadrics a b x = 0) :
    D = 0 := by
  have hi : ∀ k : F, k ≠ 0 → D k = 0 := by
    apply rigid_at_infinity D hz hs
    intro x y z w
    simpa [quadrics] using h ![0, x, y, z, w]
  have h1 := hi 1 (by decide)
  have h2 := hi 2 (by decide)
  have h3 := hi 3 (by decide)
  have h4 := hi 4 (by decide)
  have hr (x y z w : K) :
      D 0 *ᵥ ![b * x + a * z + z ^ 2 - w * y, y ^ 2 - x * z - a * x - b,
                y * z - x * w, w - x * y, x ^ 2 - z] = 0 := by
    simpa [linearPencil, sum_five, quadrics, h1, h2, h3, h4] using
      h ![1, x, y, z, w]
  have h0 : D 0 = 0 := by
    ext i j
    have q0 : D 0 i 1 * (-b) = 0 := by
      simpa [Matrix.mulVec, dotProduct, sum_five] using congrFun (hr 0 0 0 0) i
    have q1 : D 0 i 1 * (1 - b) = 0 := by
      simpa [Matrix.mulVec, dotProduct, sum_five] using congrFun (hr 0 1 0 0) i
    have q2 := congrFun (hr 0 0 1 0) i
    have q3 := congrFun (hr 0 0 (-1) 0) i
    have q4 := congrFun (hr 0 0 0 1) i
    have q5 := congrFun (hr 0 1 1 0) i
    norm_num [Matrix.mulVec, dotProduct, sum_five] at q2 q3 q4 q5
    have d0 : D 0 i 0 = 0 := by linear_combination (1 / 2 : K) * (q2 + q3 - 2 * q0)
    have d1 : D 0 i 1 = 0 := by linear_combination q1 - q0
    have d2 : D 0 i 2 = 0 := by linear_combination q5 - q2 - d1
    have d3 : D 0 i 3 = 0 := by linear_combination q4 - q0
    have d4 : D 0 i 4 = 0 := by linear_combination (1 + a) * d0 + q0 - q2
    fin_cases j <;> assumption
  funext k
  fin_cases k <;> assumption

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma congruence_of_intertwines (E : RatEllipticCurve) (L C : GL F K)
    (hpf : intertwines E L C) : ∃ r : K, congruence E L C r := by
  let N (j : F) : M := C.valᵀ * pencil E (L.val j) * C.val
  have hlin (x : F → K) :
      linearPencil N x = C.valᵀ * pencil E (x ᵥ* L.val) * C.val := by
    simp only [linearPencil, N, pencil, Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm,
      smul_mul_assoc, Finset.smul_sum, smul_smul, vecMul, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
  have hskew (j : F) : (N j)ᵀ = -N j := by
    simp [N, transpose_mul, pencil_skew, Matrix.mul_assoc]
  let r := N 1 0 3
  let D (k : F) := N k - r • model E k
  have hz : D 1 0 3 = 0 := by
    simp [D, r, Matrix.smul_apply, smul_eq_mul, model_entry]
  have hmodel (j : F) : (model E j)ᵀ = -model E j := by
    have h := pencil_skew E (Pi.single j 1)
    simpa [pencil, Pi.single_apply, Finset.sum_ite_eq'] using h
  have hs (k i j : F) : D k i j = -D k j i := by
    have h : (D k)ᵀ = -D k := by
      simp [D, transpose_sub, transpose_smul, hskew, hmodel, neg_sub, sub_eq_add_neg, add_comm]
    exact congrArg (fun M : M => M j i) h
  have hD (x : F → K) : linearPencil D x = linearPencil N x - r • pencil E x := by
    simp only [linearPencil, D, pencil, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
  have hzero : D = 0 := by
    apply rigid (E.A : K) (E.B : K) D hz hs
    intro x
    rw [hD, ← pfaffians_pencil, Matrix.sub_mulVec, Matrix.smul_mulVec,
      pfaffian_kernel _ (pencil_skew E x), smul_zero, sub_zero, hlin,
      ← mulVec_mulVec, ← hpf x, ← mulVec_mulVec,
      pfaffian_kernel _ (pencil_skew E (x ᵥ* L.val)), mulVec_zero]
  refine ⟨r, fun x => ?_⟩
  have heq := hD x
  rw [hzero, hlin] at heq
  exact sub_eq_zero.mp (by simpa [linearPencil] using heq.symm)

end

end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1_H2.ReusedTranslationCongruence





open Matrix
open scoped BigOperators

namespace ReusedTateAlgebra

variable {K : Type*} [Field K] [CharZero K]
abbrev F := Fin 5
abbrev M (K : Type*) := Matrix F F K

private lemma sum_five {R : Type*} [AddCommMonoid R] (f : F → R) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one] <;> rfl

@[simp] private lemma vector_at_0 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 0 = a := rfl
@[simp] private lemma vector_at_1 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 1 = b := rfl
@[simp] private lemma vector_at_2 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 2 = c := rfl
@[simp] private lemma vector_at_3 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 3 = d := rfl
@[simp] private lemma vector_at_4 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 4 = e := rfl

def trans (b : K) : M K :=
  !![-b, -b^2, -b^3, -b^3, -b^4;
     1-2*b, -b^2+b, -b^3+b^2, b^2, b^3;
     1, b, b^2, b^2, 0;
     2-b, b, 0, 0, 0;
     1, 0, 0, 0, 0]

def transQ (b : K) : M K :=
  !![0, 0, -b^4, -b^5, 0;
     0, 0, -b^4, 0, -b^5;
     0, b^4, 0, 0, 0;
     0, -b^3, -b^3, -b^4, -b^5;
     b^2, 0, b^3, 0, b^4]

def quad (b : K) (v : F → K) : F → K :=
  let u := v 0
  let x := v 1
  let y := v 2
  let z := v 3
  let w := v 4
  ![z^2-w*y-b*x*z+b*u*w-(1-b)*x*w, y^2-x*z+b*u*z+(1-b)*x*y-b*u*y,
    y*z-x*w, u*w-x*y, x^2-u*z]

def shortQuad (a b : K) (v : F → K) : F → K :=
  let u := v 0
  let x := v 1
  let y := v 2
  let z := v 3
  let w := v 4
  ![b*u*x+a*u*z+z^2-w*y, y^2-x*z-a*u*x-b*u^2, y*z-x*w, u*w-x*y, x^2-u*z]

def shift (b : K) : K := ((1-b)^2-4*b)/12

def shortA (b : K) : K := -b*(1-b)/2-3*shift b^2
def shortB (b : K) : K := b^2/4-shift b^3-shortA b*shift b

def coordinateChange (b k : K) : M K :=
  let p := shift b
  let q := -b/2
  let m := (1-b)/2
  !![1, p*k^2, q*k^3, p^2*k^4, p*q*k^5;
     0, k^2, m*k^3, 2*p*k^4, (m*p+q)*k^5;
     0, 0, k^3, 0, p*k^5;
     0, 0, 0, k^4, m*k^5;
     0, 0, 0, 0, k^5]

def quadChange (b k : K) : M K :=
  diagonal ![k^8,k^6,k^7,k^5,k^4] *
  !![1, -shift b, (b-1)/2, -b/2, (b^4-24*b^3+74*b^2+12*b+1)/144;
     0, 1, 0, 0, (b^2+6*b+1)/12;
     0, 0, 1, -shift b, -(b^3-7*b^2-5*b-1)/24;
     0, 0, 0, 1, (b-1)/2;
     0, 0, 0, 0, 1]

set_option maxHeartbeats 1000000 in
theorem trans_quad (b : K) (v : F → K) :
    quad b (v ᵥ* trans b) = transQ b *ᵥ quad b v := by
  funext i
  fin_cases i <;>
    simp [quad, trans, transQ, Matrix.vecMul, Matrix.mulVec, dotProduct, sum_five] <;> ring

set_option maxHeartbeats 1000000 in
theorem change_quad (b k : K) (v : F → K) :
    shortQuad (shortA b*k^4) (shortB b*k^6) (v ᵥ* coordinateChange b k) =
      quadChange b k *ᵥ quad b v := by
  funext i
  fin_cases i <;>
    simp [shortQuad, shortA, shortB, shift, coordinateChange, quadChange, quad, Matrix.vecMul,
      Matrix.mulVec, dotProduct, sum_five, diagonal_mul] <;> ring


def affine (x y : K) : F → K := ![1, x, y, x^2, x*y]

def xadd (b x y : K) : K := b*y/x^2
def yadd (b x y : K) : K := b-(y/x+1-b)*xadd b x y

def factor (b x y : K) : K := -b*x^2-2*b*x-b+2*x^2+x*y+x+y

set_option maxHeartbeats 1200000 in
theorem trans_affine (b x y : K) (hx : x ≠ 0)
    (h : y^2+(1-b)*x*y-b*y-x^3+b*x^2 = 0) :
    affine x y ᵥ* trans b = factor b x y • affine (xadd b x y) (yadd b x y) := by
  let v := affine x y ᵥ* trans b
  have e0 : v 0 = factor b x y := by
    simp [v, affine, trans, vecMul, dotProduct, sum_five, factor] <;> ring
  have e1 : v 1 = factor b x y * xadd b x y := by
    unfold xadd
    rw [← mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero 2 hx)).mpr
    simp [v, affine, trans, vecMul, dotProduct, sum_five, factor]
    linear_combination (-b*(x+1))*h
  have e2 : v 2 = factor b x y * yadd b x y := by
    have hclear : v 2*x-b*factor b x y*x+(y+(1-b)*x)*v 1 = 0 := by
      simp [v, affine, trans, vecMul, dotProduct, sum_five, factor]
      linear_combination b*h
    rw [e1] at hclear
    dsimp [yadd]
    field_simp [hx]
    linear_combination hclear
  have e3 : v 3 = v 1 * xadd b x y := by
    unfold xadd
    rw [← mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero 2 hx)).mpr
    simp [v, affine, trans, vecMul, dotProduct, sum_five]
    linear_combination (-b^2)*h
  have e4 : v 4 = v 2 * xadd b x y := by
    unfold xadd
    rw [← mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero 2 hx)).mpr
    simp [v, affine, trans, vecMul, dotProduct, sum_five]
    linear_combination (-b^3)*h
  change v = _
  funext i
  fin_cases i <;>
    simp [affine, e0, e1, e2, e3, e4, Pi.smul_apply, smul_eq_mul] <;> ring

def transInv (b : K) : M K :=
  !![0, 0, 0, 0, 1;
    0, 0, 0, b⁻¹, (b-2)/b;
    -(b^4)⁻¹, -(b^3)⁻¹, 0, -(b^2)⁻¹, -b⁻¹;
    (b^4)⁻¹, (b^3)⁻¹, (b^2)⁻¹, 0, (b^2)⁻¹;
    -(b^4)⁻¹, 0, -(b^3)⁻¹, 0, 0]

def transQInv (b : K) : M K :=
  !![0, (b^3)⁻¹, 0, 0, (b^2)⁻¹;
    0, 0, (b^4)⁻¹, 0, 0;
    -(b^5)⁻¹, -(b^4)⁻¹, (b^5)⁻¹, (b^4)⁻¹, 0;
    -(b-1)/b^6, (b^5)⁻¹, -(b^6)⁻¹, -(b^5)⁻¹, 0;
    (b^6)⁻¹, 0, -(b^6)⁻¹, -(b^5)⁻¹, 0]

private lemma det_ne_zero_of_mul (A B : M K) (h : A*B = 1) : A.det ≠ 0 := by
  intro hd
  have hh := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one, hd, zero_mul] at hh
  exact zero_ne_one hh

set_option maxHeartbeats 1400000 in
theorem trans_det (b : K) (hb : b ≠ 0) : (trans b).det ≠ 0 := by
  apply det_ne_zero_of_mul _ (transInv b)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [trans, transInv, Matrix.mul_apply, sum_five, Matrix.one_apply, Fin.ext_iff,
      Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;>
    field_simp [hb] <;> ring

set_option maxHeartbeats 1400000 in
theorem transQ_det (b : K) (hb : b ≠ 0) : (transQ b).det ≠ 0 := by
  apply det_ne_zero_of_mul _ (transQInv b)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transQ, transQInv, Matrix.mul_apply, sum_five, Matrix.one_apply, Fin.ext_iff,
      Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;>
    field_simp [hb] <;> ring

end ReusedTateAlgebra
open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine
open scoped Classical

noncomputable section
namespace ReusedTateCoordinates
abbrev K := AlgebraicClosure ℚ
abbrev curve (E : RatEllipticCurve) := E.toWeierstrass.baseChange K

private lemma coefficients (E : RatEllipticCurve) :
    (curve E).a₁ = 0 ∧ (curve E).a₂ = 0 ∧ (curve E).a₃ = 0 ∧
      (curve E).a₄ = (E.A : K) ∧ (curve E).a₆ = (E.B : K) := by
  simp [curve, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
    RatEllipticCurve.toWeierstrass, WeierstrassCurve.map]

theorem equation (E : RatEllipticCurve) {p q : K} (h : (curve E).Nonsingular p q) :
    q^2 = p^3 + (E.A : K)*p + (E.B : K) := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := coefficients E
  have hh := h.1
  rw [WeierstrassCurve.Affine.equation_iff, a1, a2, a3, a4, a6] at hh
  simpa only [zero_mul, mul_zero, add_zero, zero_add] using hh

private lemma negY_short (E : RatEllipticCurve) (p q : K) : (curve E).negY p q = -q := by
  obtain ⟨a1, _, a3, _, _⟩ := coefficients E
  rw [negY, a1, a3]
  ring

theorem add_coords (E : RatEllipticCurve) {p q x y : K}
    {h : (curve E).Nonsingular p q} {h' : (curve E).Nonsingular x y}
    (hn : ¬(p = x ∧ q = -y)) {m : K} (hm : (curve E).slope p x q y = m) :
    ∃ h'' : (curve E).Nonsingular (m^2-p-x) (m*(p-(m^2-p-x))-q),
      Point.some p q h + Point.some x y h' =
        Point.some (m^2-p-x) (m*(p-(m^2-p-x))-q) h'' := by
  have hh : ¬(p = x ∧ q = (curve E).negY x y) := by simpa only [negY_short] using hn
  obtain ⟨a1, a2, _, _, _⟩ := coefficients E
  have hx : (curve E).addX p x ((curve E).slope p x q y) = m^2-p-x := by
    rw [hm, addX, a1, a2]
    ring
  have hy : (curve E).addY p x q ((curve E).slope p x q y) = m*(p-(m^2-p-x))-q := by
    unfold addY negAddY
    rw [negY_short, hx, hm]
    ring
  have hnew := nonsingular_add h h' hh
  rw [hx, hy] at hnew
  refine ⟨hnew, ?_⟩
  rw [Point.add_some hh]
  rw [Point.some.injEq]
  exact ⟨hx, hy⟩

theorem short_tate_parameters (E : RatEllipticCurve) {p q : K}
    (h : (curve E).Nonsingular p q) (hT : (5 : ℤ) • Point.some p q h = 0) :
    ∃ k b : K, k ≠ 0 ∧ b ≠ 0 ∧
      p = (((1-b)^2-4*b)/12)*k^2 ∧ q = (-b/2)*k^3 ∧
      (3*p^2+(E.A : K))/(2*q) = ((1-b)/2)*k := by
  let T := Point.some p q h
  have ht0 : T ≠ 0 := Point.some_ne_zero h
  have hq : q ≠ 0 := by
    intro hz
    have ht2 : (2 : ℤ) • T = 0 := by
      rw [show (2 : ℤ) = 1 + 1 by decide, add_zsmul, one_zsmul]
      exact Point.add_self_of_Y_eq (by rw [negY_short, hz, neg_zero])
    have ht4 : (4 : ℤ) • T = 0 := by
      rw [show (4 : ℤ) = 2 + 2 by decide, add_zsmul, ht2, zero_add]
    apply ht0
    have hh := hT
    change (5 : ℤ) • T = 0 at hh
    rwa [show (5 : ℤ) = 4 + 1 by decide, add_zsmul, ht4, zero_add, one_zsmul] at hh
  let m := (3*p^2+(E.A : K))/(2*q)
  let d := m^2-3*p
  have hqn : q ≠ -q := by
    intro hneg
    apply hq
    linear_combination (1 / 2 : K) * hneg
  have htSlope : (curve E).slope p p q q = m := by
    rw [slope_of_Y_ne rfl (by simpa only [negY_short] using hqn)]
    obtain ⟨a1, a2, _, a4, _⟩ := coefficients E
    rw [negY_short, a1, a2, a4]
    simp only [mul_zero, zero_mul, add_zero, sub_zero]
    congr 1
    ring
  obtain ⟨h2old, ht2⟩ := add_coords E (h := h) (h' := h) (fun hh => hqn hh.2) htSlope
  have hp2 : m^2-p-p = p+d := by dsimp [d]; ring
  have hq2 : m*(p-(m^2-p-p))-q = -m*d-q := by dsimp [d]; ring
  have h2 : (curve E).Nonsingular (p+d) (-m*d-q) := by
    rw [← hq2, ← hp2]
    exact h2old
  have hadd2 : T + T = Point.some (p+d) (-m*d-q) h2 := by
    change Point.some p q h + Point.some p q h = _
    rw [ht2]
    rw [Point.some.injEq]
    exact ⟨hp2, hq2⟩
  have hd : d ≠ 0 := by
    intro hd
    have heq : T + T = -T := by
      rw [hadd2]
      change Point.some _ _ h2 = -Point.some p q h
      rw [Point.neg_some, Point.some.injEq, negY_short]
      simp [hd]
    have ht3 : (3 : ℤ) • T = 0 := by
      rw [show (3 : ℤ) = 1 + 1 + 1 by decide, add_zsmul, add_zsmul, one_zsmul,
        heq, neg_add_cancel]
    have hg : (2 : ℤ) • T = 0 := by
      have hh := hT
      change (5 : ℤ) • T = 0 at hh
      rwa [show (5 : ℤ) = 3 + 2 by decide, add_zsmul, ht3, zero_add] at hh
    apply ht0
    rwa [show (3 : ℤ) = 2 + 1 by decide, add_zsmul, hg, zero_add, one_zsmul] at ht3
  let k := -(2*q)/d
  have hk : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hq)) hd
  let b := d/k^2
  have hb : b ≠ 0 := div_ne_zero hd (pow_ne_zero _ hk)
  have hxne : p ≠ p+d := by
    intro hEq
    apply hd
    linear_combination -hEq
  have hs : (curve E).slope p (p+d) q (-m*d-q) = k-m := by
    rw [slope_of_X_ne hxne]
    dsimp [k]
    rw [show p-(p+d) = -d by ring]
    field_simp [hd]
    ring
  obtain ⟨h3, hadd3⟩ := add_coords E (h := h) (h' := h2) (fun hh => hxne hh.1) hs
  have hsum : (T + (T + T)) + (T + T) = 0 := by
    change (5 : ℤ) • T = 0 at hT
    simpa only [show (5 : ℤ) = (1 + (1 + 1)) + (1 + 1) by decide, add_zsmul, one_zsmul] using hT
  have hneg : T + (T + T) = -(T + T) := eq_neg_of_add_eq_zero_left hsum
  rw [hadd2] at hneg
  change Point.some p q h + Point.some _ _ h2 = _ at hneg
  rw [hadd3, Point.neg_some] at hneg
  rw [Point.some.injEq] at hneg
  have hx := hneg.1
  have hbEq : b*k^2 = d := by dsimp [b]; field_simp
  have hkEq : k*d = -(2*q) := by dsimp [k]; field_simp
  have he : k*(k-2*m) = d := by
    dsimp [d] at hx ⊢
    linear_combination hx
  have hm : m = ((1-b)/2)*k := by
    apply mul_left_cancel₀ hk
    linear_combination (-1/2 : K)*he + (1/2 : K)*hbEq
  have hp : p = (((1-b)^2-4*b)/12)*k^2 := by
    have hmsq := congrArg (fun x : K => x^2) hm
    dsimp [d] at hbEq
    linear_combination (1/3 : K)*hmsq + (1/3 : K)*hbEq
  refine ⟨k, b, hk, hb, hp, ?_, hm⟩
  linear_combination (1/2 : K)*hkEq + (k/2)*hbEq

end ReusedTateCoordinates

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1_H2.ReusedTranslationBasis

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Matrix
open scoped BigOperators Classical

private abbrev K := AlgebraicClosure ℚ
private abbrev F := Fin 5
private abbrev M := Matrix F F K

private def elementary (i j : F) (c : ℚ) : Matrix F F ℚ :=
  single i j c - single j i c

private def model (E : RatEllipticCurve) : F → M :=
  let e := elementary
  let v : F → Matrix F F ℚ :=
    ![e 0 2 1 + e 2 4 (-E.A) + e 3 4 E.B, e 0 3 1 + e 1 2 1,
      e 0 4 1 + e 2 3 (-1), e 1 3 1 + e 2 4 (-1), e 1 4 1]
  fun i => (v i).map (Rat.castHom K)

private def pencil (E : RatEllipticCurve) (x : F → K) : M :=
  ∑ j, x j • model E j

private noncomputable def embed (E : RatEllipticCurve) :
    (E.toWeierstrass.baseChange K).Point → (F → K)
  | .zero => ![0, 0, 0, 0, 1]
  | .some x y _ => ![1, x, y, x ^ 2, x * y]

private def pfaffians (A : M) : F → K :=
  ![A 1 2 * A 3 4 - A 1 3 * A 2 4 + A 1 4 * A 2 3,
    -(A 0 2 * A 3 4 - A 0 3 * A 2 4 + A 0 4 * A 2 3),
    A 0 1 * A 3 4 - A 0 3 * A 1 4 + A 0 4 * A 1 3,
    -(A 0 1 * A 2 4 - A 0 2 * A 1 4 + A 0 4 * A 1 2),
    A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2]

private def translates (E : RatEllipticCurve) (T : (E.toWeierstrass.baseChange K).Point)
    (L : GL F K) : Prop :=
  ∀ P, ∃ c : K, c ≠ 0 ∧ embed E P ᵥ* L.val = c • embed E (P + T)

private def intertwines (E : RatEllipticCurve) (L C : GL F K) : Prop :=
  ∀ x : F → K, pfaffians (pencil E (x ᵥ* L.val)) = C.val *ᵥ pfaffians (pencil E x)

private lemma sum_five {R : Type*} [AddCommMonoid R] (f : F → R) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  <;> rfl

@[simp] private lemma vector_at_0 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 0 = a := rfl

@[simp] private lemma vector_at_1 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 1 = b := rfl

@[simp] private lemma vector_at_2 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 2 = c := rfl

@[simp] private lemma vector_at_3 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 3 = d := rfl

@[simp] private lemma vector_at_4 {R : Type*} (a b c d e : R) :
    (![a, b, c, d, e] : F → R) 4 = e := rfl

private lemma fin_five (i : F) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  have h : ∀ j : F, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide +kernel
  exact h i

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma pencil_explicit (E : RatEllipticCurve) (x : F → K) :
    pencil E x =
    !![0, 0, x 0, x 1, x 2;
      0, 0, x 1, x 3, x 4;
      -x 0, -x 1, 0, -x 2, -(E.A : K) * x 0 - x 3;
      -x 1, -x 3, x 2, 0, (E.B : K) * x 0;
      -x 2, -x 4, (E.A : K) * x 0 + x 3, -(E.B : K) * x 0, 0] := by
  ext i j
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin_five j with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [pencil, model, elementary, Matrix.single, Fin.ext_iff, sum_five,
      Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail] <;> ring
private def quadrics (a b : K) (x : F → K) : F → K :=
  ![b * x 0 * x 1 + a * x 0 * x 3 + x 3 ^ 2 - x 4 * x 2,
    x 2 ^ 2 - x 1 * x 3 - a * x 0 * x 1 - b * x 0 ^ 2,
    x 2 * x 3 - x 1 * x 4, x 0 * x 4 - x 1 * x 2, x 1 ^ 2 - x 0 * x 3]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 3000000 in
private lemma pfaffians_pencil (E : RatEllipticCurve) (x : F → K) :
    pfaffians (pencil E x) = quadrics E.A E.B x := by
  rw [pencil_explicit]
  funext i
  fin_cases i <;> simp [pfaffians, quadrics] <;> ring

open ReusedTateAlgebra
open WeierstrassCurve.Affine

private def sx (b k x : K) := (shift b + x) * k^2
private def sy (b k x y : K) := (-b/2 + (1-b)/2*x + y)*k^3

private lemma transform_affine (b k x y : K) :
    affine x y ᵥ* coordinateChange b k = affine (sx b k x) (sy b k x y) := by
  funext i
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
    simp [affine, coordinateChange, sx, sy, Matrix.vecMul, dotProduct, sum_five,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.vecHead, Matrix.vecTail] <;> ring

private def infinity : F → K := ![0,0,0,0,1]

private lemma transform_infinity (b k : K) :
    infinity ᵥ* coordinateChange b k = k^5 • infinity := by
  funext i
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
    simp [infinity, coordinateChange, Matrix.vecMul, dotProduct, sum_five,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail, Pi.smul_apply, smul_eq_mul]

private lemma tate_zero (b : K) : infinity ᵥ* ReusedTateAlgebra.trans b = affine 0 0 := by
  funext i
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [infinity, ReusedTateAlgebra.trans, affine, Matrix.vecMul, dotProduct, sum_five,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]

private lemma tate_torsion (b : K) : affine 0 0 ᵥ* ReusedTateAlgebra.trans b = (-b) • affine b (b^2) := by
  funext i
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [ReusedTateAlgebra.trans, affine, Matrix.vecMul, dotProduct, sum_five, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail] <;> ring

private lemma tate_neg_torsion (b : K) : affine 0 b ᵥ* ReusedTateAlgebra.trans b = (-b^4) • infinity := by
  funext i
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [infinity, ReusedTateAlgebra.trans, affine, Matrix.vecMul, dotProduct, sum_five, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail] <;> ring

private lemma coordinate_det (b k : K) (hk : k ≠ 0) : (coordinateChange b k).det ≠ 0 := by
  have hu : (coordinateChange b k).IsUpperTriangular := by
    intro i j h
    rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin_five j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exfalso; revert h; decide
      | norm_num [coordinateChange, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]
  rw [Matrix.det_of_isUpperTriangular hu]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [coordinateChange, hk, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]

private lemma quad_det (b k : K) (hk : k ≠ 0) : (quadChange b k).det ≠ 0 := by
  have hu : (quadChange b k).IsUpperTriangular := by
    intro i j h
    rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin_five j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exfalso; revert h; decide
      | norm_num [quadChange, Matrix.diagonal_mul, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]
  rw [Matrix.det_of_isUpperTriangular hu]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [quadChange, Matrix.diagonal_mul, hk, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]

private lemma move_row {D U : GL F K} {v w p q : F → K} {a b c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hv : v ᵥ* D.val = a • p) (hw : w ᵥ* D.val = b • q) (h : v ᵥ* U.val = c • w) :
    ∃ t : K, t ≠ 0 ∧ p ᵥ* (D⁻¹*U*D).val = t • q := by
  let L := D⁻¹*U*D
  have hh : D.val * L.val = U.val * D.val := by
    change (D * (D⁻¹ * U * D)).val = (U * D).val
    rw [← mul_assoc D, ← mul_assoc D, mul_inv_cancel, one_mul]
  have he : a • (p ᵥ* L.val) = (c*b) • q := by
    rw [← smul_vecMul, ← hv, vecMul_vecMul, hh, ← vecMul_vecMul, h, smul_vecMul, hw, smul_smul]
  refine ⟨a⁻¹*(c*b), mul_ne_zero (inv_ne_zero ha) (mul_ne_zero hc hb), ?_⟩
  have hh' := congrArg (fun u : F → K => a⁻¹ • u) he
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using hh'

set_option maxHeartbeats 1000000 in
private lemma geometric_translation (E : RatEllipticCurve) (b k : K)
    (hb : b ≠ 0) (hk : k ≠ 0) (hA : (E.A : K) = shortA b*k^4)
    (hB : (E.B : K) = shortB b*k^6)
    (hT : (ReusedTateCoordinates.curve E).Nonsingular (sx b k 0) (sy b k 0 0)) :
    let D := GeneralLinearGroup.mkOfDetNeZero (coordinateChange b k) (coordinate_det b k hk)
    let U := GeneralLinearGroup.mkOfDetNeZero (ReusedTateAlgebra.trans b) (trans_det b hb)
    translates E (Point.some _ _ hT) (D⁻¹*U*D) := by
  dsimp only
  intro P
  let D := GeneralLinearGroup.mkOfDetNeZero (coordinateChange b k) (coordinate_det b k hk)
  let U := GeneralLinearGroup.mkOfDetNeZero (ReusedTateAlgebra.trans b) (trans_det b hb)
  let T := Point.some (sx b k 0) (sy b k 0 0) hT
  change ∃ c : K, c ≠ 0 ∧ embed E P ᵥ* (D⁻¹*U*D).val = c • embed E (P+T)
  have h0 : infinity ᵥ* D.val = k^5 • embed E 0 := transform_infinity b k
  have ha (x y : K) (h : (ReusedTateCoordinates.curve E).Nonsingular (sx b k x) (sy b k x y)) :
      affine x y ᵥ* D.val = (1 : K) • embed E (Point.some _ _ h) := by
    rw [one_smul]
    exact transform_affine b k x y
  cases P with
  | zero =>
    change ∃ c : K, c ≠ 0 ∧ embed E 0 ᵥ* _ = c • embed E (0+T)
    rw [zero_add]
    exact move_row (pow_ne_zero _ hk) one_ne_zero one_ne_zero h0 (ha 0 0 hT)
      (by rw [one_smul]; exact tate_zero b)
  | some X Y H =>
    let x := X/k^2 - shift b
    let y := Y/k^3 + b/2 - (1-b)/2*x
    have hx : sx b k x = X := by
      dsimp [sx, x]
      field_simp [hk] <;> ring
    have hy : sy b k x y = Y := by
      dsimp only [sy, y]
      field_simp [hk] <;> ring
    have hp : (ReusedTateCoordinates.curve E).Nonsingular (sx b k x) (sy b k x y) := by
      simpa only [hx, hy] using H
    have hP : Point.some X Y H = Point.some (sx b k x) (sy b k x y) hp := by
      rw [Point.some.injEq]
      exact ⟨hx.symm, hy.symm⟩
    rw [hP]
    have heq := ReusedTateCoordinates.equation E hp
    rw [hA, hB] at heq
    have htate : y^2+(1-b)*x*y-b*y-x^3+b*x^2 = 0 := by
      apply (mul_eq_zero.mp (show (y^2+(1-b)*x*y-b*y-x^3+b*x^2)*k^6 = 0 by
        simp only [sx, sy, shortB, shortA, shift] at heq
        linear_combination heq)).resolve_right (pow_ne_zero _ hk)
    by_cases hxn : x = 0
    · have hycases : y = 0 ∨ y = b := by
        have hh : y*(y-b)=0 := by rw [hxn] at htate; linear_combination htate
        exact (mul_eq_zero.mp hh).imp_right sub_eq_zero.mp
      rcases hycases with hyz | hyb
      · have hleft : Point.some (sx b k x) (sy b k x y) hp = T := by
          change Point.some _ _ hp = Point.some _ _ hT
          rw [Point.some.injEq, hxn, hyz]
          exact ⟨rfl, rfl⟩
        rw [hleft]
        have hslope : (ReusedTateCoordinates.curve E).slope (sx b k 0) (sx b k 0)
            (sy b k 0 0) (sy b k 0 0) = (1-b)/2*k := by
          have hnonneg : sy b k 0 0 ≠ -(sy b k 0 0) := by
            intro hh
            have hz : b*k^3 = 0 := by dsimp [sy] at hh; linear_combination -hh
            exact (mul_ne_zero hb (pow_ne_zero _ hk)) hz
          rw [slope_of_Y_ne rfl (by simpa only [ReusedTateCoordinates.negY_short] using hnonneg)]
          obtain ⟨a1, a2, _, a4, _⟩ := ReusedTateCoordinates.coefficients E
          rw [ReusedTateCoordinates.negY_short, a1, a2, a4, hA]
          dsimp [sx, sy, shortA]
          field_simp [hb, hk] <;> ring
        obtain ⟨h2, hh⟩ := ReusedTateCoordinates.add_coords E (h := hT) (h' := hT)
          (fun h => by
            have hz : b*k^3 = 0 := by have hy := h.2; dsimp [sy] at hy; linear_combination -hy
            exact (mul_ne_zero hb (pow_ne_zero _ hk)) hz) hslope
        have h2x : ((1-b)/2*k)^2-sx b k 0-sx b k 0 = sx b k b := by
          unfold sx shift
          ring
        have h2y :
            ((1-b)/2*k)*(sx b k 0-(((1-b)/2*k)^2-sx b k 0-sx b k 0))-sy b k 0 0 =
              sy b k b (b^2) := by
          rw [h2x]
          unfold sx sy
          ring
        have h2' : (ReusedTateCoordinates.curve E).Nonsingular (sx b k b) (sy b k b (b^2)) := by
          rw [← h2y, ← h2x]
          exact h2
        have hsum : T+T = Point.some _ _ h2' := by
          change Point.some _ _ hT + Point.some _ _ hT = _
          rw [hh, Point.some.injEq]
          exact ⟨h2x, h2y⟩
        rw [hsum]
        exact move_row one_ne_zero one_ne_zero (neg_ne_zero.mpr hb)
          (ha 0 0 hT) (ha b (b^2) h2') (tate_torsion b)
      · have hn : (ReusedTateCoordinates.curve E).Nonsingular (sx b k 0) (sy b k 0 b) := by
          simpa only [hxn, hyb] using hp
        have hleft : Point.some (sx b k x) (sy b k x y) hp = Point.some _ _ hn := by
          rw [Point.some.injEq, hxn, hyb]
          exact ⟨rfl, rfl⟩
        rw [hleft]
        have hsum : Point.some _ _ hn + T = 0 := by
          change Point.some _ _ hn + Point.some _ _ hT = 0
          apply Point.add_of_Y_eq rfl
          rw [ReusedTateCoordinates.negY_short]
          unfold sy
          ring
        rw [hsum]
        exact move_row one_ne_zero (pow_ne_zero _ hk) (neg_ne_zero.mpr (pow_ne_zero _ hb))
          (ha 0 b hn) h0 (tate_neg_torsion b)
    · have hxx : sx b k x ≠ sx b k 0 := by
        intro h
        have hm : x*k^2 = 0 := by unfold sx at h; linear_combination h
        exact (mul_ne_zero hxn (pow_ne_zero _ hk)) hm
      let m := (y/x+(1-b)/2)*k
      have hs : (ReusedTateCoordinates.curve E).slope (sx b k x) (sx b k 0) (sy b k x y)
          (sy b k 0 0) = m := by
        rw [slope_of_X_ne hxx]
        dsimp [sx, sy, m]
        field_simp [hxn, hxx, hk] <;> ring
      obtain ⟨h3, hh⟩ := ReusedTateCoordinates.add_coords E (h := hp) (h' := hT)
        (fun h => hxx h.1) hs
      have h3x : m^2-sx b k x-sx b k 0 = sx b k (xadd b x y) := by
        have hlam : (y/x)*x = y := div_mul_cancel₀ _ hxn
        have hnew : xadd b x y*x^2 = b*y := div_mul_cancel₀ _ (pow_ne_zero 2 hxn)
        apply mul_right_cancel₀ (pow_ne_zero 2 hxn)
        dsimp only [m, sx, shift]
        linear_combination k^2*htate + (k^2*((y/x)*x+y+(1-b)*x))*hlam - k^2*hnew
      have h3y : m*(sx b k x-(m^2-sx b k x-sx b k 0))-sy b k x y =
          sy b k (xadd b x y) (yadd b x y) := by
        rw [h3x]
        dsimp [m, sx, sy, yadd]
        field_simp [hxn] <;> ring
      have h3' : (ReusedTateCoordinates.curve E).Nonsingular (sx b k (xadd b x y))
          (sy b k (xadd b x y) (yadd b x y)) := by
        rw [← h3y, ← h3x]
        exact h3
      have hsum : Point.some _ _ hp + T = Point.some _ _ h3' := by
        change Point.some _ _ hp + Point.some _ _ hT = _
        rw [hh, Point.some.injEq]
        exact ⟨h3x, h3y⟩
      rw [hsum]
      have ht := trans_affine b x y hxn htate
      have hf : factor b x y ≠ 0 := by
        intro hf
        rw [hf, zero_smul] at ht
        change affine x y ᵥ* U.val = 0 at ht
        have eq := congrArg (fun v : F → K => v ᵥ* (U⁻¹).val) ht
        rw [vecMul_vecMul, show U.val * (U⁻¹).val = 1 from congrArg Units.val (mul_inv_cancel U),
          vecMul_one, zero_vecMul] at eq
        exact one_ne_zero (congrFun eq 0)
      exact move_row one_ne_zero one_ne_zero hf (ha x y hp) (ha _ _ h3') ht

set_option maxHeartbeats 1000000 in
private lemma exists_projective_change (E : RatEllipticCurve) (b k : K)
    (hb : b ≠ 0) (hk : k ≠ 0) (hA : (E.A : K) = shortA b*k^4)
    (hB : (E.B : K) = shortB b*k^6)
    (hT : (ReusedTateCoordinates.curve E).Nonsingular (sx b k 0) (sy b k 0 0)) :
    ∃ L C : GL F K, translates E (Point.some _ _ hT) L ∧ intertwines E L C := by
  let D := GeneralLinearGroup.mkOfDetNeZero (coordinateChange b k) (coordinate_det b k hk)
  let U := GeneralLinearGroup.mkOfDetNeZero (ReusedTateAlgebra.trans b) (trans_det b hb)
  let Q := GeneralLinearGroup.mkOfDetNeZero (quadChange b k) (quad_det b k hk)
  let V := GeneralLinearGroup.mkOfDetNeZero (transQ b) (transQ_det b hb)
  let L := D⁻¹*U*D
  let C := Q*V*Q⁻¹
  refine ⟨L, C, geometric_translation E b k hb hk hA hB hT, ?_⟩
  have hq (x : F → K) :
      pfaffians (pencil E (x ᵥ* D.val)) = Q.val *ᵥ quad b x := by
    rw [pfaffians_pencil, hA, hB]
    exact change_quad b k x
  intro v
  let x := v ᵥ* (D⁻¹).val
  have hx : x ᵥ* D.val = v := by
    rw [show x = v ᵥ* (D⁻¹).val from rfl, vecMul_vecMul,
      show (D⁻¹).val * D.val = 1 from congrArg Units.val (inv_mul_cancel D), vecMul_one]
  have hv : v ᵥ* L.val = (x ᵥ* U.val) ᵥ* D.val := by
    simp only [x, L, Units.val_mul, vecMul_vecMul, Matrix.mul_assoc]
  calc
    _ = Q.val *ᵥ quad b (x ᵥ* U.val) := by rw [hv, hq]
    _ = Q.val *ᵥ V.val *ᵥ quad b x := by
      rw [show quad b (x ᵥ* U.val) = V.val *ᵥ quad b x from trans_quad b x]
    _ = C.val *ᵥ pfaffians (pencil E v) := by
      rw [← hx, hq]
      change _ = (Q.val * V.val * (Q⁻¹).val) *ᵥ (Q.val *ᵥ quad b x)
      simp only [mulVec_mulVec]
      rw [Matrix.mul_assoc (Q.val * V.val),
        show (Q⁻¹).val * Q.val = 1 from congrArg Units.val (inv_mul_cancel Q), mul_one]

set_option maxHeartbeats 1500000 in
private lemma all_translations :
    ∀ (E : RatEllipticCurve) (T : (E.toWeierstrass.baseChange K).Point),
      (5 : ℤ) • T = 0 → ∃ L C : GL F K, translates E T L ∧ intertwines E L C := by
  intro E T hT
  cases T with
  | zero =>
    refine ⟨1, 1, ?_, ?_⟩
    · intro P
      refine ⟨1, one_ne_zero, ?_⟩
      change embed E P ᵥ* (1 : M) = 1 • embed E (P+0)
      rw [vecMul_one, add_zero, one_smul]
    · intro x
      change pfaffians (pencil E (x ᵥ* (1 : M))) = 1 *ᵥ pfaffians (pencil E x)
      rw [vecMul_one, one_mulVec]
  | some p q h =>
    obtain ⟨k, b, hk, hb, hp, hq, hm⟩ := ReusedTateCoordinates.short_tate_parameters E h hT
    have hq0 : q ≠ 0 := by
      rw [hq]
      exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hb) two_ne_zero) (pow_ne_zero _ hk)
    have hA : (E.A : K) = shortA b*k^4 := by
      have hh := (div_eq_iff (mul_ne_zero two_ne_zero hq0)).mp hm
      rw [hp, hq] at hh
      unfold shortA shift
      linear_combination hh
    have hB : (E.B : K) = shortB b*k^6 := by
      have hh := ReusedTateCoordinates.equation E h
      rw [hp, hq, hA] at hh
      unfold shortB shift
      linear_combination -hh
    have hpx : sx b k 0 = p := by
      rw [hp]
      simp [sx, shift]
    have hqy : sy b k 0 0 = q := by
      rw [hq]
      simp [sy]
    have h' : (ReusedTateCoordinates.curve E).Nonsingular (sx b k 0) (sy b k 0 0) := by
      simpa only [hpx, hqy] using h
    have hh : Point.some p q h = Point.some _ _ h' := by
      rw [Point.some.injEq]
      exact ⟨hpx.symm, hqy.symm⟩
    rw [hh]
    exact exists_projective_change E b k hb hk hA hB h'

end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1_H2.ReusedTranslationBasis

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1_H2
noncomputable section

open Matrix EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine Polynomial
open scoped BigOperators Classical

private def affineRow {K : Type} [Field K] (x y : K) : Fin 5 → K :=
  ![1, x, y, x ^ 2, x * y]

private abbrev Qbar := AlgebraicClosure ℚ
private abbrev CurvePoint (E : RatEllipticCurve) := (E.toWeierstrass.baseChange Qbar).Point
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


private def preservesPoints (E : RatEllipticCurve) (g : G5 Qbar) : Prop :=
  ∀ P : CurvePoint E, ∃ Q : CurvePoint E,
    ∃ c : Qbar, c ≠ 0 ∧ embedE E P ᵥ* g.1⁻¹.1 = c • embedE E Q

private def translates (E : RatEllipticCurve) (g : G5 Qbar) (T : CurvePoint E) : Prop :=
  ∀ P : CurvePoint E, ∃ c : Qbar, c ≠ 0 ∧ embedE E P ᵥ* g.1⁻¹.1 = c • embedE E (P + T)

private def fixesOrigin (E : RatEllipticCurve) (g : G5 Qbar) : Prop :=
  ∃ c : Qbar, c ≠ 0 ∧ embedE E 0 ᵥ* g.1⁻¹.1 = c • embedE E 0

/-- The image of the origin can be reached by a translation in the same stabilizer. -/
def H1 : Prop :=
  ∀ (E : RatEllipticCurve) (g : G5 Qbar), specialLinear g → act g (model E) = model E →
    preservesPoints E g →
    ∃ (h : G5 Qbar) (T : CurvePoint E),
      specialLinear h ∧ act h (model E) = model E ∧ translates E h T ∧
      ∃ c : Qbar, c ≠ 0 ∧ embedE E 0 ᵥ* g.1⁻¹.1 = c • embedE E T

/-- An origin-preserving projectivity acts diagonally in the short Weierstrass basis. -/
def H2 : Prop :=
  ∀ (E : RatEllipticCurve) (g : G5 Qbar), preservesPoints E g → fixesOrigin E g →
    ∃ (d x y : Qbar), d ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ y ^ 2 = x ^ 3 ∧
      g.1.1 = diagonal ![d, d / x, d / y, d / x ^ 2, d / (x * y)]

private lemma act_one (v : F5 → M5 Qbar) : act 1 v = v := by
  funext i
  simp [act, Matrix.one_apply]

private lemma act_mul (g h : G5 Qbar) (v : F5 → M5 Qbar) :
    act (g * h) v = act g (act h v) := by
  funext i
  dsimp only [act]
  simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Matrix.mul_apply,
    Matrix.transpose_mul, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum,
    smul_mul_assoc, mul_smul_comm, smul_smul, Finset.sum_smul, Matrix.mul_assoc]
  rw [Finset.sum_comm]

private lemma det_quot {g h : G5 Qbar} (hg : specialLinear g) (hh : specialLinear h) :
    specialLinear (h⁻¹ * g) := by
  dsimp [specialLinear] at *
  simp only [map_mul, map_inv, mul_pow, inv_pow]
  calc
    h.1.det⁻¹ * g.1.det * ((h.2.det⁻¹) ^ 2 * g.2.det ^ 2) =
        (h.1.det * h.2.det ^ 2)⁻¹ * (g.1.det * g.2.det ^ 2) := by
          rw [_root_.mul_inv_rev, inv_pow, mul_comm (h.2.det ^ 2)⁻¹ h.1.det⁻¹]
          simp only [mul_assoc]
          rw [mul_left_comm (g.1.det)]
    _ = 1 := by simp [hh, hg]

private lemma diagonal_ne {A : GL F5 Qbar} {a : F5 → Qbar}
    (h : A.1 = diagonal a) (i : F5) : a i ≠ 0 := by
  intro hz
  have e := congrArg (fun M : M5 Qbar => M i i) A.mul_inv
  change (A.1 * A⁻¹.1) i i = (1 : M5 Qbar) i i at e
  simpa [h, Matrix.diagonal_mul, hz] using e

private def shape (k : Fin 4) : M5 Qbar :=
  ![wedge 0 3 1 + wedge 1 2 1, wedge 0 4 1 + wedge 2 3 (-1),
    wedge 1 3 1 + wedge 2 4 (-1), wedge 1 4 1] k

private lemma model_shape (E : RatEllipticCurve) (k : Fin 4) :
    model E k.succ = shape k := by
  have wedge_map (i j : F5) (x : ℚ) :
      (wedge i j x).map (Rat.cast : ℚ → Qbar) = wedge i j (x : Qbar) := by
    ext r s
    simp [wedge, Matrix.single]
    split_ifs <;> simp
  have add_map (U V : M5 ℚ) :
      (U + V).map (Rat.cast : ℚ → Qbar) =
        U.map (Rat.cast : ℚ → Qbar) + V.map (Rat.cast : ℚ → Qbar) := by
    ext i j
    simp
  fin_cases k <;> simp [model, shape, add_map, wedge_map]

private lemma diagonal_intertwiner (B C : M5 Qbar) (a : F5 → Qbar)
    (ha : ∀ i, a i ≠ 0)
    (h : ∀ k : Fin 4, a k.succ • (B * shape k) = shape k * C) :
    B = diagonal (fun i => B i i) := by
  have c34 : C 3 4 = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul, eq_comm] using congrFun (congrFun (h 0) 0) 4
  have c24 : C 2 4 = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul, eq_comm] using congrFun (congrFun (h 0) 1) 4
  have c14 : C 1 4 = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul, eq_comm] using congrFun (congrFun (h 0) 2) 4
  have b43 : B 4 3 = 0 := by
    have e := congrFun (congrFun (h 0) 4) 0
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul] at e
    exact e.resolve_left (ha 1)
  have b42 : B 4 2 = 0 := by
    have e := congrFun (congrFun (h 0) 4) 1
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul] at e
    exact e.resolve_left (ha 1)
  have b41 : B 4 1 = 0 := by
    have e := congrFun (congrFun (h 0) 4) 2
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul] at e
    exact e.resolve_left (ha 1)
  have b40 : B 4 0 = 0 := by
    have e := congrFun (congrFun (h 0) 4) 3
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul] at e
    exact e.resolve_left (ha 1)
  have c41 : C 4 1 = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul, eq_comm] using congrFun (congrFun (h 1) 0) 1
  have b14 : B 1 4 = 0 := by
    have e := congrFun (congrFun (h 1) 1) 0
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul] at e
    exact e.resolve_left (ha 2)
  have b13 : B 1 3 = 0 := by
    have e := congrFun (congrFun (h 1) 1) 2
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul] at e
    exact e.resolve_left (ha 2)
  have b12 : B 1 2 = 0 := by
    have e := congrFun (congrFun (h 1) 1) 3
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul] at e
    exact e.resolve_left (ha 2)
  have b10 : B 1 0 = 0 := by
    have e := congrFun (congrFun (h 1) 1) 4
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul] at e
    exact e.resolve_left (ha 2)
  have b03 : B 0 3 = 0 := by
    have e := congrFun (congrFun (h 2) 0) 1
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul] at e
    exact e.resolve_left (ha 3)
  have b04 : B 0 4 = 0 := by
    have e := congrFun (congrFun (h 2) 0) 2
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul] at e
    exact e.resolve_left (ha 3)
  have b01 : B 0 1 = 0 := by
    have e := congrFun (congrFun (h 2) 0) 3
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul] at e
    exact e.resolve_left (ha 3)
  have b02 : B 0 2 = 0 := by
    have e := congrFun (congrFun (h 2) 0) 4
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul] at e
    exact e.resolve_left (ha 3)
  have b24 : B 2 4 = 0 := by
    have e := congrFun (congrFun (h 3) 2) 1
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul] at e
    exact e.resolve_left (ha 4)
  have b21 : B 2 1 = 0 := by
    have e := congrFun (congrFun (h 3) 2) 4
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul] at e
    exact e.resolve_left (ha 4)
  have b34 : B 3 4 = 0 := by
    have e := congrFun (congrFun (h 3) 3) 1
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul] at e
    exact e.resolve_left (ha 4)
  have b31 : B 3 1 = 0 := by
    have e := congrFun (congrFun (h 3) 3) 4
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul] at e
    exact e.resolve_left (ha 4)
  have b20 : B 2 0 = 0 := by
    have e := congrFun (congrFun (h 1) 2) 4
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul, c34] at e
    exact e.resolve_left (ha 2)
  have b30 : B 3 0 = 0 := by
    have e := congrFun (congrFun (h 1) 3) 4
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul, c24] at e
    exact e.resolve_left (ha 2)
  have b32 : B 3 2 = 0 := by
    have e := congrFun (congrFun (h 2) 3) 4
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul, c14] at e
    exact e.resolve_left (ha 3)
  have b23 : B 2 3 = 0 := by
    have e := congrFun (congrFun (h 2) 2) 1
    simp [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five, smul_eq_mul, c41] at e
    exact e.resolve_left (ha 3)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, *]

set_option maxRecDepth 2048 in
private lemma diagonal_stabilizer (E : RatEllipticCurve) (g : G5 Qbar)
    (hg : act g (model E) = model E) (hs : specialLinear g)
    (d x y : Qbar) (hd : d ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : y ^ 2 = x ^ 3)
    (hA : g.1.1 = diagonal ![d, d / x, d / y, d / x ^ 2, d / (x * y)]) :
    g.1.1 = d • (1 : M5 Qbar) := by
  let a : F5 → Qbar := ![d, d / x, d / y, d / x ^ 2, d / (x * y)]
  let B : M5 Qbar := g.2.1
  let C : M5 Qbar := (g.2⁻¹.1 : M5 Qbar)ᵀ
  have ha (i : F5) : a i ≠ 0 := diagonal_ne hA i
  have he (i : F5) : a i • (B * model E i * Bᵀ) = model E i := by
    simpa [act, show g.1.1 = diagonal a from hA, Matrix.diagonal_apply, B] using congrFun hg i
  have hBC : Bᵀ * C = 1 := by
    dsimp only [C, B]
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel]
    exact Matrix.transpose_one
  have hB : B = diagonal (fun i => B i i) := by
    apply diagonal_intertwiner B C a ha
    intro k
    rw [← model_shape E k]
    calc
      a k.succ • (B * model E k.succ) =
          (a k.succ • (B * model E k.succ * Bᵀ)) * C := by
            rw [smul_mul_assoc, Matrix.mul_assoc, hBC, mul_one]
      _ = _ := by rw [he]
  let b : F5 → Qbar := fun i => B i i
  have hb (i : F5) : b i ≠ 0 := diagonal_ne (A := g.2) hB i
  have hdiag (i j k : F5) :
      (a i * b j * b k) * model E i j k = model E i j k := by
    have e := congrFun (congrFun (he i) j) k
    rw [hB] at e
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_transpose,
      Matrix.mul_diagonal, Matrix.diagonal_mul] at e
    change (a i * b j * b k) * model E i j k = _
    linear_combination e
  have e0 : a 0 * b 0 * b 2 = 1 := by
    simpa [model, wedge, Matrix.single] using hdiag 0 0 2
  have e1 : a 1 * b 0 * b 3 = 1 := by
    simpa [model, wedge, Matrix.single] using hdiag 1 0 3
  have e2 : a 2 * b 0 * b 4 = 1 := by
    simpa [model, wedge, Matrix.single] using hdiag 2 0 4
  have e2' : a 2 * b 2 * b 3 = 1 := by
    simpa [model, wedge, Matrix.single] using hdiag 2 2 3
  have e3 : a 3 * b 1 * b 3 = 1 := by
    simpa [model, wedge, Matrix.single] using hdiag 3 1 3
  have e4 : a 4 * b 1 * b 4 = 1 := by
    simpa [model, wedge, Matrix.single] using hdiag 4 1 4
  have detA : g.1.1.det = a 0 * a 1 * a 2 * a 3 * a 4 := by
    rw [show g.1.1 = diagonal a from hA, Matrix.det_diagonal, Fin.prod_univ_five]
  have detB : B.det = b 0 * b 1 * b 2 * b 3 * b 4 := by
    calc
      B.det = (diagonal b).det := congrArg Matrix.det hB
      _ = _ := by rw [Matrix.det_diagonal, Fin.prod_univ_five]
  have hdet : (a 0 * a 1 * a 2 * a 3 * a 4) * (b 0 * b 1 * b 2 * b 3 * b 4) ^ 2 = 1 := by
    have hh : g.1.det * g.2.det ^ 2 = 1 := hs
    simp only [Units.ext_iff, Units.val_mul, Units.val_pow_eq_pow_val,
      GeneralLinearGroup.val_det_apply, Units.val_one] at hh
    rw [← detA, ← detB]
    exact hh
  have eqb : b 0 = b 2 := by
    calc
      b 0 = ((a 0 * a 1 * a 2 * a 3 * a 4) * (b 0 * b 1 * b 2 * b 3 * b 4) ^ 2) * b 0 := by
        rw [hdet, one_mul]
      _ = (a 0 * b 0 * b 2) * (a 1 * b 0 * b 3) * (a 2 * b 0 * b 4) *
          (a 3 * b 1 * b 3) * (a 4 * b 1 * b 4) * b 2 := by ring
      _ = b 2 := by rw [e0, e1, e2, e3, e4]; simp
  have eqa : a 1 = a 2 := by
    apply mul_right_cancel₀ (hb 0)
    apply mul_right_cancel₀ (hb 3)
    rw [e1, eqb, e2']
  have exy : x = y := by
    change d / x = d / y at eqa
    field_simp at eqa
    exact eqa.symm
  subst y
  have ex : x = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination -hxy
  subst x
  rw [hA]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, Matrix.one_apply]

private lemma row_mul (g h : G5 Qbar) (r : F5 → Qbar) :
    r ᵥ* (g * h).1⁻¹.1 = (r ᵥ* h.1⁻¹.1) ᵥ* g.1⁻¹.1 := by
  simp only [Prod.fst_mul, _root_.mul_inv_rev, Units.val_mul, Matrix.vecMul_vecMul]

private lemma scalar_row (g : G5 Qbar) (d : Qbar) (hd : d ≠ 0)
    (h : g.1.1 = d • (1 : M5 Qbar)) (r : F5 → Qbar) :
    r ᵥ* g.1⁻¹.1 = d⁻¹ • r := by
  have hc : (g.1⁻¹.1 : M5 Qbar) * g.1.1 = 1 := g.1.inv_mul
  have hr := congrArg (fun M : M5 Qbar => r ᵥ* M) hc
  rw [← Matrix.vecMul_vecMul, h, Matrix.vecMul_smul, Matrix.vecMul_one,
    Matrix.vecMul_one] at hr
  conv_rhs => rw [← hr, smul_smul, inv_mul_cancel₀ hd, one_smul]

private lemma origin_coordinate (E : RatEllipticCurve) (P : CurvePoint E) :
    embedE E P 0 = 0 ↔ P = 0 := by
  cases P with
  | zero => simp [embedE, ← Point.zero_def]
  | some x y h => simp [embedE, affineRow, Point.some_ne_zero]

private lemma scaled_point (E : RatEllipticCurve) (P Q : CurvePoint E) (c : Qbar)
    (hc : c ≠ 0) (h : embedE E P = c • embedE E Q) : P = Q := by
  have h0 := congrFun h 0
  have hzero : P = 0 ↔ Q = 0 := by
    rw [← origin_coordinate E P, ← origin_coordinate E Q]
    change embedE E P 0 = c * embedE E Q 0 at h0
    rw [h0, mul_eq_zero]
    simp [hc]
  cases P with
  | zero =>
    rw [← Point.zero_def]
    exact (hzero.mp rfl).symm
  | some x y hx =>
    cases Q with
    | zero => exact False.elim (Point.some_ne_zero hx (hzero.mpr rfl))
    | some u v hu =>
      have hc1 : c = 1 := by simpa [embedE, affineRow, eq_comm] using h0
      have e1 := congrFun h 1
      have e2 := congrFun h 2
      rw [Point.some.injEq]
      exact ⟨by simpa [hc1, embedE, affineRow] using e1,
        by simpa [hc1, embedE, affineRow] using e2⟩

private lemma normalization : H1 := by
  intro E g hs hg hp
  obtain ⟨T, c, hc, horig⟩ := hp 0
  have hinv : act g⁻¹ (model E) = model E := by
    calc
      act g⁻¹ (model E) = act g⁻¹ (act g (model E)) := by rw [hg]
      _ = model E := by rw [← act_mul, inv_mul_cancel, act_one]
  have hinvP (P : CurvePoint E) : ∃ Q : CurvePoint E, ∃ a : Qbar, a ≠ 0 ∧
      embedE E P ᵥ* g.1.1 = a • embedE E Q := by
    obtain ⟨Q, a, ha, h⟩ := ReusedPoints.points E g⁻¹ hinv P
    simp only [Prod.fst_inv, inv_inv] at h
    exact ⟨Q, a, ha, h⟩
  have hT : (5 : ℤ) • T = 0 := by
    apply ReusedContact.hyperplane_contact E T (fun i => g.1.1 i 0)
    intro P
    have hcoord : embedE E P ⬝ᵥ (fun i => g.1.1 i 0) = (embedE E P ᵥ* g.1.1) 0 := rfl
    change embedE E P ⬝ᵥ (fun i => g.1.1 i 0) = 0 ↔ P = T
    rw [hcoord]
    constructor
    · intro hz
      obtain ⟨Q, a, ha, hQ⟩ := hinvP P
      have hzero : Q = 0 := (origin_coordinate E Q).mp <|
        (mul_eq_zero.mp (show a * embedE E Q 0 = 0 from (congrFun hQ 0).symm.trans hz)).resolve_left ha
      rw [hzero] at hQ
      have hback := congrArg (fun r : F5 → Qbar => r ᵥ* g.1⁻¹.1) hQ
      rw [Matrix.vecMul_vecMul, g.1.mul_inv, Matrix.vecMul_one, Matrix.smul_vecMul,
        horig, smul_smul] at hback
      exact scaled_point E P T (a * c) (mul_ne_zero ha hc) hback
    · intro hPT
      subst P
      have hback := congrArg (fun r : F5 → Qbar => r ᵥ* g.1.1) horig
      rw [Matrix.vecMul_vecMul, g.1.inv_mul, Matrix.vecMul_one, Matrix.smul_vecMul] at hback
      have h := congrFun hback 0
      change embedE E 0 0 = c * (embedE E T ᵥ* g.1.1) 0 at h
      rw [(origin_coordinate E 0).mpr rfl] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hc
  obtain ⟨h, hdet, hact, htrans⟩ := ReusedTranslation.main
    ReusedTranslationBasis.all_translations ReusedTranslationCongruence.congruence_of_intertwines E T hT
  exact ⟨h, T, hdet, hact, htrans, c, hc, horig⟩

private def quad (a b c : Qbar) : Qbar[X] :=
  C a + C b * X + C c * X ^ 2

private def cubic (A B : Qbar) : Qbar[X] :=
  X ^ 3 + C A * X + C B

private lemma quad_sq (a b c : Qbar) :
    quad a b c ^ 2 = C (a ^ 2) + C (2 * a * b) * X +
      C (b ^ 2 + 2 * a * c) * X ^ 2 + C (2 * b * c) * X ^ 3 + C (c ^ 2) * X ^ 4 := by
  simp only [quad, map_pow, map_mul, map_add, map_ofNat]
  ring

private lemma lin_cube (a b : Qbar) :
    (C a + C b * X) ^ 3 = C (a ^ 3) + C (3 * a ^ 2 * b) * X +
      C (3 * a * b ^ 2) * X ^ 2 + C (b ^ 3) * X ^ 3 := by
  simp only [map_pow, map_mul, map_ofNat]
  ring

private lemma cubic_ne (A B : Qbar) : cubic A B ≠ 0 := by
  intro h
  have e := congrArg (fun p : Qbar[X] => p.coeff 3) h
  norm_num [cubic, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at e

private lemma separate (A B : Qbar) (p q : Qbar[X])
    (h : ∀ x y : Qbar, y ^ 2 = (cubic A B).eval x → p.eval x + y * q.eval x = 0) :
    p = 0 ∧ q = 0 := by
  have hev (x : Qbar) : p.eval x = 0 ∧ q.eval x * (cubic A B).eval x = 0 := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((cubic A B).eval x) zero_lt_two
    have e := h x y hy
    have en := h x (-y) (by rw [neg_sq, hy])
    have e0 : y * q.eval x = 0 := by linear_combination (e - en) / 2
    refine ⟨by linear_combination (e + en) / 2, ?_⟩
    rw [← hy]
    linear_combination e0 * y
  refine ⟨Polynomial.funext fun x => by simpa using (hev x).1, ?_⟩
  have hmul : q * cubic A B = 0 := Polynomial.funext fun x => by simpa using (hev x).2
  exact (mul_eq_zero.mp hmul).resolve_right (cubic_ne A B)

private lemma constant_quad (A B a b c q : Qbar)
    (h : ∀ x y : Qbar, y ^ 2 = (cubic A B).eval x →
      (quad a b c).eval x + y * q ≠ 0) :
    b = 0 ∧ c = 0 ∧ q = 0 ∧ a ≠ 0 := by
  let P := quad a b c ^ 2 - C (q ^ 2) * cubic A B
  have hr (x : Qbar) : P.eval x ≠ 0 := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((cubic A B).eval x) zero_lt_two
    have e := mul_ne_zero (h x y hy) (h x (-y) (by rw [neg_sq, hy]))
    convert e using 1
    simp [P, ← hy]
    ring
  have hg : P.degree = 0 := by
    by_contra hh
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P hh
    exact hr x hx
  have hconst : P = C (P.coeff 0) :=
    eq_C_of_natDegree_eq_zero (natDegree_eq_zero_iff_degree_le_zero.mpr hg.le)
  have hc : c = 0 := by
    have e := congrArg (fun p : Qbar[X] => p.coeff 4) hconst
    norm_num only [P, quad_sq, cubic, coeff_sub, coeff_add, coeff_C_mul_X_pow,
      coeff_C_mul_X, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] at e
    exact sq_eq_zero_iff.mp (by simpa only [if_false, if_true, zero_add, add_zero, mul_zero, mul_one, sub_zero] using e)
  have hq : q = 0 := by
    have e := congrArg (fun p : Qbar[X] => p.coeff 3) hconst
    norm_num only [P, quad_sq, cubic, coeff_sub, coeff_add, coeff_C_mul_X_pow,
      coeff_C_mul_X, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] at e
    have hz : q ^ 2 = 0 := by simpa [hc] using e
    exact sq_eq_zero_iff.mp hz
  have hb : b = 0 := by
    have e := congrArg (fun p : Qbar[X] => p.coeff 2) hconst
    norm_num only [P, quad_sq, cubic, coeff_sub, coeff_add, coeff_C_mul_X_pow,
      coeff_C_mul_X, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] at e
    have hz : b ^ 2 = 0 := by simpa [hc, hq] using e
    exact sq_eq_zero_iff.mp hz
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((cubic A B).eval 0) zero_lt_two
  exact ⟨hb, hc, hq, by simpa [quad, hb, hc, hq] using h 0 y hy⟩

private lemma equation_short (E : RatEllipticCurve) (x y : Qbar) :
    (E.toWeierstrass.baseChange Qbar).Nonsingular x y ↔
      y ^ 2 = (cubic (E.A : Qbar) (E.B : Qbar)).eval x := by
  let _ : (E.toWeierstrass.baseChange Qbar).IsElliptic := by
    change (E.toWeierstrass.map (algebraMap ℚ Qbar)).IsElliptic
    infer_instance
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
    WeierstrassCurve.Affine.equation_iff]
  simp [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, RatEllipticCurve.toWeierstrass,
    cubic, add_assoc]

private lemma coord (M : M5 Qbar) (x y : Qbar) (j : F5) :
    (affineRow x y ᵥ* M) j =
      (quad (M 0 j) (M 1 j) (M 3 j)).eval x + y * (C (M 2 j) + C (M 4 j) * X).eval x := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_five, affineRow, quad]
  ring

private lemma scalar_of_inverse_coordinates (g : G5 Qbar) (r α γ : Qbar)
    (hr : r ≠ 0) (hx : α ≠ 0) (hy : γ ≠ 0)
    (h : g.1⁻¹.1 = diagonal ![r, r * α, r * γ, r * α ^ 2, r * (α * γ)]) :
    g.1.1 = diagonal ![r⁻¹, r⁻¹ / α, r⁻¹ / γ, r⁻¹ / α ^ 2, r⁻¹ / (α * γ)] := by
  let N : M5 Qbar := diagonal ![r⁻¹, r⁻¹ / α, r⁻¹ / γ, r⁻¹ / α ^ 2, r⁻¹ / (α * γ)]
  have hh : (g.1⁻¹.1 : M5 Qbar) * N = 1 := by
    rw [h]
    dsimp only [N]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, Matrix.one_apply] <;>
      field_simp [hr, hx, hy]
  have hunit : (g.1.1 : M5 Qbar) * g.1⁻¹.1 = 1 := g.1.mul_inv
  calc
    g.1.1 = g.1.1 * ((g.1⁻¹.1 : M5 Qbar) * N) := by rw [hh, mul_one]
    _ = N := by rw [← Matrix.mul_assoc, hunit, one_mul]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
private lemma origin_projectivity (E : RatEllipticCurve) (g : G5 Qbar)
    (hp : preservesPoints E g) (ho : fixesOrigin E g) :
    ∃ (d α γ : Qbar), d ≠ 0 ∧ α ≠ 0 ∧ γ ≠ 0 ∧ γ ^ 2 = α ^ 3 ∧
      g.1.1 = diagonal ![d, d / α, d / γ, d / α ^ 2, d / (α * γ)] := by
  let A : Qbar := E.A
  let B : Qbar := E.B
  let F := cubic A B
  let M : M5 Qbar := g.1⁻¹.1
  obtain ⟨s₀, hs₀, hzero⟩ := ho
  have hlast (j : F5) (hj : j ≠ 4) : M 4 j = 0 := by
    have e := congrFun hzero j
    fin_cases j <;>
      first
      | exact (hj rfl).elim
      | simpa [embedE, Point.zero_def, Matrix.vecMul, dotProduct, Fin.sum_univ_five, M] using e
  have hright : M * g.1.1 = 1 := g.1.inv_mul
  have hleft : (g.1.1 : M5 Qbar) * M = 1 := g.1.mul_inv
  have haff (x y : Qbar) (hxy : y ^ 2 = F.eval x) :
      ∃ u v c : Qbar, v ^ 2 = F.eval u ∧ c ≠ 0 ∧
        affineRow x y ᵥ* M = c • affineRow u v := by
    let P : CurvePoint E := .some x y ((equation_short E x y).mpr hxy)
    obtain ⟨Q, c, hc, hQ⟩ := hp P
    cases Q with
    | zero =>
      have hb : affineRow x y ᵥ* M = (c / s₀) • (embedE E 0 ᵥ* M) := by
        change affineRow x y ᵥ* M = c • embedE E 0 at hQ
        rw [hQ, hzero, smul_smul, div_mul_cancel₀ _ hs₀]
      have e := congrArg (fun r : F5 → Qbar => r ᵥ* g.1.1) hb
      rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
        hright, Matrix.vecMul_one, Matrix.vecMul_one] at e
      have e0 := congrFun e 0
      simp [affineRow, embedE, Point.zero_def] at e0
    | some u v huv =>
      exact ⟨u,v,c,(equation_short E u v).mp huv,hc,hQ⟩
  have c0 (x y : Qbar) (hxy : y ^ 2 = F.eval x) :
      (quad (M 0 0) (M 1 0) (M 3 0)).eval x + y * M 2 0 ≠ 0 := by
    obtain ⟨u,v,c,_,hc,h⟩ := haff x y hxy
    have e := congrFun h 0
    rw [coord] at e
    have ec : (quad (M 0 0) (M 1 0) (M 3 0)).eval x + y * M 2 0 = c := by
      simpa [hlast 0 (by decide), affineRow] using e
    exact ec.symm ▸ hc
  obtain ⟨hm10,hm30,hm20,hr⟩ := constant_quad A B _ _ _ _ c0
  let r := M 0 0
  have hr' : r ≠ 0 := hr
  let p (j : F5) := quad (M 0 j / r) (M 1 j / r) (M 3 j / r)
  let q (j : F5) := C (M 2 j / r) + C (M 4 j / r) * X
  have hcoords (x y : Qbar) (hxy : y ^ 2 = F.eval x) :
      ∃ u v : Qbar, v ^ 2 = F.eval u ∧
        ∀ j : F5, (p j).eval x + y * (q j).eval x = affineRow u v j := by
    obtain ⟨u,v,c,hv,hc,h⟩ := haff x y hxy
    have e0 := congrFun h 0
    rw [coord] at e0
    have hrc : r = c := by
      simpa [r, quad, hm10, hm30, hm20, hlast 0 (by decide), affineRow] using e0
    refine ⟨u,v,hv,fun j => ?_⟩
    have ej := congrFun h j
    rw [coord, ← hrc] at ej
    simp [p, q, quad] at ej ⊢
    field_simp [show r ≠ 0 from hr]
    linear_combination ej
  let α : Qbar := M 1 1 / r
  let β : Qbar := M 0 1 / r
  let γ : Qbar := M 2 2 / r
  have qconst (j : F5) (hj : j ≠ 4) : q j = C (M 2 j / r) := by
    simp [q, hlast j hj]
  have hp1 : p 1 = C β + C α * X ∧ q 1 = 0 := by
    have hs := separate A B
      (p 1 ^ 2 + q 1 ^ 2 * F - p 3) (C 2 * p 1 * q 1 - q 3)
      (fun x y hxy => by
        obtain ⟨u,v,_,h⟩ := hcoords x y hxy
        have h1 := h 1
        have h3 := h 3
        simp [affineRow] at h1 h3
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C]
        rw [← hxy]
        linear_combination ((p 1).eval x + y * (q 1).eval x + u) * h1 - h3)
    have eq := sub_eq_zero.mp hs.1
    simp only [p, qconst 1 (by decide), quad_sq] at eq
    have e4 := congrArg (fun P : Qbar[X] => P.coeff 4) eq
    have hc : M 3 1 / r = 0 := by
      norm_num only [F, quad, cubic, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X,
        coeff_C_mul, coeff_C, coeff_X_pow, coeff_X, ← Polynomial.C_pow] at e4
      exact sq_eq_zero_iff.mp (by simpa only [if_false, if_true, zero_add, add_zero, mul_zero, mul_one] using e4)
    have e3 := congrArg (fun P : Qbar[X] => P.coeff 3) eq
    have hq : M 2 1 / r = 0 := by
      norm_num only [F, quad, cubic, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X,
        coeff_C_mul, coeff_C, coeff_X_pow, coeff_X, ← Polynomial.C_pow] at e3
      have e : (M 2 1 / r) ^ 2 = 0 := by simpa [hc] using e3
      exact sq_eq_zero_iff.mp e
    exact ⟨by simp [p, quad, hc, α, β], by simp [qconst 1 (by decide), hq]⟩
  have hα : α ≠ 0 := by
    intro hα
    have hcol (i : F5) : M i 1 = β * M i 0 := by
      have e := congrArg (fun P : Qbar[X] => P.coeff 2) hp1.1
      have e2 := congrArg (fun P : Qbar[X] => P.coeff 0) hp1.2
      fin_cases i
      · simp [β, r, hr]
      · simpa [α, div_eq_zero_iff, hr', hm10] using hα
      · simpa [qconst 1 (by decide), div_eq_zero_iff, hr', hm20] using e2
      · simpa [p, quad, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, div_eq_zero_iff, hr', hm30] using e
      · simp [hlast 0 (by decide), hlast 1 (by decide)]
    have e := congrFun (congrFun hleft 1) 1
    have e0 := congrFun (congrFun hleft 1) 0
    simp only [Matrix.mul_apply, Matrix.one_apply, if_pos rfl, if_neg (by decide : (1 : F5) ≠ 0)] at e e0
    simp_rw [hcol, mul_left_comm _ β] at e
    rw [← Finset.mul_sum, e0, mul_zero] at e
    exact zero_ne_one e
  have hcurve := separate A B
    (p 2 ^ 2 + C (γ ^ 2) * F - (p 1 ^ 3 + C A * p 1 + C B)) (C (2 * γ) * p 2)
    (fun x y hxy => by
      obtain ⟨u,v,hv,h⟩ := hcoords x y hxy
      have h1 := h 1
      have h2 := h 2
      simp [affineRow, hp1.2] at h1
      simp [affineRow, qconst 2 (by decide), γ] at h2
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C]
      rw [h1, ← hxy]
      have hv' : v ^ 2 = u ^ 3 + A * u + B := by simpa [F, cubic] using hv
      linear_combination ((p 2).eval x + y * γ + v) * h2 + hv')
  have hpol := sub_eq_zero.mp hcurve.1
  simp only [hp1.1, lin_cube] at hpol
  have hp2top : M 3 2 / r = 0 := by
    have e := congrArg (fun P : Qbar[X] => P.coeff 4) hpol
    norm_num only [p, quad_sq, F, cubic, coeff_add, coeff_C_mul_X_pow,
      coeff_C_mul_X, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] at e
    exact sq_eq_zero_iff.mp (by
      simpa only [if_false, if_true, zero_add, add_zero, mul_zero, mul_one] using e)
  have hγα : γ ^ 2 = α ^ 3 := by
    have e := congrArg (fun P : Qbar[X] => P.coeff 3) hpol
    norm_num only [p, quad_sq, F, cubic, coeff_add, coeff_C_mul_X_pow,
      coeff_C_mul_X, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] at e
    simpa [hp2top] using e
  have hγ : γ ≠ 0 := fun hz => (pow_ne_zero 3 hα) (by simpa [hz] using hγα.symm)
  have hp2 : p 2 = 0 := (mul_eq_zero.mp hcurve.2).resolve_left (by simp [hγ])
  have hβ : β = 0 := by
    have e := congrArg (fun P : Qbar[X] => P.coeff 2) hpol
    norm_num only [hp2, F, cubic, zero_pow two_ne_zero, zero_add, coeff_add,
      coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] at e
    have he : β * (3 * α ^ 2) = 0 := by
      simp only [if_false, if_true, zero_add, add_zero, mul_zero, mul_one] at e
      linear_combination -e
    exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα))
  have hcoeff (j : F5) : p j = quad (if j = 0 then 1 else 0)
      (if j = 1 then α else 0) (if j = 3 then α ^ 2 else 0) ∧
      q j = C (if j = 2 then γ else 0) + C (if j = 4 then α * γ else 0) * X := by
    let p' := quad (if j = 0 then 1 else 0) (if j = 1 then α else 0)
      (if j = 3 then α ^ 2 else 0)
    let q' := C (if j = 2 then γ else 0) + C (if j = 4 then α * γ else 0) * X
    have hsep := separate A B (p j - p') (q j - q') (fun x y hxy => by
      obtain ⟨u,v,_,h⟩ := hcoords x y hxy
      have h1 := h 1
      have h2 := h 2
      simp [affineRow, hp1.1, hp1.2, hβ] at h1
      simp [affineRow, hp2, qconst 2 (by decide), γ] at h2
      have ej := h j
      rw [← h1, ← h2] at ej
      simp only [Polynomial.eval_sub]
      fin_cases j <;> simp [p', q', quad, affineRow] at ej ⊢ <;>
        linear_combination ej)
    exact ⟨sub_eq_zero.mp hsep.1,sub_eq_zero.mp hsep.2⟩
  have hM : M = diagonal ![r, r * α, r * γ, r * α ^ 2, r * (α * γ)] := by
    ext i j
    have h0 := congrArg (fun P : Qbar[X] => P.coeff 0) (hcoeff j).1
    have h1 := congrArg (fun P : Qbar[X] => P.coeff 1) (hcoeff j).1
    have h2 := congrArg (fun P : Qbar[X] => P.coeff 0) (hcoeff j).2
    have h3 := congrArg (fun P : Qbar[X] => P.coeff 2) (hcoeff j).1
    have h4 := congrArg (fun P : Qbar[X] => P.coeff 1) (hcoeff j).2
    simp only [p, q, quad, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at h0 h1 h2 h3 h4
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_apply, Fin.ext_iff, hr'] at h0 h1 h2 h3 h4 ⊢ <;>
      first
      | assumption
      | rw [mul_comm r]; exact (div_eq_iff hr').mp (by assumption)
      | exact (div_eq_iff hr').mp (by assumption)
      | rfl
  exact ⟨r⁻¹, α, γ, inv_ne_zero hr, hα, hγ, hγα,
    scalar_of_inverse_coordinates g r α γ hr hα hγ hM⟩

private theorem finish : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1.H2 := by
  intro hnormal hdiag
  change ∀ (E : RatEllipticCurve) (g : G5 Qbar), specialLinear g →
    act g (model E) = model E → preservesPoints E g →
    ∃ T : CurvePoint E, translates E g T
  intro E g hs hg hp
  obtain ⟨h, T, hhs, hh, ht, c, hc, ho⟩ := hnormal E g hs hg hp
  let k := h⁻¹ * g
  have hkfix : act k (model E) = model E := by
    calc
      act k (model E) = act h⁻¹ (act g (model E)) := act_mul h⁻¹ g _
      _ = act h⁻¹ (act h (model E)) := by rw [hg, hh]
      _ = model E := by rw [← act_mul, inv_mul_cancel, act_one]
  have htinv (P : CurvePoint E) :
      ∃ c : Qbar, c ≠ 0 ∧ embedE E P ᵥ* h.1.1 = c • embedE E (P - T) := by
    obtain ⟨e, he, hr⟩ := ht (P - T)
    rw [sub_add_cancel] at hr
    have hmat : (h.1⁻¹.1 : M5 Qbar) * h.1.1 = 1 := h.1.inv_mul
    have heq := congrArg (fun r : F5 → Qbar => r ᵥ* h.1.1) hr
    rw [Matrix.vecMul_vecMul, hmat, Matrix.vecMul_one, Matrix.smul_vecMul] at heq
    refine ⟨e⁻¹, inv_ne_zero he, ?_⟩
    rw [heq, smul_smul, inv_mul_cancel₀ he, one_smul]
  have hkrow (r : F5 → Qbar) :
      r ᵥ* k.1⁻¹.1 = (r ᵥ* g.1⁻¹.1) ᵥ* h.1.1 := by
    simpa [k] using row_mul h⁻¹ g r
  have hkp : preservesPoints E k := by
    intro P
    obtain ⟨Q, e, he, hr⟩ := hp P
    obtain ⟨f, hf, htq⟩ := htinv Q
    refine ⟨Q - T, e * f, mul_ne_zero he hf, ?_⟩
    rw [hkrow, hr, Matrix.smul_vecMul, htq, smul_smul]
  have hko : fixesOrigin E k := by
    obtain ⟨e, he, hr⟩ := htinv T
    refine ⟨c * e, mul_ne_zero hc he, ?_⟩
    rw [hkrow, ho, Matrix.smul_vecMul, hr, sub_self, smul_smul]
  obtain ⟨d, x, y, hd, hx, hy, hxy, ha⟩ := hdiag E k hkp hko
  have hscalar := diagonal_stabilizer E k hkfix (det_quot hs hhs) d x y hd hx hy hxy ha
  have hfactors : h * k = g := by simp [k]
  refine ⟨T, fun P => ?_⟩
  obtain ⟨f, hf, hr⟩ := ht P
  refine ⟨d⁻¹ * f, mul_ne_zero (inv_ne_zero hd) hf, ?_⟩
  rw [← hfactors, row_mul, scalar_row k d hd hscalar, Matrix.smul_vecMul, hr, smul_smul]

end
end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1.H2 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1_H2.finish
    OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1_H2.normalization
    OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H1_R1_H2.origin_projectivity
