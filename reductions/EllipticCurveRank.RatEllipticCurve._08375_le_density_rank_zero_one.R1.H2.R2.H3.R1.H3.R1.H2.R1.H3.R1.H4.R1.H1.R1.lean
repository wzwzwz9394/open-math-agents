import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-! Projective action of stabilizers of the degree-five Pfaffian model. -/

-- Credit: @bigdegenenergy

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve
open Matrix Finset
open scoped BigOperators Classical nonZeroDivisors Polynomial.Bivariate

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1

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

open WeierstrassCurve.Affine
open WeierstrassCurve.Affine.CoordinateRing

private def detOne (g : G) : Prop :=
  g.1.det * g.2.det ^ 2 = 1

private def Stabilizes (E : RatEllipticCurve) (g : G) : Prop :=
  detOne g ∧ acts g (model E) = model E

private def Sends (E : RatEllipticCurve) (g : G) (P Q : Point E) : Prop :=
  ∃ c : K, c ≠ 0 ∧ transform g (embed E P) = c • embed E Q

/-- The geometric stabilizer preserves the projective image of the curve. -/
def H1 : Prop :=
  ∀ (E : RatEllipticCurve) (g : G), acts g (model E) = model E →
    ∀ P : Point E, ∃ Q : Point E, Sends E g P Q

private def ConstantAffineCoordinate (E : RatEllipticCurve) (g : G) : Prop :=
  ∃ a : K, a ≠ 0 ∧ ∀ (x y : K) (hn : (E.toWeierstrass.baseChange K).Nonsingular x y),
    transform g (embed E (.some x y hn)) 0 = a

/-- A determinant-one stabilizer fixing the origin acts trivially on the curve. -/
def H2 : Prop :=
  ∀ (E : RatEllipticCurve) (g : G), Stabilizes E g → Sends E g 0 0 → ConstantAffineCoordinate E g →
    ∀ P : Point E, Sends E g P P

private def HasPrincipalFifth (E : RatEllipticCurve) : Point E → Prop
  | .zero => True
  | .some x y _ =>
    let W := E.toWeierstrass.baseChange K
    ∃ f : W.CoordinateRing, f ≠ 0 ∧
      XYIdeal W x (Polynomial.C y) ^ 5 = Ideal.span {f}

/-- A form of pole order five with a unique affine zero yields a principal fifth power. -/
def H3 : Prop :=
  ∀ (E : RatEllipticCurve) (x y : K) (hn : (E.toWeierstrass.baseChange K).Nonsingular x y)
    (a : F → K), a 4 ≠ 0 →
    (∀ (u v : K) (huv : (E.toWeierstrass.baseChange K).Nonsingular u v),
      (∑ i, embed E (.some u v huv) i * a i) = 0 ↔ u = x ∧ v = y) →
    HasPrincipalFifth E (.some x y hn)

/-- Translation by a geometric point of order dividing five lifts to the stabilizer. -/
def H4 : Prop :=
  ∀ (E : RatEllipticCurve) (T : Point E), (5 : ℤ) • T = 0 →
    ∃ g : G, Stabilizes E g ∧ ∀ P : Point E, Sends E g P (P + T)

lemma torsion_of_principal (E : RatEllipticCurve) (T : Point E)
    (h : HasPrincipalFifth E T) : (5 : ℤ) • T = 0 := by
  cases T with
  | zero => exact zsmul_zero (5 : ℤ)
  | some x y hn =>
    let W := E.toWeierstrass.baseChange K
    obtain ⟨f, hf, he⟩ := h
    change XYIdeal W x (Polynomial.C y) ^ 5 = Ideal.span {f} at he
    have hcoe :
        (↑(XYIdeal' (W := W) hn ^ 5) :
          FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
        ↑(XYIdeal W x (Polynomial.C y) ^ 5) := by
      rw [Units.val_pow_eq_pow_val, XYIdeal'_eq, FractionalIdeal.coeIdeal_pow]
    have hclass := (ClassGroup.mk_eq_one_of_coe_ideal hcoe).2 ⟨f, hf, he⟩
    apply (Point.toClass_eq_zero _).1
    rw [map_zsmul, Point.toClass_some]
    change (ClassGroup.mk W.FunctionField (XYIdeal' (W := W) hn)) ^ 5 = 1
    rw [← map_pow]
    exact hclass

private lemma acts_one (V : F → Matrix F F K) : acts 1 V = V := by
  funext i
  simp [acts, Matrix.one_apply]

private lemma acts_mul (g h : G) (V : F → Matrix F F K) :
    acts (g * h) V = acts g (acts h V) := by
  funext i
  change (∑ j, (g.1 * h.1).1 i j • ((g.2 * h.2).1 * V j * (g.2 * h.2).1ᵀ)) = _
  dsimp only [acts]
  simp only [Units.val_mul, Matrix.mul_apply, Matrix.transpose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    Finset.sum_smul, Matrix.mul_assoc]
  rw [Finset.sum_comm]

private lemma acts_inv {E : RatEllipticCurve} {g : G}
    (hg : acts g (model E) = model E) : acts g⁻¹ (model E) = model E := by
  have h := congrArg (acts g⁻¹) hg
  rw [← acts_mul, inv_mul_cancel, acts_one] at h
  exact h.symm

private lemma stabilizes_mul {E : RatEllipticCurve} {g h : G}
    (hg : Stabilizes E g) (hh : Stabilizes E h) : Stabilizes E (g * h) := by
  obtain ⟨hg1, hg2⟩ := hg
  obtain ⟨hh1, hh2⟩ := hh
  refine ⟨?_, ?_⟩
  · dsimp only [detOne] at hg1 hh1 ⊢
    change (g.1 * h.1).det * (g.2 * h.2).det ^ 2 = _
    simp only [map_mul, mul_pow]
    rw [mul_mul_mul_comm, hg1, hh1, one_mul]
  · rw [acts_mul, hh2, hg2]

private lemma transform_smul (g : G) (c : K) (z : F → K) :
    transform g (c • z) = c • transform g z := by
  funext i
  simp [transform, vecMul, dotProduct, Finset.mul_sum, mul_assoc]

private lemma transform_mul (g h : G) (z : F → K) :
    transform (h * g) z = transform h (transform g z) := by
  dsimp only [transform]
  change (z ᵥ* (h.1 * g.1)⁻¹.1) = _
  rw [_root_.mul_inv_rev, Units.val_mul, vecMul_vecMul]

private lemma transform_one (z : F → K) : transform 1 z = z := by
  change (z ᵥ* (1 : GL F K)⁻¹.1) = _
  rw [inv_one, Units.val_one, vecMul_one]

private lemma sends_inverse {E : RatEllipticCurve} {g : G} {P Q : Point E}
    (h : Sends E g P Q) : Sends E g⁻¹ Q P := by
  obtain ⟨c, hc, he⟩ := h
  have h' := congrArg (transform g⁻¹) he
  rw [transform_smul, ← transform_mul, inv_mul_cancel, transform_one] at h'
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [h', smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma sends_comp {E : RatEllipticCurve} {g h : G} {P Q R : Point E}
    (hg : Sends E g P Q) (hh : Sends E h Q R) : Sends E (h * g) P R := by
  obtain ⟨c, hc, hcg⟩ := hg
  obtain ⟨d, hd, hdh⟩ := hh
  refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
  rw [transform_mul, hcg, transform_smul, hdh, smul_smul]

private lemma embed_projective_injective (E : RatEllipticCurve)
    {P Q : Point E} {c d : K} (hc : c ≠ 0) (hd : d ≠ 0)
    (heq : c • embed E P = d • embed E Q) : P = Q := by
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      have h0 := congrFun heq 0
      simp [embed] at h0
      exact absurd h0.symm hd
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      have h0 := congrFun heq 0
      simp [embed] at h0
      exact absurd h0 hc
    | some x₂ y₂ h₂ =>
      have h0 := congrFun heq 0
      have h1 := congrFun heq 1
      have h2 := congrFun heq 2
      simp only [embed, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_one] at h0 h1 h2
      subst d
      have hx : x₁ = x₂ := mul_left_cancel₀ hc h1
      have hy : y₁ = y₂ := mul_left_cancel₀ hc h2
      subst hx
      subst hy
      rfl

private lemma sends_injective {E : RatEllipticCurve} {g : G} {P Q R : Point E}
    (hP : Sends E g P R) (hQ : Sends E g Q R) : P = Q := by
  obtain ⟨c, hc, hec⟩ := sends_inverse hP
  obtain ⟨d, hd, hed⟩ := sends_inverse hQ
  exact embed_projective_injective E hc hd (hec.symm.trans hed)

private lemma firstCoordinate_zero_iff (E : RatEllipticCurve) (g : G)
    (hp : ∀ P : Point E, ∃ Q : Point E, Sends E g P Q)
    (T : Point E) (hT : Sends E g T 0) (P : Point E) :
    transform g (embed E P) 0 = 0 ↔ P = T := by
  constructor
  · intro h
    obtain ⟨Q, hQ⟩ := hp P
    have h0 : Q = 0 := by
      obtain ⟨c, hc, heq⟩ := hQ
      have he := congrFun heq 0
      rw [h] at he
      cases Q with
      | zero => rfl
      | some x y hn => exact (hc (by simpa [embed] using he.symm)).elim
    exact sends_injective (h0 ▸ hQ) hT
  · rintro rfl
    obtain ⟨c, hc, he⟩ := hT
    simpa [embed] using congrFun he 0

private lemma principal_of_image (hp : H1) (hdiv : H3) (E : RatEllipticCurve)
    (g : G) (hg : acts g (model E) = model E) (T : Point E) (hT : Sends E g 0 T) :
    HasPrincipalFifth E T := by
  have hinv := hp E g⁻¹ (acts_inv hg)
  have hzero := firstCoordinate_zero_iff E g⁻¹ hinv T (sends_inverse hT)
  cases T with
  | zero => trivial
  | some x y hn =>
    let a : F → K := fun i => g.1.1 i 0
    have he (P : Point E) : transform g⁻¹ (embed E P) 0 = ∑ i, embed E P i * a i := by
      simp [transform, vecMul, dotProduct, a]
    apply hdiv E x y hn a
    · intro hz
      have h : transform g⁻¹ (embed E 0) 0 = 0 := by
        rw [he]
        simp [embed, hz, Fin.sum_univ_succ]
      exact Point.some_ne_zero hn ((hzero 0).1 h).symm
    · intro u v huv
      rw [← he, hzero]
      simp only [Point.some.injEq]
private lemma short_eq (E : RatEllipticCurve) (x y : K) :
    (E.toWeierstrass.baseChange K).Equation x y ↔
    y ^ 2 = x ^ 3 + (E.A : K) * x + (E.B : K) := by
  simp [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.baseChange,
    RatEllipticCurve.toWeierstrass]

open Polynomial in
private lemma no_zero_of_linear_y (E : RatEllipticCurve) (p : K[X]) (q : K)
    (hnz : ∀ x y : K, (E.toWeierstrass.baseChange K).Equation x y → p.eval x + q * y ≠ 0) :
    q = 0 ∧ p = C (p.coeff 0) := by
  let W := E.toWeierstrass.baseChange K
  let N := Algebra.norm K[X] (p • (1 : W.CoordinateRing) + (C q) • mk W Y)
  have hN :
      N = p ^ 2 - (C q) ^ 2 * (X ^ 3 + C (E.A : K) * X + C (E.B : K)) := by
    simp [N, norm_smul_basis, W, WeierstrassCurve.baseChange, RatEllipticCurve.toWeierstrass]
  have hdegree : N.degree = 0 := by
    by_contra hn
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root N hn
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + (E.A : K) * x + (E.B : K))
      (by decide +kernel : 0 < (2 : ℕ))
    change N.eval x = 0 at hx
    rw [hN] at hx
    simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_X, eval_C, ← hy] at hx
    have hprod : (p.eval x + q * y) * (p.eval x + q * (-y)) = 0 := by
      linear_combination hx
    rcases mul_eq_zero.mp hprod with hz | hz
    · exact hnz x y ((short_eq E x y).2 hy) hz
    · exact hnz x (-y) ((short_eq E x (-y)).2 (by simpa using hy)) hz
  have hd := degree_norm_smul_basis (W' := W) p (C q)
  change N.degree = _ at hd
  rw [hdegree] at hd
  have hq : q = 0 := by
    by_contra hq
    rw [degree_C hq, nsmul_zero, zero_add] at hd
    have h : (3 : WithBot ℕ) ≤ 0 := hd ▸ le_max_right _ _
    norm_num at h
  refine ⟨hq, ?_⟩
  have hd' : (p ^ 2).degree = 0 := by simpa [hN, hq] using hdegree
  have hdNat : (p ^ 2).natDegree = 0 := natDegree_eq_of_degree_eq_some hd'
  rw [natDegree_pow] at hdNat
  have hp : p.natDegree = 0 := by omega
  exact eq_C_of_natDegree_eq_zero hp

private lemma constant_affine_coordinate (E : RatEllipticCurve) (g : G)
    (hp : ∀ P : Point E, ∃ Q : Point E, Sends E g P Q)
    (hO : Sends E g 0 0) :
    ConstantAffineCoordinate E g := by
  let R := g.1⁻¹.1
  let p := Polynomial.C (R 0 0) + Polynomial.C (R 1 0) * Polynomial.X +
    Polynomial.C (R 3 0) * Polynomial.X ^ 2
  let q := R 2 0
  have hR : R 4 0 = 0 := by
    obtain ⟨c, hc, heq⟩ := hO
    simpa [transform, embed, R, vecMul, dotProduct, Fin.sum_univ_succ] using congrFun heq 0
  have heval (x y : K) (hn : (E.toWeierstrass.baseChange K).Nonsingular x y) :
      transform g (embed E (.some x y hn)) 0 = p.eval x + q * y := by
    have hR' := hR
    simp [R] at hR'
    simp [p, q, transform, embed, R, vecMul, dotProduct, Fin.sum_univ_succ, hR']
    ring
  have hnz (x y : K) (hxy : (E.toWeierstrass.baseChange K).Equation x y) :
      p.eval x + q * y ≠ 0 := by
    have hn := equation_iff_nonsingular.mp hxy
    intro hz
    exact Point.some_ne_zero hn ((firstCoordinate_zero_iff E g hp 0 hO _).1
      ((heval x y hn).trans hz))
  obtain ⟨hq, hp'⟩ := no_zero_of_linear_y E p q hnz
  refine ⟨p.coeff 0, ?_, fun x y hn => ?_⟩
  · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (E.B : K)
      (by decide +kernel : 0 < (2 : ℕ))
    have h := hnz 0 y ((short_eq E 0 y).2 (by simpa using hy))
    conv at h => lhs; arg 1; rw [hp']
    simpa [hq] using h
  · rw [heval x y hn, hq, zero_mul, add_zero]
    conv_lhs => rw [hp']
    simp


private theorem assemble : H1 → H2 → H3 → H4 →
    ∀ (E : RatEllipticCurve) (g : G), detOne g → acts g (model E) = model E →
      ∃ T : Point E, (5 : ℤ) • T = 0 ∧ ∀ P : Point E, Sends E g P (P + T) := by
  intro hpres hfix hdiv hlift E g hd ha
  obtain ⟨T, hT⟩ := hpres E g ha 0
  have ht : (5 : ℤ) • T = 0 := torsion_of_principal E T (principal_of_image hpres hdiv E g ha T hT)
  obtain ⟨u, hu, hmove⟩ := hlift E (-T) (by rw [zsmul_neg, ht, neg_zero])
  have hcomp := stabilizes_mul hu ⟨hd, ha⟩
  have hzero : Sends E (u * g) 0 0 := by
    simpa only [add_neg_cancel] using sends_comp hT (hmove T)
  refine ⟨T, ht, fun P => ?_⟩
  obtain ⟨Q, hQ⟩ := hpres E g ha P
  obtain ⟨c, hc, hec⟩ := sends_comp hQ (hmove Q)
  have horigin := constant_affine_coordinate E (u * g) (hpres E (u * g) hcomp.2) hzero
  obtain ⟨d, hd, hed⟩ := hfix E (u * g) hcomp hzero horigin P
  have heq := embed_projective_injective E hc hd (hec.symm.trans hed)
  have hQP : Q = P + T := (eq_add_of_sub_eq (show Q - T = P from heq))
  exact hQP ▸ hQ


theorem main : H1 → H2 → H3 → H4 → OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
  exact assemble

end
end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
