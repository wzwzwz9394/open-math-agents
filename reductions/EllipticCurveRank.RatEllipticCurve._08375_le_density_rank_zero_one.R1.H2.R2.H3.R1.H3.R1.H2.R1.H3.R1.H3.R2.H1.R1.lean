import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2
import Mathlib

/-! The stabilizer kernel follows from a projective frame and four skew forms.
The translation and hyperplane contact statements suffice for the full action. -/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1
noncomputable section

open Matrix EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine Polynomial
open scoped BigOperators Classical

private def affineRow {K : Type} [Field K] (x y : K) : Fin 5 → K :=
  ![1, x, y, x ^ 2, x * y]

private lemma threeMoments {K : Type} [Field K] {a b c u v w : K}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h0 : u + v + w = 0) (h1 : a*u + b*v + c*w = 0)
    (h2 : a^2*u + b^2*v + c^2*w = 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  have hu : (a-b)*(a-c)*u = 0 := by
    linear_combination h2 - (b+c)*h1 + b*c*h0
  have hv : (b-a)*(b-c)*v = 0 := by
    linear_combination h2 - (a+c)*h1 + a*c*h0
  have hu0 := (mul_eq_zero.mp hu).resolve_left (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac))
  have hv0 := (mul_eq_zero.mp hv).resolve_left (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hbc))
  exact ⟨hu0, hv0, by simpa [hu0, hv0] using h0⟩

private lemma threeValues {K : Type} [Field K] {a b c u v w : K}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : u + a*v + a^2*w = 0) (hb : u + b*v + b^2*w = 0)
    (hc : u + c*v + c^2*w = 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  have hw : (b-a)*(c-a)*(c-b)*w = 0 := by
    linear_combination (b-a)*(hc-ha) - (c-a)*(hb-ha)
  have hw0 := (mul_eq_zero.mp hw).resolve_left
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm))
      (sub_ne_zero.mpr hbc.symm))
  rw [hw0, mul_zero, add_zero] at ha hb
  have hv : (b-a)*v = 0 := by linear_combination hb-ha
  have hv0 := (mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr hab.symm)
  exact ⟨by simpa [hv0] using ha, hv0, hw0⟩

private lemma frame_scalar {K : Type} [Field K] [CharZero K] (M : Matrix (Fin 5) (Fin 5) K)
    {a b c y z t : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hy : y ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0)
    (h : ∀ (x s : K), (x = a ∧ (s = y ∨ s = -y)) ∨
      (x = b ∧ (s = z ∨ s = -z)) ∨ (x = c ∧ (s = t ∨ s = -t)) →
      ∃ d : K, d ≠ 0 ∧ affineRow x s ᵥ* M = d • affineRow x s) :
    ∃ d : K, d ≠ 0 ∧ M = d • 1 := by
  obtain ⟨l, hl, hla⟩ := h a y (Or.inl ⟨rfl, Or.inl rfl⟩)
  obtain ⟨l', _, hla'⟩ := h a (-y) (Or.inl ⟨rfl, Or.inr rfl⟩)
  obtain ⟨m, _, hmb⟩ := h b z (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
  obtain ⟨m', _, hmb'⟩ := h b (-z) (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
  obtain ⟨n, _, hnc⟩ := h c t (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))
  obtain ⟨n', _, hnc'⟩ := h c (-t) (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))
  let r := (b-c) / y
  let s := (c-a) / z
  let q := (a-b) / t
  have hr : r ≠ 0 := div_ne_zero (sub_ne_zero.mpr hbc) hy
  have hs : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr hac.symm) hz
  have hq : q ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab) ht
  have hrel : r • (affineRow a y - affineRow a (-y)) +
      s • (affineRow b z - affineRow b (-z)) + q • (affineRow c t - affineRow c (-t)) = 0 := by
    funext i
    fin_cases i <;>
      simp [affineRow] <;> dsimp only [r, s, q] <;> field_simp <;> ring
  have hlin := congrArg (fun v : Fin 5 → K => v ᵥ* M) hrel
  simp only [add_vecMul, sub_vecMul, smul_vecMul, zero_vecMul,
    hla, hla', hmb, hmb', hnc, hnc'] at hlin
  have h0 := congrFun hlin (0 : Fin 5)
  have h1 := congrFun hlin (1 : Fin 5)
  have h3 := congrFun hlin (3 : Fin 5)
  simp [affineRow, smul_eq_mul] at h0 h1 h3
  obtain ⟨hL, hM, hN⟩ := threeMoments hab hac hbc
    (show r*(l-l') + s*(m-m') + q*(n-n') = 0 by linear_combination h0)
    (show a*(r*(l-l')) + b*(s*(m-m')) + c*(q*(n-n')) = 0 by linear_combination h1)
    (show a^2*(r*(l-l')) + b^2*(s*(m-m')) + c^2*(q*(n-n')) = 0 by linear_combination h3)
  have hll := sub_eq_zero.mp ((mul_eq_zero.mp hL).resolve_left hr)
  have hmm := sub_eq_zero.mp ((mul_eq_zero.mp hM).resolve_left hs)
  have hnn := sub_eq_zero.mp ((mul_eq_zero.mp hN).resolve_left hq)
  rw [← hll] at hla'
  rw [← hmm] at hmb'
  rw [← hnn] at hnc'
  rw [← hll, ← hmm, ← hnn] at hlin
  have h2 := congrFun hlin (2 : Fin 5)
  have h4 := congrFun hlin (4 : Fin 5)
  simp [affineRow, smul_eq_mul] at h2 h4
  have hry : r*y = b-c := div_mul_cancel₀ _ hy
  have hsz : s*z = c-a := div_mul_cancel₀ _ hz
  have hqt : q*t = a-b := div_mul_cancel₀ _ ht
  have he2 : (b-c)*l+(c-a)*m+(a-b)*n = 0 := by
    rw [← hry, ← hsz, ← hqt]
    linear_combination h2 / 2
  have he4 : a*(b-c)*l+b*(c-a)*m+c*(a-b)*n = 0 := by
    rw [← hry, ← hsz, ← hqt]
    linear_combination h4 / 2
  have hln : (a-b)*(b-c)*(l-n) = 0 := by linear_combination he4 - b*he2
  have hmn : (b-a)*(c-a)*(m-n) = 0 := by linear_combination he4 - a*he2
  have hln' := sub_eq_zero.mp ((mul_eq_zero.mp hln).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hbc)))
  have hmn' := sub_eq_zero.mp ((mul_eq_zero.mp hmn).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm)))
  rw [← hln'] at hnc hnc'
  rw [hmn', ← hln'] at hmb hmb'
  refine ⟨l, hl, ?_⟩
  let N : Matrix (Fin 5) (Fin 5) K := M - l • 1
  have retract (x p : K) (hx : affineRow x p ᵥ* M = l • affineRow x p) :
      affineRow x p ᵥ* N = 0 := by
    simp [N, vecMul_sub, vecMul_smul, hx]
  have hcoord (x p : K) (i : Fin 5) (hx : affineRow x p ᵥ* N = 0) :
      N 0 i + x*N 1 i + p*N 2 i + x^2*N 3 i + x*p*N 4 i = 0 := by
    simpa [affineRow, vecMul, dotProduct, Fin.sum_univ_five] using congrFun hx i
  have hzN : N = 0 := by
    ext j i
    have aa := hcoord a y i (retract a y hla)
    have aa' := hcoord a (-y) i (retract a (-y) hla')
    have bb := hcoord b z i (retract b z hmb)
    have bb' := hcoord b (-z) i (retract b (-z) hmb')
    have cc := hcoord c t i (retract c t hnc)
    have cc' := hcoord c (-t) i (retract c (-t) hnc')
    obtain ⟨z0, z1, z3⟩ := threeValues hab hac hbc
      (show N 0 i+a*N 1 i+a^2*N 3 i = 0 by linear_combination (aa+aa')/2)
      (show N 0 i+b*N 1 i+b^2*N 3 i = 0 by linear_combination (bb+bb')/2)
      (show N 0 i+c*N 1 i+c^2*N 3 i = 0 by linear_combination (cc+cc')/2)
    have oa : y*(N 2 i + a*N 4 i) = 0 := by linear_combination (aa-aa')/2
    have ob : z*(N 2 i + b*N 4 i) = 0 := by linear_combination (bb-bb')/2
    have ea := (mul_eq_zero.mp oa).resolve_left hy
    have eb := (mul_eq_zero.mp ob).resolve_left hz
    have ab : (a-b)*N 4 i = 0 := by linear_combination ea-eb
    have z4 := (mul_eq_zero.mp ab).resolve_left (sub_ne_zero.mpr hab)
    have z2 : N 2 i = 0 := by simpa [z4] using ea
    fin_cases j <;> assumption
  exact sub_eq_zero.mp hzN

private abbrev Qbar := AlgebraicClosure ℚ
private abbrev F5 := Fin 5
private abbrev M5 (K : Type) := Matrix F5 F5 K
private abbrev G5 (K : Type) [CommRing K] := GL F5 K × GL F5 K

private noncomputable def embedE (E : RatEllipticCurve) : (E.toWeierstrass.baseChange Qbar).Point → (F5 → Qbar)
  | .zero => ![0, 0, 0, 0, 1]
  | .some x y _ => affineRow x y

private lemma embed_scalar (E : RatEllipticCurve) (M : M5 Qbar)
    (h : ∀ P, ∃ d : Qbar, d ≠ 0 ∧ embedE E P ᵥ* M = d • embedE E P) :
    ∃ d : Qbar, d ≠ 0 ∧ M = d • 1 := by
  classical
  let f : Qbar[X] := X ^ 3 + (C (E.A : Qbar) * X + C (E.B : Qbar))
  have hf : f ≠ 0 :=
    (monic_X_pow_add (degree_linear_le.trans_lt (by norm_num))).ne_zero
  let S := f.roots.toFinset
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset S
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert a S)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert b (insert a S))
  simp only [Finset.mem_insert, not_or] at hb hc
  have hroot (x : Qbar) (hx : x ∉ S) :
      ∃ y : Qbar, y ≠ 0 ∧ y^2 = x^3 + (E.A : Qbar)*x + (E.B : Qbar) := by
    have hfx : f.eval x ≠ 0 := fun hz =>
      hx (Multiset.mem_toFinset.mpr ((mem_roots hf).mpr hz))
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (f.eval x) (n := 2) (by norm_num)
    refine ⟨y, fun h0 => hfx (by simpa [h0] using hy.symm), ?_⟩
    simpa [f, add_assoc] using hy
  obtain ⟨y, hy, hya⟩ := hroot a ha
  obtain ⟨z, hz, hzb⟩ := hroot b hb.2
  obtain ⟨t, ht, htc⟩ := hroot c hc.2.2
  refine frame_scalar M (Ne.symm hb.1) (Ne.symm hc.2.1) (Ne.symm hc.1) hy hz ht ?_
  have pointEigen (x p : Qbar) (hp : p^2 = x^3 + (E.A : Qbar)*x + (E.B : Qbar)) :
      ∃ d : Qbar, d ≠ 0 ∧ affineRow x p ᵥ* M = d • affineRow x p := by
    have heq : (E.toWeierstrass.baseChange Qbar).Equation x p := by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
        RatEllipticCurve.toWeierstrass, WeierstrassCurve.map, map_zero, map_intCast]
      linear_combination hp
    letI : (E.toWeierstrass.baseChange Qbar).IsElliptic := by
      change (E.toWeierstrass.map (algebraMap ℚ Qbar)).IsElliptic
      infer_instance
    exact h (.some x p (equation_iff_nonsingular.mp heq))
  rintro x p (⟨hx, hp⟩ | ⟨hx, hp⟩ | ⟨hx, hp⟩) <;> subst x
  · rcases hp with hp | hp <;> subst p
    · exact pointEigen _ _ hya
    · exact pointEigen _ _ (by simpa using hya)
  · rcases hp with hp | hp <;> subst p
    · exact pointEigen _ _ hzb
    · exact pointEigen _ _ (by simpa using hzb)
  · rcases hp with hp | hp <;> subst p
    · exact pointEigen _ _ htc
    · exact pointEigen _ _ (by simpa using htc)
private def wedge {K : Type} [Field K] (i j : Fin 5) (a : K) :
    Matrix (Fin 5) (Fin 5) K :=
  single i j a - single j i a

private def shape {K : Type} [Field K] (k : Fin 4) : Matrix (Fin 5) (Fin 5) K :=
  ![wedge 0 3 1 + wedge 1 2 1, wedge 0 4 1 + wedge 2 3 (-1),
    wedge 1 3 1 + wedge 2 4 (-1), wedge 1 4 1] k

private lemma intertwiner {K : Type} [Field K] (B C : Matrix (Fin 5) (Fin 5) K)
    (h : ∀ k, B * shape k = shape k * C) : B = B 0 0 • 1 := by
  have e104 : 0 = C 3 4 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 0) 0) 4
  have c34 : C 3 4 = 0 := by
    linear_combination -1 * e104
  have e114 : 0 = C 2 4 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 0) 1) 4
  have c24 : C 2 4 = 0 := by
    linear_combination -1 * e114
  have e124 : 0 = -(C 1 4) := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 0) 2) 4
  have c14 : C 1 4 = 0 := by
    linear_combination 1 * e124
  have e134 : 0 = -(C 0 4) := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 0) 3) 4
  have c04 : C 0 4 = 0 := by
    linear_combination 1 * e134
  have e140 : -(B 4 3) = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 0) 4) 0
  have b43 : B 4 3 = 0 := by
    linear_combination -1 * e140
  have e141 : -(B 4 2) = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 0) 4) 1
  have b42 : B 4 2 = 0 := by
    linear_combination -1 * e141
  have e142 : B 4 1 = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 0) 4) 2
  have b41 : B 4 1 = 0 := by
    linear_combination 1 * e142
  have e143 : B 4 0 = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 0) 4) 3
  have b40 : B 4 0 = 0 := by
    linear_combination 1 * e143
  have e201 : 0 = C 4 1 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 1) 0) 1
  have c41 : C 4 1 = 0 := by
    linear_combination -1 * e201
  have e210 : -(B 1 4) = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 1) 1) 0
  have b14 : B 1 4 = 0 := by
    linear_combination -1 * e210
  have e212 : B 1 3 = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 1) 1) 2
  have b13 : B 1 3 = 0 := by
    linear_combination 1 * e212
  have e213 : -(B 1 2) = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 1) 1) 3
  have b12 : B 1 2 = 0 := by
    linear_combination -1 * e213
  have e214 : B 1 0 = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 1) 1) 4
  have b10 : B 1 0 = 0 := by
    linear_combination 1 * e214
  have e221 : 0 = -(C 3 1) := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 1) 2) 1
  have c31 : C 3 1 = 0 := by
    linear_combination 1 * e221
  have e231 : 0 = C 2 1 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 1) 3) 1
  have c21 : C 2 1 = 0 := by
    linear_combination -1 * e231
  have e241 : 0 = -(C 0 1) := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 1) 4) 1
  have c01 : C 0 1 = 0 := by
    linear_combination 1 * e241
  have e301 : -(B 0 3) = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 2) 0) 1
  have b03 : B 0 3 = 0 := by
    linear_combination -1 * e301
  have e302 : B 0 4 = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 2) 0) 2
  have b04 : B 0 4 = 0 := by
    linear_combination 1 * e302
  have e303 : B 0 1 = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 2) 0) 3
  have b01 : B 0 1 = 0 := by
    linear_combination 1 * e303
  have e304 : -(B 0 2) = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 2) 0) 4
  have b02 : B 0 2 = 0 := by
    linear_combination -1 * e304
  have e310 : 0 = C 3 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 2) 1) 0
  have c30 : C 3 0 = 0 := by
    linear_combination -1 * e310
  have e320 : 0 = -(C 4 0) := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 2) 2) 0
  have c40 : C 4 0 = 0 := by
    linear_combination 1 * e320
  have e330 : 0 = -(C 1 0) := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 2) 3) 0
  have c10 : C 1 0 = 0 := by
    linear_combination 1 * e330
  have e340 : 0 = C 2 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 2) 4) 0
  have c20 : C 2 0 = 0 := by
    linear_combination -1 * e340
  have e412 : 0 = C 4 2 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 3) 1) 2
  have c42 : C 4 2 = 0 := by
    linear_combination -1 * e412
  have e413 : 0 = C 4 3 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 3) 1) 3
  have c43 : C 4 3 = 0 := by
    linear_combination -1 * e413
  have e421 : -(B 2 4) = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 3) 2) 1
  have b24 : B 2 4 = 0 := by
    linear_combination -1 * e421
  have e424 : B 2 1 = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 3) 2) 4
  have b21 : B 2 1 = 0 := by
    linear_combination 1 * e424
  have e431 : -(B 3 4) = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 3) 3) 1
  have b34 : B 3 4 = 0 := by
    linear_combination -1 * e431
  have e434 : B 3 1 = 0 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 3) 3) 4
  have b31 : B 3 1 = 0 := by
    linear_combination 1 * e434
  have e442 : 0 = -(C 1 2) := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 3) 4) 2
  have c12 : C 1 2 = 0 := by
    linear_combination 1 * e442
  have e443 : 0 = -(C 1 3) := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 3) 4) 3
  have c13 : C 1 3 = 0 := by
    linear_combination 1 * e443
  have e103 : B 0 0 = C 3 3 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 0) 0) 3
  have c33 : C 3 3 = B 0 0 := by
    linear_combination -1 * e103
  have e204 : B 0 0 = C 4 4 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 1) 0) 4
  have c44 : C 4 4 = B 0 0 := by
    linear_combination -1 * e204
  have e224 : B 2 0 = -(C 3 4) := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 1) 2) 4
  have b20 : B 2 0 = 0 := by
    linear_combination 1 * e224 + -1 * c34
  have e234 : B 3 0 = C 2 4 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 1) 3) 4
  have b30 : B 3 0 = 0 := by
    linear_combination 1 * e234 + 1 * c24
  have e334 : -(B 3 2) = -(C 1 4) := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 2) 3) 4
  have b32 : B 3 2 = 0 := by
    linear_combination -1 * e334 + 1 * c14
  have e242 : B 4 3 = -(C 0 2) := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 1) 4) 2
  have c02 : C 0 2 = 0 := by
    linear_combination 1 * e242 + -1 * b43
  have e243 : -(B 4 2) = -(C 0 3) := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 1) 4) 3
  have c03 : C 0 3 = 0 := by
    linear_combination 1 * e243 + 1 * b42
  have e343 : B 4 1 = C 2 3 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 2) 4) 3
  have c23 : C 2 3 = 0 := by
    linear_combination -1 * e343 + 1 * b41
  have e321 : -(B 2 3) = -(C 4 1) := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 2) 2) 1
  have b23 : B 2 3 = 0 := by
    linear_combination -1 * e321 + 1 * c41
  have e312 : B 1 4 = C 3 2 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 2) 1) 2
  have c32 : C 3 2 = 0 := by
    linear_combination -1 * e312 + 1 * b14
  have e223 : -(B 2 2) = -(C 3 3) := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 1) 2) 3
  have b22 : B 2 2 = B 0 0 := by
    linear_combination -1 * e223 + 1 * c33
  have e313 : B 1 1 = C 3 3 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 2) 1) 3
  have b11 : B 1 1 = B 0 0 := by
    linear_combination 1 * e313 + 1 * c33
  have e121 : -(B 2 2) = -(C 1 1) := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 0) 2) 1
  have c11 : C 1 1 = B 0 0 := by
    linear_combination 1 * e121 + 1 * b22
  have e112 : B 1 1 = C 2 2 := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 0) 1) 2
  have c22 : C 2 2 = B 0 0 := by
    linear_combination -1 * e112 + 1 * b11
  have e331 : -(B 3 3) = -(C 1 1) := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 2) 3) 1
  have b33 : B 3 3 = B 0 0 := by
    linear_combination -1 * e331 + 1 * c11
  have e441 : -(B 4 4) = -(C 1 1) := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 3) 4) 1
  have b44 : B 4 4 = B 0 0 := by
    linear_combination -1 * e441 + 1 * c11
  have e130 : -(B 3 3) = -(C 0 0) := by
    simpa [shape, wedge, Matrix.single, Matrix.mul_apply, Fin.sum_univ_five] using
      congrFun (congrFun (h 0) 3) 0
  have c00 : C 0 0 = B 0 0 := by
    linear_combination 1 * e130 + 1 * b33
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | rfl | simpa [Matrix.one_apply] using
      (show _ = _ by assumption)

private def act {R : Type} [CommRing R] (g : G5 R) (v : F5 → M5 R) : F5 → M5 R :=
  fun i => ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)

private def model (E : RatEllipticCurve) (i : F5) : M5 Qbar :=
  (![wedge 0 2 1 + wedge 2 4 (-(E.A : ℚ)) + wedge 3 4 (E.B : ℚ),
      wedge 0 3 1 + wedge 1 2 1, wedge 0 4 1 + wedge 2 3 (-1),
      wedge 1 3 1 + wedge 2 4 (-1), wedge 1 4 1] i).map (Rat.castHom Qbar)

private lemma model_shape (E : RatEllipticCurve) (k : Fin 4) :
    model E k.succ = shape k := by
  have wedge_map (i j : F5) (x : ℚ) :
      (wedge i j x).map (Rat.cast : ℚ → Qbar) = wedge i j (x : Qbar) := by
    ext r s
    simp [wedge, Matrix.single]
    split_ifs <;> simp
  have add_map (U V : M5 ℚ) : (U + V).map (Rat.cast : ℚ → Qbar) =
      U.map (Rat.cast : ℚ → Qbar) + V.map (Rat.cast : ℚ → Qbar) := by
    ext i j
    simp
  fin_cases k <;> simp [model, shape, add_map, wedge_map]

private lemma central_of_scalar (E : RatEllipticCurve) (g : G5 Qbar) (h : act g (model E) = model E)
    (d : Qbar) (hd : d ≠ 0) (ha : g.1.1 = d • (1 : M5 Qbar)) :
    ∃ μ : Qbarˣ, g.1.1 = (((μ⁻¹ : Qbarˣ) : Qbar) ^ 2) • (1 : M5 Qbar) ∧
      g.2.1 = (μ : Qbar) • (1 : M5 Qbar) := by
  let B : M5 Qbar := g.2.1
  let I : M5 Qbar := (g.2⁻¹.1 : M5 Qbar)ᵀ
  have him : Bᵀ * I = 1 := by
    dsimp only [B, I]
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel]
    exact Matrix.transpose_one
  have he (i : F5) : d • (B * model E i * Bᵀ) = model E i := by
    have hh := congrFun h i
    classical
    simpa [act, ha, B, Matrix.one_apply, smul_eq_mul, ite_mul, ite_smul] using hh
  have hcong (i : F5) : B * model E i * Bᵀ = d⁻¹ • model E i := by
    conv_rhs => rw [← he i, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hb : B = B 0 0 • 1 := by
    apply intertwiner B (d⁻¹ • I)
    intro k
    rw [← model_shape E k]
    calc
      B * model E k.succ = B * model E k.succ * (Bᵀ * I) := by rw [him, mul_one]
      _ = (d⁻¹ • model E k.succ) * I := by rw [← mul_assoc, hcong]
      _ = _ := by rw [smul_mul_assoc, mul_smul_comm]
  have hb0 : B 0 0 ≠ 0 := by
    intro hz
    have hzero : B = 0 := by simpa [hz] using hb
    exact g.2.ne_zero hzero
  let μ : Qbarˣ := Units.mk0 (B 0 0) hb0
  refine ⟨μ, ?_, hb⟩
  have hμ := congrFun (congrFun (he 4) (1 : F5)) (4 : F5)
  rw [hb] at hμ
  simp [model, smul_mul_assoc, mul_smul_comm, Matrix.transpose_smul,
    smul_smul, smul_eq_mul, wedge, Matrix.single] at hμ
  rw [ha]
  congr 1
  change d = (B 0 0)⁻¹ ^ 2
  rw [inv_pow, inv_eq_one_div]
  exact (eq_div_iff (pow_ne_zero 2 hb0)).mpr (by simpa [pow_two] using hμ)

private def specialLinear (g : G5 Qbar) : Prop :=
  g.1.det * g.2.det ^ 2 = 1

private lemma firstCoordinate (E : RatEllipticCurve)
    (P : (E.toWeierstrass.baseChange Qbar).Point) : embedE E P 0 = 0 ↔ P = 0 := by
  cases P with
  | zero => simp [embedE, ← Point.zero_def]
  | some x y h => simp [embedE, affineRow, Point.some_ne_zero]

/-- The determinant-one stabilizer acts by translations on the embedded curve. -/
def H1 : Prop :=
  ∀ (E : RatEllipticCurve) (g : G5 Qbar), specialLinear g →
    act g (model E) = model E →
    ∃ T : (E.toWeierstrass.baseChange Qbar).Point, ∀ P,
      ∃ c : Qbar, c ≠ 0 ∧ embedE E P ᵥ* g.1⁻¹.1 = c • embedE E (P + T)

/-- A hyperplane supported at a single point of the embedded curve has degree five there. -/
def H2 : Prop :=
  ∀ (E : RatEllipticCurve) (T : (E.toWeierstrass.baseChange Qbar).Point) (L : F5 → Qbar),
    (∀ P, embedE E P ⬝ᵥ L = 0 ↔ P = T) → (5 : ℤ) • T = 0

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2.H1 := by
  intro htranslate hcontact
  change ∀ (E : RatEllipticCurve) (g : G5 Qbar), specialLinear g →
    act g (model E) = model E →
    (∃ T : (E.toWeierstrass.baseChange Qbar).Point, (5 : ℤ) • T = 0 ∧ ∀ P,
      ∃ c : Qbar, c ≠ 0 ∧ embedE E P ᵥ* g.1⁻¹.1 = c • embedE E (P + T)) ∧
    ((∃ c : Qbar, c ≠ 0 ∧ embedE E 0 ᵥ* g.1⁻¹.1 = c • embedE E 0) →
      ∃ μ : Qbarˣ, g.1.1 = (((μ⁻¹ : Qbarˣ) : Qbar) ^ 2) • (1 : M5 Qbar) ∧
        g.2.1 = (μ : Qbar) • (1 : M5 Qbar))
  intro E g hg hv
  obtain ⟨T, hT⟩ := htranslate E g hg hv
  have hmatrix : (g.1⁻¹.1 : M5 Qbar) * g.1.1 = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]
    rfl
  have htorsion : (5 : ℤ) • T = 0 := by
    apply hcontact E T (fun i => g.1.1 i 0)
    intro P
    obtain ⟨c, hc, hpc⟩ := hT (P - T)
    rw [sub_add_cancel] at hpc
    have hback := congrArg (fun r : F5 → Qbar => r ᵥ* g.1.1) hpc
    rw [Matrix.vecMul_vecMul, hmatrix, Matrix.vecMul_one, Matrix.smul_vecMul] at hback
    have hcoord : embedE E (P - T) 0 = c * (embedE E P ⬝ᵥ fun i => g.1.1 i 0) :=
      congrFun hback 0
    constructor
    · intro hp
      have hz := (firstCoordinate E (P - T)).mp (by rw [hcoord, hp, mul_zero])
      exact sub_eq_zero.mp hz
    · intro hp
      have hz : c * (embedE E P ⬝ᵥ fun i => g.1.1 i 0) = 0 := by
        rw [← hcoord, hp, sub_self]
        exact (firstCoordinate E 0).mpr rfl
      exact (mul_eq_zero.mp hz).resolve_left hc
  refine ⟨⟨T, htorsion, hT⟩, ?_⟩
  rintro ⟨c, hc, hfix⟩
  obtain ⟨d, hd, horigin⟩ := hT 0
  rw [zero_add, hfix] at horigin
  have hT0 : T = 0 := (firstCoordinate E T).mp <| by
    have h0 : c * embedE E 0 0 = d * embedE E T 0 := congrFun horigin 0
    rw [(firstCoordinate E 0).mpr rfl, mul_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hd
  subst T
  have hall (P : (E.toWeierstrass.baseChange Qbar).Point) :
      ∃ e : Qbar, e ≠ 0 ∧ embedE E P ᵥ* g.1⁻¹.1 = e • embedE E P := by
    simpa only [add_zero] using hT P
  obtain ⟨e, he, hscalar⟩ := embed_scalar E g.1⁻¹.1 hall
  have hgscalar : (g.1.1 : M5 Qbar) = e⁻¹ • 1 := by
    have hmul : e • (g.1.1 : M5 Qbar) = 1 := by
      simpa [hscalar, smul_mul_assoc] using hmatrix
    rw [← hmul, smul_smul, inv_mul_cancel₀ he, one_smul]
  exact central_of_scalar E g hv _ (inv_ne_zero he) hgscalar

end
end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1
