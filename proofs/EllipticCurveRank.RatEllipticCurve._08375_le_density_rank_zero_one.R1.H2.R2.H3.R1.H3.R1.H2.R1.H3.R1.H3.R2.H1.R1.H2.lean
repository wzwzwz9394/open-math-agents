import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1
import Mathlib

/-! A hyperplane meeting the quintic at a single affine point forces its fifth multiple to vanish. -/

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H2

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

end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H2

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1.H2 := by
  exact OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2_H1_R1_H2.hyperplane_contact
