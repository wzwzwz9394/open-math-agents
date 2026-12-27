import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1

/-! A form of pole order five with one affine zero generates the fifth power of its point ideal. -/

-- Credit: @bigdegenenergy

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Matrix Finset
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open scoped BigOperators Classical Polynomial.Bivariate

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3

noncomputable section

private abbrev K := AlgebraicClosure ℚ
private abbrev F := Fin 5
private abbrev Point (E : RatEllipticCurve) := (E.toWeierstrass.baseChange K).Point
local instance baseElliptic (E : RatEllipticCurve) : (E.toWeierstrass.baseChange K).IsElliptic := by
  change (E.toWeierstrass.map (algebraMap ℚ K)).IsElliptic
  infer_instance

private noncomputable def embed (E : RatEllipticCurve) : Point E → (F → K)
  | .zero => ![0, 0, 0, 0, 1]
  | .some x y _ => ![1, x, y, x ^ 2, x * y]

private def HasPrincipalFifth (E : RatEllipticCurve) : Point E → Prop
  | .zero => True
  | .some x y _ =>
    let W := E.toWeierstrass.baseChange K
    ∃ f : W.CoordinateRing, f ≠ 0 ∧
      XYIdeal W x (Polynomial.C y) ^ 5 = Ideal.span {f}

private lemma short_eq (E : RatEllipticCurve) (x y : K) :
    (E.toWeierstrass.baseChange K).Equation x y ↔
    y ^ 2 = x ^ 3 + (E.A : K) * x + (E.B : K) := by
  simp [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.baseChange,
    RatEllipticCurve.toWeierstrass]

open Polynomial

private def cubic (E : RatEllipticCurve) : K[X] :=
  X ^ 3 + C (E.A : K) * X + C (E.B : K)

private def pPart (a : F → K) : K[X] :=
  C (a 0) + C (a 1) * X + C (a 3) * X ^ 2

private def qPart (a : F → K) : K[X] :=
  C (a 2) + C (a 4) * X

private lemma eval_cubic (E : RatEllipticCurve) (x : K) :
    (cubic E).eval x = x ^ 3 + (E.A : K) * x + (E.B : K) := by
  simp [cubic]

private lemma degree_cubic_eq (E : RatEllipticCurve) : (cubic E).degree = 3 := by
  unfold cubic
  compute_degree!

private lemma weighted_eval (E : RatEllipticCurve) (a : F → K) (x y : K)
    (hn : (E.toWeierstrass.baseChange K).Nonsingular x y) :
    (∑ i, embed E (.some x y hn) i * a i) = (pPart a).eval x + (qPart a).eval x * y := by
  simp [embed, Fin.sum_univ_succ, pPart, qPart]
  ring

private lemma norm_pow_of_unique_zero (E : RatEllipticCurve) (x : K)
    (a : F → K) (ha : a 4 ≠ 0)
    (hz : ∀ (u v : K), (E.toWeierstrass.baseChange K).Equation u v →
      (pPart a).eval u + (qPart a).eval u * v = 0 → u = x) :
    ∃ c : K, c ≠ 0 ∧ pPart a ^ 2 - qPart a ^ 2 * cubic E = C c * (X - C x) ^ 5 := by
  let N := pPart a ^ 2 - qPart a ^ 2 * cubic E
  have hp : (pPart a).degree ≤ 2 := by unfold pPart; compute_degree!
  have hq : (qPart a).degree = 1 := by unfold qPart; compute_degree!
  have hNdegree : N.degree = 5 := by
    have hpd : (pPart a ^ 2).degree ≤ 4 := by
      rw [degree_pow, two_nsmul]
      exact (add_le_add hp hp).trans (by decide +kernel)
    have hqd : (qPart a ^ 2 * cubic E).degree = 5 := by
      rw [degree_mul, degree_pow, hq, degree_cubic_eq]
      norm_num
    exact (degree_sub_eq_right_of_degree_lt (hpd.trans_lt (by rw [hqd]; decide +kernel))).trans hqd
  have hN0 : N ≠ 0 := by
    intro h
    rw [h, degree_zero] at hNdegree
    exact WithBot.bot_ne_coe hNdegree
  have hroot : ∀ r ∈ N.roots, r = x := by
    intro r hr
    have hroot := (mem_roots hN0).1 hr
    change N.eval r = 0 at hroot
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq ((cubic E).eval r)
      (by decide +kernel : 0 < (2 : ℕ))
    have hprod : ((pPart a).eval r + (qPart a).eval r * v) *
        ((pPart a).eval r + (qPart a).eval r * (-v)) = 0 := by
      dsimp [N] at hroot
      simp only [eval_sub, eval_pow, eval_mul, ← hv] at hroot
      linear_combination hroot
    have hv' : v ^ 2 = r ^ 3 + (E.A : K) * r + (E.B : K) := hv.trans (eval_cubic E r)
    rcases mul_eq_zero.1 hprod with h | h
    · exact hz r v ((short_eq E r v).2 hv') h
    · exact hz r (-v) ((short_eq E r (-v)).2 (by simpa using hv')) h
  have hs := IsAlgClosed.splits N
  have hr : N.roots = Multiset.replicate 5 x := by
    have hcard : N.roots.card = 5 :=
      hs.natDegree_eq_card_roots.symm.trans (natDegree_eq_of_degree_eq_some hNdegree)
    simpa only [hcard] using Multiset.eq_replicate_card.2 hroot
  refine ⟨N.leadingCoeff, leadingCoeff_ne_zero.2 hN0, ?_⟩
  change N = _
  conv_lhs => rw [hs.eq_prod_roots]
  rw [hr, Multiset.map_replicate, Multiset.prod_replicate]

private lemma ideal_factor_of_coprime {R : Type*} [CommRing R]
    (I J F G : Ideal R) (hprod : F * G = I * J)
    (hF : F ⊔ J = ⊤) (hG : G ⊔ I = ⊤) : I = F := by
  apply le_antisymm
  · calc
      I = I * (F ⊔ J) := by rw [hF, Ideal.mul_top]
      _ = I * F ⊔ I * J := Ideal.mul_sup I F J
      _ ≤ F := sup_le Ideal.mul_le_right (by rw [← hprod]; exact Ideal.mul_le_left)
  · calc
      F = F * (G ⊔ I) := by rw [hG, Ideal.mul_top]
      _ = F * G ⊔ F * I := Ideal.mul_sup F G I
      _ ≤ I := sup_le (by rw [hprod]; exact Ideal.mul_le_left) Ideal.mul_le_right
private lemma derivative_at_zero (D p q : K[X]) (x c : K) (n : ℕ)
    (hn : n - 1 ≠ 0)
    (hp0 : p.eval x = 0) (hD0 : D.eval x = 0) (hD' : D.derivative.eval x ≠ 0)
    (hN : p ^ 2 - q ^ 2 * D = C c * (X - C x) ^ n) : q.eval x = 0 := by
  have h := congrArg (fun f : K[X] => f.derivative.eval x) hN
  simp [derivative_sub, derivative_mul, derivative_pow, hp0, hD0, zero_pow hn] at h
  exact (h.resolve_right hD')

private lemma nonzero_ordinate (E : RatEllipticCurve) (x y : K)
    (hn : (E.toWeierstrass.baseChange K).Nonsingular x y) (a : F → K) (ha : a 4 ≠ 0)
    (hf : (pPart a).eval x + (qPart a).eval x * y = 0) (c : K)
    (hN : pPart a ^ 2 - qPart a ^ 2 * cubic E = C c * (X - C x) ^ 5) : y ≠ 0 := by
  intro hy
  subst y
  have hD := (short_eq E x 0).1 hn.1
  have hD0 : (cubic E).eval x = 0 := by simpa [eval_cubic] using hD.symm
  have hD' : (cubic E).derivative.eval x ≠ 0 := by
    have hh := (nonsingular_iff' x 0).1 hn
    simp [WeierstrassCurve.baseChange, RatEllipticCurve.toWeierstrass] at hh
    intro h
    apply hh.2
    simp [cubic] at h
    linear_combination -h
  have hp0 : (pPart a).eval x = 0 := by simpa using hf
  have hq0 := derivative_at_zero (cubic E) (pPart a) (qPart a) x c 5
    (by decide +kernel) hp0 hD0 hD' hN
  have hqcoeff : a 2 = -(a 4 * x) := by
    simp [qPart] at hq0
    linear_combination hq0
  have hq : qPart a = C (a 4) * (X - C x) := by
    simp [qPart, hqcoeff, C_mul]
    ring
  obtain ⟨p, hp⟩ := dvd_iff_isRoot.2 hp0
  have hcancel : p ^ 2 - C (a 4) ^ 2 * cubic E = C c * (X - C x) ^ 3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero x))
    calc
      (X - C x) ^ 2 * (p ^ 2 - C (a 4) ^ 2 * cubic E) =
          pPart a ^ 2 - qPart a ^ 2 * cubic E := by rw [hp, hq]; ring
      _ = _ := hN
      _ = _ := by ring
  have hp' : p.eval x = 0 := by
    have he := congrArg (eval x) hcancel
    simpa [hD0] using he
  have he := derivative_at_zero (cubic E) p (C (a 4)) x c 3
    (by decide +kernel) hp' hD0 hD' hcancel
  exact ha (by simpa using he)

private def form (W : WeierstrassCurve.Affine K) (p q : K[X]) : W.CoordinateRing :=
  CoordinateRing.mk W (C p + C q * Y)

set_option maxHeartbeats 1000000 in
private lemma form_product (E : RatEllipticCurve) (p q : K[X]) :
    let W := E.toWeierstrass.baseChange K
    form W p q * form W p (-q) = CoordinateRing.mk W (C (p ^ 2 - q ^ 2 * cubic E)) := by
  let W := E.toWeierstrass.baseChange K
  have hN : Algebra.norm K[X] (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) =
      p ^ 2 - q ^ 2 * cubic E := by
    rw [norm_smul_basis]
    simp [W, WeierstrassCurve.baseChange, RatEllipticCurve.toWeierstrass, cubic]
  have hF := coe_norm_smul_basis (W' := W) p q
  have hshort : C W.a₁ * X + C W.a₃ = 0 := by
    simp [W, WeierstrassCurve.baseChange, RatEllipticCurve.toWeierstrass]
  rw [hN, hshort, C_0, sub_zero] at hF
  change form W p q * form W p (-q) = _
  calc
    _ = CoordinateRing.mk W ((C p + C q * Y) * (C p + C q * (-(Y : K[X][Y])))) := by
      have hq : (-C q : K[X][Y]) * Y = C q * (-(Y : K[X][Y])) :=
        (neg_mul (C q) (Y : K[X][Y])).trans (mul_neg (C q) (Y : K[X][Y])).symm
      simp only [map_mul, form, C_neg, hq]
    _ = _ := hF.symm

private lemma coprime_at (W : WeierstrassCurve.Affine K) (x y : K) (p q : K[X])
    (h : p.eval x + q.eval x * y ≠ 0) :
    Ideal.span {form W p q} ⊔ XYIdeal W x (C y) = ⊤ := by
  let c := p.eval x + q.eval x * y
  have hm : form W p q - CoordinateRing.mk W (C (C c)) ∈ XYIdeal W x (C y) := by
    have hmem : C p + C q * Y - C (C c) ∈
        (Ideal.span {C (X - C x), Y - C (C y)} : Ideal K[X][Y]) := by
      apply mem_span_C_X_sub_C_X_sub_C_iff_eval_eval_eq_zero.2
      simp [c]
    rw [show XYIdeal W x (C y) = Ideal.map (CoordinateRing.mk W)
        (Ideal.span {C (X - C x), Y - C (C y)}) by
      simp only [XYIdeal, XClass, YClass, Ideal.map_span, Set.image_pair]]
    simpa [map_sub, form] using Ideal.mem_map_of_mem (CoordinateRing.mk W) hmem
  have hf : form W p q ∈ Ideal.span {form W p q} := Ideal.subset_span (by simp)
  have hc : CoordinateRing.mk W (C (C c)) ∈ Ideal.span {form W p q} ⊔ XYIdeal W x (C y) := by
    have hdiff := Ideal.sub_mem _ (Ideal.mem_sup_left hf) (Ideal.mem_sup_right hm)
    simpa using hdiff
  exact Ideal.eq_top_of_isUnit_mem _ hc
    (((isUnit_iff_ne_zero.mpr h).map (C : K →+* K[X])).map C |>.map (CoordinateRing.mk W))

private lemma principal_from_norm (E : RatEllipticCurve) (x y : K)
    (hn : (E.toWeierstrass.baseChange K).Nonsingular x y) (a : F → K)
    (hfneg : (pPart a).eval x + (qPart a).eval x * (-y) ≠ 0)
    (c : K) (hc : c ≠ 0)
    (hN : pPart a ^ 2 - qPart a ^ 2 * cubic E = C c * (X - C x) ^ 5) :
    HasPrincipalFifth E (.some x y hn) := by
  let W := E.toWeierstrass.baseChange K
  let f := form W (pPart a) (qPart a)
  let f' := form W (pPart a) (-(qPart a))
  let I := XYIdeal W x (C y)
  let J := XYIdeal W x (C (-y))
  have hI : I * J = XIdeal W x := by
    rw [mul_comm]
    simpa [I, J, W, WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange,
      RatEllipticCurve.toWeierstrass] using XYIdeal_neg_mul hn
  have hp : f * f' = CoordinateRing.mk W (C (C c)) * (XClass W x)^5 := by
    change form W _ _ * form W _ _ = _
    rw [form_product E, hN, map_mul, map_mul, map_pow, map_pow, XClass]
  have hf0 : f ≠ 0 := by
    intro h
    rw [h, zero_mul] at hp
    exact (mul_ne_zero ((((isUnit_iff_ne_zero.mpr hc).map (C : K →+* K[X])).map C
      |>.map (CoordinateRing.mk W)).ne_zero) (pow_ne_zero _ (XClass_ne_zero x))) hp.symm
  have hprod : Ideal.span {f} * Ideal.span {f'} = I ^ 5 * J ^ 5 := by
    rw [Ideal.span_singleton_mul_span_singleton, hp, ← Ideal.span_singleton_mul_span_singleton,
      ← mul_pow, hI, XIdeal, ← Ideal.span_singleton_pow]
    rw [Ideal.span_singleton_eq_top.mpr
      (((isUnit_iff_ne_zero.mpr hc).map (C : K →+* K[X])).map C |>.map (CoordinateRing.mk W)),
      Ideal.top_mul]
  have hF : Ideal.span {f} ⊔ J = ⊤ := coprime_at W x (-y) _ _ hfneg
  have hG : Ideal.span {f'} ⊔ I = ⊤ := coprime_at W x y _ _ (by simpa using hfneg)
  exact ⟨f, hf0, ideal_factor_of_coprime _ _ _ _ hprod (Ideal.sup_pow_eq_top hF)
    (Ideal.sup_pow_eq_top hG)⟩

private def PrincipalStatement : Prop :=
  ∀ (E : RatEllipticCurve) (x y : K) (hn : (E.toWeierstrass.baseChange K).Nonsingular x y)
    (a : F → K), a 4 ≠ 0 →
    (∀ (u v : K) (huv : (E.toWeierstrass.baseChange K).Nonsingular u v),
      (∑ i, embed E (.some u v huv) i * a i) = 0 ↔ u = x ∧ v = y) →
    HasPrincipalFifth E (.some x y hn)


theorem solveH3 : PrincipalStatement := by
  intro E x y hn a ha hzero
  have hp : (pPart a).eval x + (qPart a).eval x * y = 0 := by
    rw [← weighted_eval E a x y hn]
    exact (hzero x y hn).2 ⟨rfl, rfl⟩
  obtain ⟨c, hc, hN⟩ := norm_pow_of_unique_zero E x a ha (by
    intro u v huv hz
    have hn' := equation_iff_nonsingular.mp huv
    rw [← weighted_eval E a u v hn'] at hz
    exact ((hzero u v hn').1 hz).1)
  have hy := nonzero_ordinate E x y hn a ha hp c hN
  have hpneg : (pPart a).eval x + (qPart a).eval x * (-y) ≠ 0 := by
    intro h
    have he : (E.toWeierstrass.baseChange K).Equation x (-y) :=
      (short_eq E x (-y)).2 (by simpa using (short_eq E x y).1 hn.1)
    have hn' := equation_iff_nonsingular.mp he
    rw [← weighted_eval E a x (-y) hn'] at h
    exact hy (by linear_combination -((hzero x (-y) hn').1 h).2 / 2)
  exact principal_from_norm E x y hn a hpneg c hc hN

end
end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
  exact OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3.solveH3
