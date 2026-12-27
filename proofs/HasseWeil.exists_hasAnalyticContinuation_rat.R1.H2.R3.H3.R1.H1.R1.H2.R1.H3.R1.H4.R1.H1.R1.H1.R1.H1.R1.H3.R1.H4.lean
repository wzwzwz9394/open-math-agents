import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1

-- Step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4: hypothesis H4 of reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1.H3.R1
-- Credit: @benfavre
-- H4 := ∀ a b : ℚ[X],     let K := AlgebraicClosure ℚ     ∀ (x y z w : K[X]) (S : Set ℚ), S.Infinite →       let E := fun t : ℚ => (⟨0,0,0,a.eval t,b.eval t⟩ : WeierstrassCurve ℚ)       let T := fun t : ℚ => AddSubgroup.torsionBy ((E t).baseChange K).toAffine.Point 5       (∀ t ∈ S, let V := ((E t).baseChange K).toAffine                 let u := algebraMap ℚ K t                 ∃ (e : (ZMod 5 × ZMod 5) ≃+ T t)                   (h : V.Nonsingular (x.eval u) (y.eval u)) (k : V.Nonsingular (z.eval u) (w.eval u)),                   (e (1,0)).val = Affine.Point.some _ _ h ∧                   (e (0,1)).val = Affine.Point.some _ _ k) →       ∀ s ∈ S, ∀ t ∈ S, ∃ f : T s ≃+ T t, ∀ (σ : K ≃ₐ[ℚ] K) (P Q : T s),         Affine.Point.map (W' := (E s).toAffine) σ.toAlgHom P.val = Q.val →         Affine.Point.map (W' := (E t).toAffine) σ.toAlgHom (f P).val = (f Q).val

open Polynomial WeierstrassCurve
open scoped Classical

namespace HasseWeilGaloisConst

private abbrev K : Type := AlgebraicClosure ℚ

private def ECurve (a b : ℚ[X]) (t : ℚ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, a.eval t, b.eval t⟩

private noncomputable abbrev TGroup (a b : ℚ[X]) (t : ℚ) : AddSubgroup ((ECurve a b t).baseChange K).toAffine.Point :=
  AddSubgroup.torsionBy ((ECurve a b t).baseChange K).toAffine.Point 5

private structure PolyPt (a b : ℚ[X]) (S : Set ℚ)
    (e : ∀ r ∈ S, (ZMod 5 × ZMod 5) ≃+ TGroup a b r) (v : ZMod 5 × ZMod 5) where
  px : K[X]
  qx : K[X]
  py : K[X]
  qy : K[X]
  spec : ∀ r (hr : r ∈ S),
    let u := algebraMap ℚ K r
    qx.eval u ≠ 0 ∧ qy.eval u ≠ 0 ∧
      ∃ h : ((ECurve a b r).baseChange K).toAffine.Nonsingular
          (px.eval u / qx.eval u) (py.eval u / qy.eval u),
        (e r hr v).val = Affine.Point.some _ _ h

private lemma eval_a4 (a b : ℚ[X]) (r : ℚ) :
    ((ECurve a b r).baseChange K).toAffine.a₄ =
      (a.map (algebraMap ℚ K)).eval (algebraMap ℚ K r) := by
  change algebraMap ℚ K (a.eval r) = (a.map (algebraMap ℚ K)).eval (algebraMap ℚ K r)
  exact (Polynomial.eval_map_apply (f := algebraMap ℚ K) (x := r) (p := a)).symm

private noncomputable def polyPt_neg {a b : ℚ[X]} {S : Set ℚ}
    {e : ∀ r ∈ S, (ZMod 5 × ZMod 5) ≃+ TGroup a b r} {v : ZMod 5 × ZMod 5}
    (pt : PolyPt a b S e v) : PolyPt a b S e (-v) where
  px := pt.px
  qx := pt.qx
  py := -pt.py
  qy := pt.qy
  spec := fun r hr => by
    obtain ⟨hqx, hqy, hns, heq⟩ := pt.spec r hr
    refine ⟨hqx, hqy, ?_⟩
    set u := algebraMap ℚ K r
    set V := ((ECurve a b r).baseChange K).toAffine
    have hnegY : V.negY (pt.px.eval u / pt.qx.eval u) (pt.py.eval u / pt.qy.eval u) =
        (-pt.py).eval u / pt.qy.eval u := by
      have ha1 : V.a₁ = 0 := by simp [V, ECurve, WeierstrassCurve.baseChange]
      have ha3 : V.a₃ = 0 := by simp [V, ECurve, WeierstrassCurve.baseChange]
      simp [WeierstrassCurve.Affine.negY, ha1, ha3, neg_div]
    have hns' : V.Nonsingular (pt.px.eval u / pt.qx.eval u) ((-pt.py).eval u / pt.qy.eval u) := by
      rw [← hnegY]
      exact (V.nonsingular_neg ..).mpr hns
    refine ⟨hns', ?_⟩
    have hneg : (e r hr (-v)).val = -((e r hr v).val) := by
      rw [map_neg]
      rfl
    rw [hneg, heq, Affine.Point.neg_some]
    congr 1

private lemma two_mul_ne_zero_zmod5 {v : ZMod 5 × ZMod 5} (hv : v ≠ 0) : v + v ≠ 0 := by
  decide +revert

private noncomputable def polyPt_dbl {a b : ℚ[X]} {S : Set ℚ}
    {e : ∀ r ∈ S, (ZMod 5 × ZMod 5) ≃+ TGroup a b r} {v : ZMod 5 × ZMod 5}
    (hv : v ≠ 0) (pt : PolyPt a b S e v) : PolyPt a b S e (v + v) := by
  let A : K[X] := a.map (algebraMap ℚ K)
  let ln : K[X] := (3 * pt.px ^ 2 + A * pt.qx ^ 2) * pt.qy
  let ld : K[X] := 2 * pt.py * pt.qx ^ 2
  let px2 : K[X] := ln ^ 2 * pt.qx - 2 * pt.px * ld ^ 2
  let qx2 : K[X] := ld ^ 2 * pt.qx
  let py2 : K[X] := -(ln * (px2 * pt.qx - pt.px * qx2) * pt.qy + pt.py * ld * qx2 * pt.qx)
  let qy2 : K[X] := ld * qx2 * pt.qx * pt.qy
  refine ⟨px2, qx2, py2, qy2, fun r hr => ?_⟩
  obtain ⟨hqx, hqy, hns, heq⟩ := pt.spec r hr
  set u := algebraMap ℚ K r
  set V := ((ECurve a b r).baseChange K).toAffine
  set x1 : K := pt.px.eval u / pt.qx.eval u
  set y1 : K := pt.py.eval u / pt.qy.eval u
  have ha1 : V.a₁ = 0 := by simp [V, ECurve, WeierstrassCurve.baseChange]
  have ha2 : V.a₂ = 0 := by simp [V, ECurve, WeierstrassCurve.baseChange]
  have ha3 : V.a₃ = 0 := by simp [V, ECurve, WeierstrassCurve.baseChange]
  have ha4 : V.a₄ = A.eval u := eval_a4 a b r
  have h2ne : (e r hr v).val + (e r hr v).val ≠ 0 := by
    have hsum : (e r hr (v + v)).val = (e r hr v).val + (e r hr v).val := by
      rw [map_add]
      rfl
    rw [← hsum]
    intro h0
    have : e r hr (v + v) = 0 := Subtype.ext h0
    exact two_mul_ne_zero_zmod5 hv ((e r hr).injective (this.trans (map_zero _).symm))
  have hyne : y1 ≠ V.negY x1 y1 := by
    intro hy'
    apply h2ne
    rw [heq]
    exact Affine.Point.add_self_of_Y_eq hy'
  have hpy_ne : pt.py.eval u ≠ 0 := by
    intro h0
    apply hyne
    simp [WeierstrassCurve.Affine.negY, ha1, ha3, y1, h0]
  have h2K : (2 : K) ≠ 0 := by norm_num
  have hld : ld.eval u ≠ 0 := by
    simp only [ld, eval_mul, eval_pow, eval_ofNat]
    exact mul_ne_zero (mul_ne_zero h2K hpy_ne) (pow_ne_zero 2 hqx)
  have hqx2 : qx2.eval u ≠ 0 := by
    simp only [qx2, eval_mul, eval_pow]
    exact mul_ne_zero (pow_ne_zero 2 hld) hqx
  have hqy2 : qy2.eval u ≠ 0 := by
    simp only [qy2, eval_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hld hqx2) hqx) hqy
  refine ⟨hqx2, hqy2, ?_⟩
  have hslope : V.slope x1 x1 y1 y1 = ln.eval u / ld.eval u := by
    rw [Affine.slope_of_Y_ne rfl hyne]
    simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3, ha4, x1, y1, ln, ld,
      eval_add, eval_mul, eval_pow, eval_ofNat]
    have hden : pt.py.eval u / pt.qy.eval u - -(pt.py.eval u / pt.qy.eval u) - 0 * (pt.px.eval u / pt.qx.eval u) - 0 ≠ 0 := by
      simpa [WeierstrassCurve.Affine.negY, ha1, ha3, x1, y1] using sub_ne_zero.mpr hyne
    field_simp [hqx, hqy, hpy_ne, h2K]
    ring
  have haddX : V.addX x1 x1 (V.slope x1 x1 y1 y1) = px2.eval u / qx2.eval u := by
    rw [hslope, Affine.addX, ha1, ha2]
    simp only [x1, px2, qx2, eval_sub, eval_mul, eval_pow, eval_ofNat]
    field_simp [hqx, hld]
    ring
  have haddY : V.addY x1 x1 y1 (V.slope x1 x1 y1 y1) = py2.eval u / qy2.eval u := by
    rw [Affine.addY, Affine.negY, Affine.negAddY, haddX, hslope, ha1, ha3]
    simp only [x1, y1, py2, qy2, eval_neg, eval_add, eval_sub, eval_mul]
    field_simp [hqx, hqy, hld, hqx2]
    ring
  have hns_add : V.Nonsingular (V.addX x1 x1 (V.slope x1 x1 y1 y1))
      (V.addY x1 x1 y1 (V.slope x1 x1 y1 y1)) :=
    Affine.nonsingular_add hns hns fun hxy => hyne hxy.right
  have hns' : V.Nonsingular (px2.eval u / qx2.eval u) (py2.eval u / qy2.eval u) := by
    rwa [← haddX, ← haddY]
  refine ⟨hns', ?_⟩
  have hsum : (e r hr (v + v)).val = (e r hr v).val + (e r hr v).val := by
    rw [map_add]
    rfl
  rw [hsum, heq, Affine.Point.add_self_of_Y_ne hyne]
  congr 1

private noncomputable def polyPt_add {a b : ℚ[X]} {S : Set ℚ}
    {e : ∀ r ∈ S, (ZMod 5 × ZMod 5) ≃+ TGroup a b r} {v w : ZMod 5 × ZMod 5}
    (hvw : v ≠ w) (hvnw : v ≠ -w)
    (pt1 : PolyPt a b S e v) (pt2 : PolyPt a b S e w) : PolyPt a b S e (v + w) := by
  let d : K[X] := pt1.px * pt2.qx - pt2.px * pt1.qx
  let ln : K[X] := (pt1.py * pt2.qy - pt2.py * pt1.qy) * pt1.qx * pt2.qx
  let ld : K[X] := d * pt1.qy * pt2.qy
  let px3 : K[X] := ln ^ 2 * pt1.qx * pt2.qx - (pt1.px * pt2.qx + pt2.px * pt1.qx) * ld ^ 2
  let qx3 : K[X] := ld ^ 2 * pt1.qx * pt2.qx
  let py3 : K[X] := -(ln * (px3 * pt1.qx - pt1.px * qx3) * pt1.qy + pt1.py * ld * qx3 * pt1.qx)
  let qy3 : K[X] := ld * qx3 * pt1.qx * pt1.qy
  refine ⟨px3, qx3, py3, qy3, fun r hr => ?_⟩
  obtain ⟨hqx1, hqy1, hns1, heq1⟩ := pt1.spec r hr
  obtain ⟨hqx2, hqy2, hns2, heq2⟩ := pt2.spec r hr
  set u := algebraMap ℚ K r
  set V := ((ECurve a b r).baseChange K).toAffine
  set x1 : K := pt1.px.eval u / pt1.qx.eval u
  set y1 : K := pt1.py.eval u / pt1.qy.eval u
  set x2 : K := pt2.px.eval u / pt2.qx.eval u
  set y2 : K := pt2.py.eval u / pt2.qy.eval u
  have ha1 : V.a₁ = 0 := by simp [V, ECurve, WeierstrassCurve.baseChange]
  have ha2 : V.a₂ = 0 := by simp [V, ECurve, WeierstrassCurve.baseChange]
  have ha3 : V.a₃ = 0 := by simp [V, ECurve, WeierstrassCurve.baseChange]
  have hxne : x1 ≠ x2 := by
    intro hxeq
    rcases (Affine.Point.X_eq_iff (h₁ := hns1) (h₂ := hns2)).mp hxeq with h1 | h2
    · have : e r hr v = e r hr w := Subtype.ext (heq1.trans (h1.trans heq2.symm))
      exact hvw ((e r hr).injective this)
    · have : e r hr v = e r hr (-w) := by
        apply Subtype.ext
        rw [heq1, h2, ← heq2, map_neg]
        rfl
      exact hvnw ((e r hr).injective this)
  have hd : d.eval u ≠ 0 := by
    intro h0
    apply hxne
    simp only [d, eval_sub, eval_mul] at h0
    have heq : pt1.px.eval u * pt2.qx.eval u = pt2.px.eval u * pt1.qx.eval u := sub_eq_zero.mp h0
    change pt1.px.eval u / pt1.qx.eval u = pt2.px.eval u / pt2.qx.eval u
    rw [div_eq_div_iff hqx1 hqx2]
    exact heq
  have hld : ld.eval u ≠ 0 := by
    simp only [ld, eval_mul]
    exact mul_ne_zero (mul_ne_zero hd hqy1) hqy2
  have hqx3 : qx3.eval u ≠ 0 := by
    simp only [qx3, eval_mul, eval_pow]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hld) hqx1) hqx2
  have hqy3 : qy3.eval u ≠ 0 := by
    simp only [qy3, eval_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hld hqx3) hqx1) hqy1
  refine ⟨hqx3, hqy3, ?_⟩
  have hslope : V.slope x1 x2 y1 y2 = ln.eval u / ld.eval u := by
    rw [Affine.slope_of_X_ne hxne]
    simp only [x1, y1, x2, y2, ln, ld, d, eval_sub, eval_mul]
    have hxsub : pt1.px.eval u / pt1.qx.eval u - pt2.px.eval u / pt2.qx.eval u ≠ 0 :=
      sub_ne_zero.mpr hxne
    field_simp [hqx1, hqy1, hqx2, hqy2, hd]
  have haddX : V.addX x1 x2 (V.slope x1 x2 y1 y2) = px3.eval u / qx3.eval u := by
    rw [hslope, Affine.addX, ha1, ha2]
    simp only [x1, x2, px3, qx3, eval_add, eval_sub, eval_mul, eval_pow]
    field_simp [hqx1, hqx2, hld]
    ring
  have haddY : V.addY x1 x2 y1 (V.slope x1 x2 y1 y2) = py3.eval u / qy3.eval u := by
    rw [Affine.addY, Affine.negY, Affine.negAddY, haddX, hslope, ha1, ha3]
    simp only [x1, y1, py3, qy3, eval_neg, eval_add, eval_sub, eval_mul]
    field_simp [hqx1, hqy1, hld, hqx3]
    ring
  have hns_add : V.Nonsingular (V.addX x1 x2 (V.slope x1 x2 y1 y2))
      (V.addY x1 x2 y1 (V.slope x1 x2 y1 y2)) :=
    Affine.nonsingular_add hns1 hns2 fun hxy => hxne hxy.left
  have hns' : V.Nonsingular (px3.eval u / qx3.eval u) (py3.eval u / qy3.eval u) := by
    rwa [← haddX, ← haddY]
  refine ⟨hns', ?_⟩
  have hsum : (e r hr (v + w)).val = (e r hr v).val + (e r hr w).val := by
    rw [map_add]
    rfl
  rw [hsum, heq1, heq2, Affine.Point.add_of_X_ne hxne]
  congr 1

private lemma exists_polyPt {a b : ℚ[X]} {S : Set ℚ}
    {e : ∀ r ∈ S, (ZMod 5 × ZMod 5) ≃+ TGroup a b r}
    (pt10 : PolyPt a b S e (1, 0)) (pt01 : PolyPt a b S e (0, 1))
    (v : ZMod 5 × ZMod 5) (hv : v ≠ 0) : Nonempty (PolyPt a b S e v) := by
  have pt_left : ∀ c : ZMod 5, c ≠ 0 → Nonempty (PolyPt a b S e (c, 0)) := by
    intro c hc
    fin_cases c
    · exact absurd rfl hc
    · exact ⟨pt10⟩
    · have h2 : (1, 0) + (1, 0) = ((2 : ZMod 5), (0 : ZMod 5)) := by decide
      exact ⟨h2 ▸ polyPt_dbl (by decide) pt10⟩
    · have h3 : -((1, 0) + (1, 0)) = ((3 : ZMod 5), (0 : ZMod 5)) := by decide
      exact ⟨h3 ▸ polyPt_neg (polyPt_dbl (by decide) pt10)⟩
    · have h4 : -((1 : ZMod 5), (0 : ZMod 5)) = (4, 0) := by decide
      exact ⟨h4 ▸ polyPt_neg pt10⟩
  have pt_right : ∀ d : ZMod 5, d ≠ 0 → Nonempty (PolyPt a b S e (0, d)) := by
    intro d hd
    fin_cases d
    · exact absurd rfl hd
    · exact ⟨pt01⟩
    · have h2 : (0, 1) + (0, 1) = ((0 : ZMod 5), (2 : ZMod 5)) := by decide
      exact ⟨h2 ▸ polyPt_dbl (by decide) pt01⟩
    · have h3 : -((0, 1) + (0, 1)) = ((0 : ZMod 5), (3 : ZMod 5)) := by decide
      exact ⟨h3 ▸ polyPt_neg (polyPt_dbl (by decide) pt01)⟩
    · have h4 : -((0 : ZMod 5), (1 : ZMod 5)) = (0, 4) := by decide
      exact ⟨h4 ▸ polyPt_neg pt01⟩
  rcases v with ⟨c, d⟩
  by_cases hd : d = 0
  · subst hd
    have hc : c ≠ 0 := fun h => hv (by simp [h])
    exact pt_left c hc
  · by_cases hc : c = 0
    · subst hc
      exact pt_right d hd
    · obtain ⟨p1⟩ := pt_left c hc
      obtain ⟨p2⟩ := pt_right d hd
      have hvw : (c, (0 : ZMod 5)) ≠ (0, d) := fun h => hc (congrArg Prod.fst h)
      have hvnw : (c, (0 : ZMod 5)) ≠ -((0 : ZMod 5), d) :=
        fun h => hc (by simpa using congrArg Prod.fst h)
      have hsum : (c, (0 : ZMod 5)) + (0, d) = (c, d) := by simp
      exact ⟨hsum ▸ polyPt_add hvw hvnw p1 p2⟩

private lemma poly_eq_zero_of_infinite_roots {P : K[X]} {U : Set K}
    (hU : U.Infinite) (hzero : ∀ u ∈ U, P.eval u = 0) : P = 0 := by
  by_contra hP
  have hsub : U ⊆ (P.roots.toFinset : Set K) := by
    intro u hu
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    exact hzero u hu
  exact hU ((P.roots.toFinset.finite_toSet).subset hsub)

private lemma eval_map_algEquiv (σ : K ≃ₐ[ℚ] K) (p : K[X]) (r : ℚ) :
    σ.toAlgHom (p.eval (algebraMap ℚ K r)) = (p.map σ.toRingHom).eval (algebraMap ℚ K r) := by
  have hfix : σ.toRingHom (algebraMap ℚ K r) = algebraMap ℚ K r := σ.commutes r
  calc
    σ.toAlgHom (p.eval (algebraMap ℚ K r))
        = (p.map σ.toRingHom).eval (σ.toRingHom (algebraMap ℚ K r)) :=
            (Polynomial.eval_map_apply (f := σ.toRingHom) (x := algebraMap ℚ K r) (p := p)).symm
    _ = (p.map σ.toRingHom).eval (algebraMap ℚ K r) := by rw [hfix]

private noncomputable def galoisAct (a b : ℚ[X]) (r : ℚ) (σ : K ≃ₐ[ℚ] K) :
    TGroup a b r →+ TGroup a b r where
  toFun P :=
    ⟨Affine.Point.map (W' := (ECurve a b r).toAffine) σ.toAlgHom P.val, by
      have h5P : (5 : ℕ) • P.val = 0 := P.property
      change (5 : ℕ) • Affine.Point.map (W' := (ECurve a b r).toAffine) σ.toAlgHom P.val = 0
      rw [← map_nsmul, h5P, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ P.val Q.val)

private lemma const_galois_vec {a b : ℚ[X]} {S : Set ℚ} (hS : S.Infinite)
    {e : ∀ r ∈ S, (ZMod 5 × ZMod 5) ≃+ TGroup a b r}
    (pt10 : PolyPt a b S e (1, 0)) (pt01 : PolyPt a b S e (0, 1))
    (σ : K ≃ₐ[ℚ] K) (v : ZMod 5 × ZMod 5) (hv : v ≠ 0)
    (px0 py0 : K[X])
    (hsec : ∀ r (hr : r ∈ S),
      let u := algebraMap ℚ K r
      ∃ h : ((ECurve a b r).baseChange K).toAffine.Nonsingular (px0.eval u) (py0.eval u),
        (e r hr v).val = Affine.Point.some _ _ h) :
    ∃ w0 : ZMod 5 × ZMod 5, ∀ r (hr : r ∈ S),
      (e r hr).symm (galoisAct a b r σ (e r hr v)) = w0 := by
  let g : ↥S → ZMod 5 × ZMod 5 := fun r =>
    (e r.1 r.2).symm (galoisAct a b r.1 σ (e r.1 r.2 v))
  have : Infinite ↥S := Set.infinite_coe_iff.mpr hS
  obtain ⟨w0, hw0_inf⟩ := Finite.exists_infinite_fiber g
  have hw0_inf' : (g ⁻¹' {w0}).Infinite := Set.infinite_coe_iff.mp hw0_inf
  have hw0_ne : w0 ≠ 0 := by
    obtain ⟨⟨r, hr⟩, hrw⟩ := hw0_inf'.nonempty
    change g ⟨r, hr⟩ = w0 at hrw
    intro h0
    rw [h0] at hrw
    have hact0 : galoisAct a b r σ (e r hr v) = 0 := by
      have := congrArg (e r hr) hrw
      simpa [g] using this
    have hmap0 : Affine.Point.map (W' := (ECurve a b r).toAffine) σ.toAlgHom (e r hr v).val = 0 :=
      congrArg Subtype.val hact0
    have hval0 : (e r hr v).val = 0 :=
      Affine.Point.map_injective (W' := (ECurve a b r).toAffine) σ.toAlgHom
        (hmap0.trans (Affine.Point.map_zero _).symm)
    have : e r hr v = 0 := Subtype.ext hval0
    exact hv ((e r hr).injective (this.trans (map_zero _).symm))
  obtain ⟨ptw⟩ := exists_polyPt pt10 pt01 w0 hw0_ne
  let pxσ : K[X] := px0.map σ.toRingHom
  let pyσ : K[X] := py0.map σ.toRingHom
  let U : Set K := (fun r : ↥S => algebraMap ℚ K r.1) '' (g ⁻¹' {w0})
  have hU_inf : U.Infinite := by
    have hinj : Function.Injective (fun r : ↥S => algebraMap ℚ K r.1) :=
      (RingHom.injective (algebraMap ℚ K)).comp Subtype.val_injective
    exact hw0_inf'.image hinj.injOn
  have hpolyX : pxσ * ptw.qx - ptw.px = 0 := by
    apply poly_eq_zero_of_infinite_roots hU_inf
    rintro _ ⟨⟨r, hr⟩, hrw, rfl⟩
    change g ⟨r, hr⟩ = w0 at hrw
    have hact : galoisAct a b r σ (e r hr v) = e r hr w0 := by
      have := congrArg (e r hr) hrw
      simpa [g] using this
    obtain ⟨hsec_ns, hsec_eq⟩ := hsec r hr
    obtain ⟨hqx, _, hptw_ns, hptw_eq⟩ := ptw.spec r hr
    have hpt_eq : Affine.Point.map (W' := (ECurve a b r).toAffine) σ.toAlgHom (e r hr v).val =
        (e r hr w0).val := congrArg Subtype.val hact
    rw [hsec_eq, Affine.Point.map_some, hptw_eq, Affine.Point.some.injEq] at hpt_eq
    have hx_eq : pxσ.eval (algebraMap ℚ K r) =
        ptw.px.eval (algebraMap ℚ K r) / ptw.qx.eval (algebraMap ℚ K r) := by
      rw [← eval_map_algEquiv σ px0 r]
      exact hpt_eq.1
    simp only [eval_sub, eval_mul]
    rw [hx_eq, div_mul_cancel₀ _ hqx, sub_self]
  have hpolyY : pyσ * ptw.qy - ptw.py = 0 := by
    apply poly_eq_zero_of_infinite_roots hU_inf
    rintro _ ⟨⟨r, hr⟩, hrw, rfl⟩
    change g ⟨r, hr⟩ = w0 at hrw
    have hact : galoisAct a b r σ (e r hr v) = e r hr w0 := by
      have := congrArg (e r hr) hrw
      simpa [g] using this
    obtain ⟨hsec_ns, hsec_eq⟩ := hsec r hr
    obtain ⟨_, hqy, hptw_ns, hptw_eq⟩ := ptw.spec r hr
    have hpt_eq : Affine.Point.map (W' := (ECurve a b r).toAffine) σ.toAlgHom (e r hr v).val =
        (e r hr w0).val := congrArg Subtype.val hact
    rw [hsec_eq, Affine.Point.map_some, hptw_eq, Affine.Point.some.injEq] at hpt_eq
    have hy_eq : pyσ.eval (algebraMap ℚ K r) =
        ptw.py.eval (algebraMap ℚ K r) / ptw.qy.eval (algebraMap ℚ K r) := by
      rw [← eval_map_algEquiv σ py0 r]
      exact hpt_eq.2
    simp only [eval_sub, eval_mul]
    rw [hy_eq, div_mul_cancel₀ _ hqy, sub_self]
  refine ⟨w0, fun r hr => ?_⟩
  apply (e r hr).injective
  rw [AddEquiv.apply_symm_apply]
  apply Subtype.ext
  obtain ⟨hsec_ns, hsec_eq⟩ := hsec r hr
  obtain ⟨hqx, hqy, hptw_ns, hptw_eq⟩ := ptw.spec r hr
  change Affine.Point.map (W' := (ECurve a b r).toAffine) σ.toAlgHom (e r hr v).val =
    (e r hr w0).val
  rw [hsec_eq, Affine.Point.map_some, hptw_eq, Affine.Point.some.injEq]
  constructor
  · have hx0 := congrArg (fun p : K[X] => p.eval (algebraMap ℚ K r)) hpolyX
    simp only [eval_sub, eval_mul, eval_zero] at hx0
    rw [eval_map_algEquiv σ px0 r]
    exact (eq_div_iff hqx).mpr (sub_eq_zero.mp hx0)
  · have hy0 := congrArg (fun p : K[X] => p.eval (algebraMap ℚ K r)) hpolyY
    simp only [eval_sub, eval_mul, eval_zero] at hy0
    rw [eval_map_algEquiv σ py0 r]
    exact (eq_div_iff hqy).mpr (sub_eq_zero.mp hy0)

end HasseWeilGaloisConst

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro a b K x y z w S hS E T hframe s hs t ht
  let e : ∀ r ∈ S, (ZMod 5 × ZMod 5) ≃+ HasseWeilGaloisConst.TGroup a b r :=
    fun r hr => (hframe r hr).choose
  have he_spec : ∀ r (hr : r ∈ S),
      let V := ((HasseWeilGaloisConst.ECurve a b r).baseChange HasseWeilGaloisConst.K).toAffine
      let u := algebraMap ℚ HasseWeilGaloisConst.K r
      ∃ (h : V.Nonsingular (x.eval u) (y.eval u)) (k : V.Nonsingular (z.eval u) (w.eval u)),
        (e r hr (1, 0)).val = Affine.Point.some _ _ h ∧
        (e r hr (0, 1)).val = Affine.Point.some _ _ k :=
    fun r hr => (hframe r hr).choose_spec
  let pt10 : HasseWeilGaloisConst.PolyPt a b S e (1, 0) :=
    { px := x, qx := 1, py := y, qy := 1
      spec := fun r hr => by
        obtain ⟨h, _, h10, _⟩ := he_spec r hr
        refine ⟨by simp, by simp, ?_⟩
        simpa using ⟨h, h10⟩ }
  let pt01 : HasseWeilGaloisConst.PolyPt a b S e (0, 1) :=
    { px := z, qx := 1, py := w, qy := 1
      spec := fun r hr => by
        obtain ⟨_, k, _, h01⟩ := he_spec r hr
        refine ⟨by simp, by simp, ?_⟩
        simpa using ⟨k, h01⟩ }
  refine ⟨(e s hs).symm.trans (e t ht), ?_⟩
  intro σ P Q hPQ
  obtain ⟨w1, hw1⟩ := HasseWeilGaloisConst.const_galois_vec hS pt10 pt01 σ (1, 0) (by decide) x y
    (fun r hr => by
      obtain ⟨h, _, h10, _⟩ := he_spec r hr
      exact ⟨h, h10⟩)
  obtain ⟨w2, hw2⟩ := HasseWeilGaloisConst.const_galois_vec hS pt10 pt01 σ (0, 1) (by decide) z w
    (fun r hr => by
      obtain ⟨_, k, _, h01⟩ := he_spec r hr
      exact ⟨k, h01⟩)
  set v : ZMod 5 × ZMod 5 := (e s hs).symm P
  have hv_decomp : v = v.1.val • ((1 : ZMod 5), (0 : ZMod 5)) + v.2.val • ((0 : ZMod 5), (1 : ZMod 5)) := by
    ext
    · simp
    · simp
  have hAct_eq : ∀ r (hr : r ∈ S),
      (e r hr).symm (HasseWeilGaloisConst.galoisAct a b r σ (e r hr v)) =
        v.1.val • w1 + v.2.val • w2 := by
    intro r hr
    conv_lhs => rw [hv_decomp]
    simp only [map_add, map_nsmul, hw1 r hr, hw2 r hr]
  have hQ_eq : (e s hs).symm Q = v.1.val • w1 + v.2.val • w2 := by
    have hact_s : HasseWeilGaloisConst.galoisAct a b s σ P = Q := Subtype.ext hPQ
    have hPv : e s hs v = P := AddEquiv.apply_symm_apply (e s hs) P
    rw [← hact_s, ← hPv]
    exact hAct_eq s hs
  have hgoal_t : HasseWeilGaloisConst.galoisAct a b t σ (e t ht v) =
      e t ht ((e s hs).symm Q) := by
    apply (e t ht).symm.injective
    rw [AddEquiv.symm_apply_apply, hQ_eq]
    exact hAct_eq t ht
  exact congrArg Subtype.val hgoal_t
