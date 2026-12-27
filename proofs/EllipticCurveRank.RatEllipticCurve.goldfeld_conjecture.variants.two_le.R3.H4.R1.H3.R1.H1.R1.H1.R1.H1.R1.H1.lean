import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-! Lift primary two-torsion cohomology classes from geometric two-torsion. -/

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1

open CategoryTheory Limits ContinuousCohomology TopRep WeierstrassCurve
open EllipticCurveRank Filter Polynomial
open scoped Classical Topology

noncomputable section

open private corankAtLeastTwo in OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1.H3
open private selmerTwoInf in corankAtLeastTwo
open private primaryTwoRep in selmerTwoInf
open private toPrimaryH1 in OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1.H1
open private toPrimary in toPrimaryH1
open private primary rep in toPrimary
open private stableSel in OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1.H2
open private sel in stableSel
open private forgetTorsion in sel
open private incl in forgetTorsion
open private K in rep
open private idG in toPrimaryH1
open private mem_primary_of_killed from OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1

universe u w
section Complex

variable {k : Type u} [Ring k] [TopologicalSpace k]
  (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)

private theorem iCycles_injective : Function.Injective (K.iCycles i) := by
  let e := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d i (i + 1))) = K.iCycles i :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = K.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

private theorem homologyπ_toCycles (b : K.X i) : K.homologyπ (i + 1) (K.toCycles i (i + 1) b) = 0 :=
  ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i (i + 1)) b

section

variable (e' : K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)))
  (he' : CategoryStruct.comp (K.homologyπ (i + 1)) e'.hom =
    TopModuleCat.cokerπ (K.toCycles i (i + 1)))

include he' in
private theorem surj_aux : Function.Surjective (K.homologyπ (i + 1)) := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (K.homologyπ (i + 1) z) = e'.hom x := (ConcreteCategory.congr_hom he' z).trans hz
  calc K.homologyπ (i + 1) z = e'.inv (e'.hom (K.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]

include he' in
private theorem zero_aux (z : K.cycles (i + 1)) (h : K.homologyπ (i + 1) z = 0) :
    ∃ b : K.X i, K.toCycles i (i + 1) b = z := by
  have h1 : (K.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (K.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  have h2 : z ∈ (K.toCycles i (i + 1)).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  exact h2

end

private noncomputable def cokerIso :
    K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)) :=
  IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1)))

private theorem cokerIso_spec :
    CategoryStruct.comp (K.homologyπ (i + 1)) (cokerIso K i).hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one

private theorem homologyπ_surjective : Function.Surjective (K.homologyπ (i + 1)) :=
  surj_aux K i _ (cokerIso_spec K i)

private theorem exists_toCycles_of_homologyπ_eq_zero (z : K.cycles (i + 1))
    (h : K.homologyπ (i + 1) z = 0) : ∃ b : K.X i, K.toCycles i (i + 1) b = z :=
  zero_aux K i _ (cokerIso_spec K i) z h

end Complex
private abbrev GalQ := Field.absoluteGaloisGroup ℚ

local instance (W : Affine ℚ) : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩

private theorem eval_quartic {F : Type*} [Field F] [IsAlgClosed F] (a b x : F) :
    ∃ t : F, (3 * t ^ 2 + a) ^ 2 = 4 * (t ^ 3 + a * t + b) * (2 * t + x) := by
  let p : F[X] := X ^ 4 - C (4 * x) * X ^ 3 - C (2 * a) * X ^ 2 -
    C (4 * a * x + 8 * b) * X + C (a ^ 2 - 4 * b * x)
  have hcoeff : p.coeff 4 = 1 := by
    simp only [p, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
    norm_num
  have hdeg : p.degree ≠ 0 := by
    intro hz
    have hle : 4 ≤ p.degree := le_degree_of_ne_zero (hcoeff ▸ one_ne_zero)
    norm_num [hz] at hle
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨t, ?_⟩
  have ht' : p.eval t = 0 := ht
  simp only [p, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] at ht'
  linear_combination ht'

private theorem short_double_surj {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (W : Affine F) [W.IsElliptic] (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) :
    Function.Surjective (fun P : W.Point => (2 : ℕ) • P) := by
  intro P
  cases P with
  | zero => exact ⟨0, nsmul_zero _⟩
  | some x y hxy =>
    have equation (u v : F) : W.Equation u v ↔ v ^ 2 = u ^ 3 + W.a₄ * u + W.a₆ := by
      simp [Affine.equation_iff, ha₁, ha₂, ha₃]
    obtain ⟨t, ht⟩ := eval_quartic W.a₄ W.a₆ x
    let f := t ^ 3 + W.a₄ * t + W.a₆
    have hf : f ≠ 0 := by
      intro h
      have hgrad : 3 * t ^ 2 + W.a₄ = 0 := by
        apply sq_eq_zero_iff.mp
        change _ = 4 * f * _ at ht
        simpa only [h, mul_zero, zero_mul] using ht
      have hz : W.Nonsingular t 0 := W.equation_iff_nonsingular.mp
        ((equation t 0).mpr (by simpa [f] using h.symm))
      simp [W.nonsingular_iff', ha₁, ha₂, ha₃, hgrad] at hz
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq f (n := 2) (by decide)
    have hu₀ : u ≠ 0 := by
      intro h
      exact hf (by simpa [h] using hu.symm)
    have huN : W.Nonsingular t u :=
      W.equation_iff_nonsingular.mp ((equation t u).mpr hu)
    have hneg : u ≠ W.negY t u := by
      simp only [Affine.negY, ha₁, ha₃, zero_mul, sub_zero]
      intro h
      exact hu₀ (by linear_combination h / 2)
    let Q : W.Point := .some t u huN
    let L := W.slope t t u u
    have hL : L = (3 * t ^ 2 + W.a₄) / (2 * u) := by
      dsimp only [L]
      rw [W.slope_of_Y_ne rfl hneg]
      simp only [Affine.negY, ha₁, ha₂, ha₃, mul_zero, zero_mul, add_zero, sub_zero]
      rw [show u - -u = 2 * u by ring]
    have hx : W.addX t t L = x := by
      simp only [Affine.addX, ha₁, ha₂, zero_mul, add_zero, sub_zero, hL]
      field_simp [hu₀]
      rw [hu]
      linear_combination ht
    have hd : (2 : ℕ) • Q = .some (W.addX t t L) (W.addY t t u L)
        (W.nonsingular_add huN huN fun h => hneg h.2) := by
      rw [two_nsmul]
      exact Affine.Point.add_some (fun h => hneg h.2)
    obtain ⟨v, hv, hdouble⟩ : ∃ (v : F) (hv : W.Nonsingular x v), (2 : ℕ) • Q = .some x v hv := by
      refine Eq.mp (congrArg (fun w => ∃ (v : F) (hv : W.Nonsingular w v),
        (2 : ℕ) • Q = .some w v hv) hx) ?_
      exact ⟨_, _, hd⟩
    have hsquare : v ^ 2 = y ^ 2 := ((equation x v).mp hv.1).trans (((equation x y).mp hxy.1).symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with h | h
    · subst v
      exact ⟨Q, hdouble⟩
    · refine ⟨-Q, ?_⟩
      change (2 : ℕ) • -Q = _
      rw [show (2 : ℕ) • -Q = -((2 : ℕ) • Q) by simp [two_nsmul], hdouble, Affine.Point.neg_some]
      rw [Affine.Point.some.injEq]
      exact ⟨rfl, by simp [Affine.negY, ha₁, ha₃, h]⟩
private theorem geometric_halving (W : Affine ℚ) (hW : W.IsElliptic)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) :
    Function.Surjective (fun P : W.galoisRepresentation.V => (2 : ℕ) • P) := by
  let V := W.baseChange (AlgebraicClosure ℚ)
  change Function.Surjective (fun P : V.Point => (2 : ℕ) • P)
  letI : W.IsElliptic := hW
  haveI : V.IsElliptic := inferInstanceAs (W.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
  exact short_double_surj V (by simp [V, ha₁]) (by simp [V, ha₂]) (by simp [V, ha₃])

section Orbit

variable {K : Type*} [Field K] {E : Affine K}

private theorem coordinate_locallyConstant (x : AlgebraicClosure K) :
    IsLocallyConstant (fun σ : Gal(AlgebraicClosure K/K) ↦ σ x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := stabilizer_isOpen_of_isIntegral (K := K) x
  have hc : Continuous (fun τ : Gal(AlgebraicClosure K/K) ↦ σ⁻¹ * τ) := continuous_const.mul continuous_id
  have h := (ho.preimage hc).mem_nhds (x := σ) (by simp)
  filter_upwards [h] with τ ht
  change ((σ⁻¹ * τ) x) = x at ht
  simpa using congrArg σ ht

private theorem geometricOrbit_locallyConstant (P : Affine.Point (E⁄(AlgebraicClosure K))) :
    IsLocallyConstant (fun σ : Field.absoluteGaloisGroup K ↦ Affine.Point.map (W' := E) σ.toAlgHom P) := by
  cases P with
  | zero => exact IsLocallyConstant.const _
  | some x y h =>
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(coordinate_locallyConstant x).eventually_eq σ,(coordinate_locallyConstant y).eventually_eq σ] with τ hx hy
    simp only [Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨hx,hy⟩

end Orbit
private def cycleKernelIso (X : TopRep ℤ GalQ) :
    cocycles X 1 ≅ TopModuleCat.ker ((homogeneousCochains X).d 1 2) :=
  IsLimit.conePointUniqueUpToIso ((homogeneousCochains X).cyclesIsKernel 1 2 (by simp))
    (TopModuleCat.isLimitKer ((homogeneousCochains X).d 1 2))

private lemma cycleKernelIso_inv (X : TopRep ℤ GalQ)
    (p : TopModuleCat.ker ((homogeneousCochains X).d 1 2)) :
    (homogeneousCochains X).iCycles 1 ((cycleKernelIso X).inv p) = p.1 := by
  have h := IsLimit.conePointUniqueUpToIso_inv_comp
    ((homogeneousCochains X).cyclesIsKernel 1 2 (by simp))
    (TopModuleCat.isLimitKer ((homogeneousCochains X).d 1 2)) WalkingParallelPair.zero
  exact ConcreteCategory.congr_hom h p

private lemma half_primary (W : Affine ℚ)
    (hdiv : Function.Surjective (fun p : W.galoisRepresentation.V ↦ (2 : ℕ) • p))
    (a : primaryTwoRep W) : ∃ q : primaryTwoRep W, (2 : ℕ) • q = a := by
  obtain ⟨q, hq⟩ := hdiv a.1
  change (2 : ℕ) • q = a.1 at hq
  obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem _ _ a.1).mp a.2
  rw [Submodule.mem_torsionBySet_iff] at hn
  have hpow : (2 : ℤ) ^ n ∈ (Ideal.span {(2 : ℤ)}) ^ n := by
    rw [Ideal.span_singleton_pow]
    exact Ideal.subset_span (Set.mem_singleton _)
  have ha : (2 ^ n : ℕ) • a.1 = 0 := by exact_mod_cast hn ⟨_, hpow⟩
  have hkill : (2 ^ (n + 1) : ℕ) • q = 0 := by
    rw [pow_succ', mul_nsmul, hq, ha]
  exact ⟨⟨q, mem_primary_of_killed W (n + 1) q hkill⟩, Subtype.ext hq⟩

private def primaryIncl (W : Affine ℚ) : res idG (primaryTwoRep W) ⟶ W.galoisRepresentation :=
  ConcreteCategory.ofHom (C := TopRep ℤ _)
    ⟨⟨(primary W).subtype, continuous_subtype_val⟩,
      fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩

private lemma selmer_of_lift {W : Affine ℚ}
    (y : continuousCohomology 1 (rep W 2))
    (h : toPrimaryH1 W 1 y ∈ selmerTwoInf W) : y ∈ sel W 0 := by
  change map idG (primaryIncl W) 1 (map idG (toPrimary W 1) 1 y) ∈ W.tateShafarevich at h
  have he : (toPrimary W 1 ≫ primaryIncl W) = incl W 2 := by
    ext z
    rfl
  have hc : map idG (toPrimary W 1 ≫ primaryIncl W) 1 =
      map idG (toPrimary W 1) 1 ≫ map idG (primaryIncl W) 1 :=
    map_comp idG idG (toPrimary W 1) (primaryIncl W) 1
  rw [he] at hc
  change map idG (incl W 2) 1 y ∈ W.tateShafarevich
  rwa [ConcreteCategory.congr_hom hc y]

private def orbit (W : Affine ℚ) (q : primaryTwoRep W) :
    (homogeneousCochains (primaryTwoRep W)).X 0 := by
  let V := primaryTwoRep W
  have hc : Continuous (fun σ : GalQ ↦ (V.ρ σ q).1) :=
    (IsLocallyConstant.continuous (geometricOrbit_locallyConstant (E := W) q.1) :
      Continuous (fun σ : GalQ ↦ (W.galoisRepresentation.ρ σ q.1 : W.galoisRepresentation.V)))
  let f : C(GalQ, V) :=
    ⟨fun σ ↦ V.ρ σ q, hc.subtype_mk (fun σ ↦ (V.ρ σ q).2)⟩
  refine ⟨f, fun g ↦ ?_⟩
  ext s
  change V.ρ g (V.ρ (g⁻¹ * s) q) = V.ρ s q
  have h := congrArg (fun t ↦ t q) (map_mul V.ρ g (g⁻¹ * s))
  rw [mul_inv_cancel_left] at h
  exact h.symm

private lemma double_orbit (W : Affine ℚ) (q : primaryTwoRep W) :
    (2 : ℕ) • orbit W q = orbit W ((2 : ℕ) • q) := by
  apply Subtype.ext
  ext s
  exact (map_nsmul ((primaryTwoRep W).ρ s) 2 q).symm

private lemma orbit_of_cochain (W : Affine ℚ)
    (b : (homogeneousCochains (primaryTwoRep W)).X 0) : orbit W (b.1 1) = b := by
  apply Subtype.ext
  ext s
  have h : (primaryTwoRep W).ρ s (b.1 (s⁻¹ * s)) = b.1 s :=
    DFunLike.congr_fun (b.2 s) s
  change (primaryTwoRep W).ρ s (b.1 1) = b.1 s
  simpa only [inv_mul_cancel] using h

private lemma degreeOneDifferential (X : TopRep ℤ GalQ)
    (f : (homogeneousCochains X).X 1) (r s t : GalQ) :
    (((homogeneousCochains X).d 1 2).hom f).1 r s t =
      f.1 s t - (f.1 r t - f.1 r s) := by
  rw [homogeneousCochains.d_apply]
  rfl

set_option maxHeartbeats 900000 in
/-- A primary-valued cycle killed by doubling takes values in geometric two-torsion. -/
private lemma lift_two_cocycle (W : Affine ℚ) (z : cocycles (primaryTwoRep W) 1)
    (hz : (2 : ℕ) • z = 0) :
    ∃ u : cocycles (rep W 2) 1, cocyclesMap idG (toPrimary W 1) 1 u = z := by
  let V := primaryTwoRep W
  let f := (homogeneousCochains V).iCycles 1 z
  have hzero (s t : GalQ) : (2 : ℕ) • (f.1 s t).1 = 0 := by
    have h : (2 : ℕ) • f = 0 := by
      change (2 : ℕ) • (homogeneousCochains V).iCycles 1 z = 0
      rw [← map_nsmul, hz, map_zero]
    exact congrArg (fun b : (homogeneousCochains V).X 1 ↦ (b.1 s t).1) h
  have hdf : (homogeneousCochains V).d 1 2 f = 0 :=
    ConcreteCategory.congr_hom ((homogeneousCochains V).iCycles_d 1 2) z
  have hsplit (s t : GalQ) : f.1 s t = f.1 1 t - f.1 1 s := by
    have e := degreeOneDifferential V f 1 s t
    change ((homogeneousCochains V).d 1 2 f).1 1 s t = _ at e
    rw [hdf] at e
    exact sub_eq_zero.mp e.symm
  have hcont : Continuous (fun st : GalQ × GalQ ↦ (f.1 st.1 st.2).1) := by
    have hc := (f.1 1).continuous
    have hh : Continuous (fun st : GalQ × GalQ ↦ f.1 st.1 st.2) := by
      exact ((hc.comp continuous_snd).sub (hc.comp continuous_fst)).congr
        (fun st ↦ (hsplit st.1 st.2).symm)
    exact continuous_subtype_val.comp hh
  let F : C(GalQ × GalQ, K W 2) :=
    ⟨fun st ↦ ⟨(f.1 st.1 st.2).1, hzero st.1 st.2⟩,
      hcont.subtype_mk (fun st ↦ hzero st.1 st.2)⟩
  let b : (homogeneousCochains (rep W 2)).X 1 := ⟨F.curry, by
    intro g
    apply ContinuousMap.ext
    intro s
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    have e : V.ρ g (f.1 (g⁻¹ * s) (g⁻¹ * t)) = f.1 s t :=
      DFunLike.congr_fun (DFunLike.congr_fun (f.2 g) s) t
    change W.galoisRepresentation.ρ g (f.1 (g⁻¹ * s) (g⁻¹ * t)).1 = (f.1 s t).1
    exact congrArg Subtype.val e⟩
  have hb : (homogeneousCochains (rep W 2)).d 1 2 b = 0 := by
    apply Subtype.ext
    ext r s t
    have e := congrArg (fun c : (homogeneousCochains V).X 2 ↦ (c.1 r s t).1) hdf
    have eV := congrArg Subtype.val (degreeOneDifferential V f r s t)
    have eK := congrArg Subtype.val (degreeOneDifferential (rep W 2) b r s t)
    exact eK.trans (eV.symm.trans e)
  let d : TopModuleCat.ker ((homogeneousCochains (rep W 2)).d 1 2) := ⟨b, hb⟩
  let u := (cycleKernelIso (rep W 2)).inv d
  refine ⟨u, ?_⟩
  apply iCycles_injective (homogeneousCochains V) 1
  have e := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap idG (toPrimary W 1)) 1) u
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e
  have hu : (homogeneousCochains (rep W 2)).iCycles 1 u = b := cycleKernelIso_inv (rep W 2) d
  change (homogeneousCochains V).iCycles 1 (cocyclesMap idG (toPrimary W 1) 1 u) =
    ((cochainsMap idG (toPrimary W 1)).f 1) ((homogeneousCochains (rep W 2)).iCycles 1 u) at e
  rw [e, hu]
  apply Subtype.ext
  ext s t
  apply Subtype.ext
  rfl

/-- Subtract a coboundary so that the representative itself is killed by doubling. -/
private lemma lift_class (W : Affine ℚ)
    (hdiv : Function.Surjective (fun p : W.galoisRepresentation.V ↦ (2 : ℕ) • p))
    (x : continuousCohomology 1 (primaryTwoRep W)) (hx : (2 : ℕ) • x = 0) :
    ∃ y : continuousCohomology 1 (rep W 2), toPrimaryH1 W 1 y = x := by
  let V := primaryTwoRep W
  let C := homogeneousCochains V
  obtain ⟨z, hz⟩ := homologyπ_surjective C 0 x
  have h2 : C.homologyπ 1 ((2 : ℕ) • z) = 0 := by
    rw [map_nsmul, hz, hx]
  obtain ⟨b, hb⟩ := exists_toCycles_of_homologyπ_eq_zero C 0 _ h2
  obtain ⟨q, hq⟩ := half_primary W hdiv (b.1 1)
  let c := orbit W q
  let z' := z - C.toCycles 0 1 c
  have hz' : (2 : ℕ) • z' = 0 := by
    change (2 : ℕ) • (z - C.toCycles 0 1 c) = 0
    rw [smul_sub, ← map_nsmul, show (2 : ℕ) • c = b by
      rw [show c = orbit W q from rfl, double_orbit, hq, orbit_of_cochain], hb, sub_self]
  obtain ⟨u, hu⟩ := lift_two_cocycle W z' hz'
  refine ⟨π (rep W 2) 1 u, ?_⟩
  change map idG (toPrimary W 1) 1 (π (rep W 2) 1 u) = x
  rw [show map idG (toPrimary W 1) 1 (π (rep W 2) 1 u) = π V 1 (cocyclesMap idG (toPrimary W 1) 1 u)
    from ConcreteCategory.congr_hom (π_map idG (toPrimary W 1) 1) u, hu]
  change C.homologyπ 1 (z - C.toCycles 0 1 c) = x
  rw [map_sub, hz, homologyπ_toCycles, sub_zero]

theorem lift_to_finite : OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro E d hd x hx
  let W := E.quadraticTwist d
  obtain ⟨y, hy⟩ := lift_class W (geometric_halving W (E.isElliptic_quadraticTwist hd) rfl rfl rfl) x.1
    (congrArg Subtype.val hx)
  exact ⟨⟨y, selmer_of_lift y (by rw [hy]; exact x.2)⟩, hy⟩

end
end OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1.lift_to_finite
