import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1
import Mathlib

/-! Transport the primary Selmer classes along a rational square scaling of the curve. -/

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H2

open EllipticCurveRank CategoryTheory ContinuousCohomology TopRep WeierstrassCurve
open WeierstrassCurve.Affine
open scoped Classical Topology

noncomputable section

open private primaryTwoRep selmerTwoInf corankAtLeastTwo from
  OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1

section PointScale

variable {F : Type*} [Field F]

private def shortCurve (A B : F) : Affine F :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := A, a₆ := B }

private lemma nonsingular_scale {A B u x y : F} (hu : u ≠ 0) :
    (shortCurve (u ^ 4 * A) (u ^ 6 * B)).Nonsingular (u ^ 2 * x) (u ^ 3 * y) ↔
      (shortCurve A B).Nonsingular x y := by
  simp only [nonsingular_iff', equation_iff, shortCurve, zero_mul, mul_zero,
    add_zero, zero_sub]
  have heq : (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + u ^ 4 * A * (u ^ 2 * x) + u ^ 6 * B ↔
      y ^ 2 = x ^ 3 + A * x + B := by
    calc
      _ ↔ u ^ 6 * y ^ 2 = u ^ 6 * (x ^ 3 + A * x + B) := by ring_nf
      _ ↔ _ := mul_right_inj' (pow_ne_zero 6 hu)
  rw [heq]
  have hx : -(3 * (u ^ 2 * x) ^ 2 + u ^ 4 * A) = u ^ 4 * (-(3 * x ^ 2 + A)) := by ring
  have hy : 2 * (u ^ 3 * y) = u ^ 3 * (2 * y) := by ring
  rw [hx, hy]
  simp [pow_ne_zero _ hu]

private lemma slope_scale {A B u : F} (hu : u ≠ 0) (x₁ x₂ y₁ y₂ : F) :
    (shortCurve (u ^ 4 * A) (u ^ 6 * B)).slope (u ^ 2 * x₁) (u ^ 2 * x₂)
        (u ^ 3 * y₁) (u ^ 3 * y₂) =
      u * (shortCurve A B).slope x₁ x₂ y₁ y₂ := by
  simp only [Affine.slope, negY, shortCurve, zero_mul, mul_zero, add_zero, sub_zero]
  have hy : u ^ 3 * y₁ = -(u ^ 3 * y₂) ↔ y₁ = -y₂ := by
    rw [← mul_neg, mul_right_inj' (pow_ne_zero 3 hu)]
  simp only [mul_right_inj' (pow_ne_zero 2 hu), hy]
  split_ifs
  · simp
  · calc
      _ = (u ^ 3 * (u * (3 * x₁ ^ 2 + A))) / (u ^ 3 * (y₁ - -y₁)) := by
        congr 1 <;> ring
      _ = _ := by rw [mul_div_mul_left _ _ (pow_ne_zero 3 hu), mul_div_assoc]
  · calc
      _ = (u ^ 2 * (u * (y₁ - y₂))) / (u ^ 2 * (x₁ - x₂)) := by
        congr 1 <;> ring
      _ = _ := by rw [mul_div_mul_left _ _ (pow_ne_zero 2 hu), mul_div_assoc]

private def scaleMap (A B u : F) (hu : u ≠ 0) :
    (shortCurve A B).Point → (shortCurve (u ^ 4 * A) (u ^ 6 * B)).Point
  | .zero => .zero
  | .some x y h => .some (u ^ 2 * x) (u ^ 3 * y) ((nonsingular_scale hu).mpr h)

private lemma scaleMap_add (A B u : F) (hu : u ≠ 0)
    (P Q : (shortCurve A B).Point) :
    scaleMap A B u hu (P + Q) = scaleMap A B u hu P + scaleMap A B u hu Q := by
  cases P with
  | zero => rfl
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      have hvert :
          (u ^ 2 * x₁ = u ^ 2 * x₂ ∧
            u ^ 3 * y₁ = (shortCurve (u ^ 4 * A) (u ^ 6 * B)).negY (u ^ 2 * x₂) (u ^ 3 * y₂)) ↔
          (x₁ = x₂ ∧ y₁ = (shortCurve A B).negY x₂ y₂) := by
        simp only [negY, shortCurve, zero_mul, sub_zero, ← mul_neg,
          mul_right_inj' (pow_ne_zero 2 hu), mul_right_inj' (pow_ne_zero 3 hu)]
      by_cases hxy : x₁ = x₂ ∧ y₁ = (shortCurve A B).negY x₂ y₂
      · rw [Point.add_of_Y_eq hxy.1 hxy.2]
        change 0 = Point.some _ _ _ + Point.some _ _ _
        rw [Point.add_of_Y_eq (hvert.mpr hxy).1 (hvert.mpr hxy).2]
      · have hxy' := mt hvert.mp hxy
        rw [Point.add_some hxy]
        change Point.some _ _ _ = Point.some _ _ _ + Point.some _ _ _
        rw [Point.add_some hxy']
        simp only [Point.some.injEq]
        constructor
        · rw [slope_scale hu]
          simp only [addX, shortCurve]
          ring
        · rw [slope_scale hu]
          simp only [addY, negY, negAddY, addX, shortCurve]
          ring

private lemma scaleMap_bijective (A B u : F) (hu : u ≠ 0) :
    Function.Bijective (scaleMap A B u hu) := by
  constructor
  · intro P Q he
    cases P with
    | zero => cases Q <;> cases he; rfl
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => cases he
      | some x₂ y₂ h₂ =>
        have hh := Point.some.inj he
        simp only [Point.some.injEq]
        exact ⟨(mul_right_inj' (pow_ne_zero 2 hu)).mp hh.1,
          (mul_right_inj' (pow_ne_zero 3 hu)).mp hh.2⟩
  · intro Q
    cases Q with
    | zero => exact ⟨.zero, rfl⟩
    | some x y h =>
      have hx : u ^ 2 * (x / u ^ 2) = x := by field_simp
      have hy : u ^ 3 * (y / u ^ 3) = y := by field_simp
      have hn : (shortCurve A B).Nonsingular (x / u ^ 2) (y / u ^ 3) :=
        (nonsingular_scale hu).mp (by simpa only [hx, hy] using h)
      refine ⟨.some _ _ hn, ?_⟩
      simpa only [scaleMap, Point.some.injEq] using And.intro hx hy

private noncomputable def scaleEquiv (A B u : F) (hu : u ≠ 0) :
    (shortCurve A B).Point ≃+ (shortCurve (u ^ 4 * A) (u ^ 6 * B)).Point :=
  AddEquiv.ofBijective
    ({ toFun := scaleMap A B u hu, map_zero' := rfl, map_add' := scaleMap_add A B u hu } :
      (shortCurve A B).Point →+ (shortCurve (u ^ 4 * A) (u ^ 6 * B)).Point)
    (scaleMap_bijective A B u hu)


private def pointTransport {W₁ W₂ : Affine F} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point :=
  h ▸ AddEquiv.refl _

private lemma pointTransport_some {W₁ W₂ : Affine F} (h : W₁ = W₂) {x y : F}
    (hn : W₁.Nonsingular x y) :
    pointTransport h (.some x y hn) = .some x y (h ▸ hn) := by
  subst W₂
  rfl

private lemma short_baseChange [Algebra ℚ F] (A B : ℚ) :
    (shortCurve A B)⁄F = shortCurve (algebraMap ℚ F A) (algebraMap ℚ F B) := by
  ext <;> simp [shortCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]

private def scaleGeom (A B u : ℚ) (hu : u ≠ 0) :
    (shortCurve A B).galoisRepresentation.V ≃+
      (shortCurve (u ^ 4 * A) (u ^ 6 * B)).galoisRepresentation.V :=
  let k := algebraMap ℚ (AlgebraicClosure ℚ)
  let he : shortCurve (k u ^ 4 * k A) (k u ^ 6 * k B) =
      (shortCurve (u ^ 4 * A) (u ^ 6 * B))⁄(AlgebraicClosure ℚ) := by
    simp [short_baseChange]
  (pointTransport (short_baseChange A B)).trans
    ((scaleEquiv (k A) (k B) (k u) (fun h ↦ hu (k.injective (h.trans (map_zero k).symm)))).trans (pointTransport he))


private lemma scaleGeom_some (A B u : ℚ) (hu : u ≠ 0) {x y : AlgebraicClosure ℚ}
    (h : ((shortCurve A B)⁄(AlgebraicClosure ℚ)).Nonsingular x y) :
    ∃ h', scaleGeom A B u hu (.some x y h) =
      .some ((algebraMap ℚ (AlgebraicClosure ℚ) u) ^ 2 * x)
        ((algebraMap ℚ (AlgebraicClosure ℚ) u) ^ 3 * y) h' := by
  let k := algebraMap ℚ (AlgebraicClosure ℚ)
  have hk : k u ≠ 0 := fun hu0 ↦ hu (k.injective (hu0.trans (map_zero k).symm))
  have hsrc := short_baseChange (F := AlgebraicClosure ℚ) A B
  have hdst : shortCurve (k u ^ 4 * k A) (k u ^ 6 * k B) =
      (shortCurve (u ^ 4 * A) (u ^ 6 * B))⁄(AlgebraicClosure ℚ) := by
    simp [k, short_baseChange]
  have hs : (shortCurve (k u ^ 4 * k A) (k u ^ 6 * k B)).Nonsingular
      (k u ^ 2 * x) (k u ^ 3 * y) :=
    (nonsingular_scale hk).mpr (hsrc ▸ h)
  refine ⟨hdst ▸ hs, ?_⟩
  change pointTransport hdst (scaleMap (k A) (k B) (k u) hk
    (pointTransport hsrc (.some x y h))) = _
  have he := congrArg (fun P ↦ pointTransport hdst (scaleMap (k A) (k B) (k u) hk P))
    (pointTransport_some hsrc h)
  exact he.trans (pointTransport_some hdst hs)


private lemma some_congr {W : Affine F} {x y x' y' : F}
    {h : W.Nonsingular x y} {h' : W.Nonsingular x' y'}
    (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst x'
  subst y'
  rfl

private theorem scaleGeom_equivariant (A B u : ℚ) (hu : u ≠ 0)
    (σ : Field.absoluteGaloisGroup ℚ) (P : (shortCurve A B).galoisRepresentation.V) :
    scaleGeom A B u hu ((shortCurve A B).galoisRepresentation.ρ σ P) =
      (shortCurve (u ^ 4 * A) (u ^ 6 * B)).galoisRepresentation.ρ σ (scaleGeom A B u hu P) := by
  change scaleGeom A B u hu (Point.map (W' := shortCurve A B) σ.toAlgHom P) =
    Point.map (W' := shortCurve (u ^ 4 * A) (u ^ 6 * B)) σ.toAlgHom (scaleGeom A B u hu P)
  cases P with
  | zero =>
    erw [Point.map_zero, (scaleGeom A B u hu).map_zero, Point.map_zero]
    rfl
  | some x y h =>
    have h' := (((shortCurve A B).baseChange_nonsingular σ.toAlgHom.injective _ _).mpr h)
    have he : Point.map (W' := shortCurve A B) σ.toAlgHom (.some x y h) =
        .some (σ.toAlgHom x) (σ.toAlgHom y) h' := rfl
    obtain ⟨_, hleft⟩ := scaleGeom_some A B u hu h'
    obtain ⟨_, hright⟩ := scaleGeom_some A B u hu h
    erw [he, hleft, hright]
    erw [Point.map_some]
    simp only [map_mul, map_pow]
    have hfix : σ.toAlgHom (algebraMap ℚ (AlgebraicClosure ℚ) u) =
        algebraMap ℚ (AlgebraicClosure ℚ) u := σ.toAlgHom.commutes u
    exact some_congr
      (congrArg (fun a : AlgebraicClosure ℚ ↦ a ^ 2 * σ.toAlgHom x) hfix.symm)
      (congrArg (fun a : AlgebraicClosure ℚ ↦ a ^ 3 * σ.toAlgHom y) hfix.symm)

end PointScale

private abbrev GalQ := Field.absoluteGaloisGroup ℚ
private abbrev idG := ContinuousMonoidHom.id GalQ

private def cohomMap {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y : TopRep.{0} ℤ G} (f : X ⟶ Y) : continuousCohomology 1 X ⟶ continuousCohomology 1 Y :=
  ContinuousCohomology.map (ContinuousMonoidHom.id G) (X := X) (Y := Y) f 1

set_option maxHeartbeats 600000 in
private def cohomRestrict {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (φ : G →ₜ* GalQ) (X : TopRep.{0} ℤ GalQ) :
    continuousCohomology 1 X ⟶ continuousCohomology 1 (res (φ : G →* GalQ) X) :=
  ContinuousCohomology.map φ (X := X) (𝟙 (res (φ : G →* GalQ) X)) 1

private lemma cohomMap_comp {X Y Z : TopRep.{0} ℤ GalQ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    cohomMap (CategoryStruct.comp f g) = CategoryStruct.comp (cohomMap f) (cohomMap g) :=
  map_comp (X := X) idG idG f g 1

set_option maxHeartbeats 600000 in
private lemma restrict_natural {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (φ : G →ₜ* GalQ) {X Y : TopRep.{0} ℤ GalQ} (f : X ⟶ Y) :
    CategoryStruct.comp (cohomMap f) (cohomRestrict φ Y) =
      CategoryStruct.comp (cohomRestrict φ X) (cohomMap ((resFunctor (φ : G →* GalQ)).map f)) := by
  have h1 := map_comp (X := X) idG φ f (𝟙 (res (φ : G →* GalQ) Y)) 1
  have h2 := map_comp (X := X) φ (ContinuousMonoidHom.id G)
    (𝟙 (res (φ : G →* GalQ) X)) ((resFunctor (φ : G →* GalQ)).map f) 1
  let r : TopRep.{0} ℤ GalQ ⥤ TopRep.{0} ℤ G := resFunctor (φ : G →* GalQ)
  let M (a : res (φ : G →* GalQ) X ⟶ res (φ : G →* GalQ) Y) :=
    ContinuousCohomology.map φ (X := X) a 1
  calc
    _ = M (CategoryStruct.comp (r.map f) (𝟙 _)) := h1.symm
    _ = M (r.map f) := congrArg M (Category.comp_id _)
    _ = M (CategoryStruct.comp (𝟙 _) (r.map f)) := (congrArg M (Category.id_comp _)).symm
    _ = _ := h2



set_option maxHeartbeats 600000 in
private lemma map_sha {X Y : TopRep.{0} ℤ GalQ} (f : X ⟶ Y)
    {V : Type*} (K : V → Type) [∀ v, Field (K v)] [∀ v, Algebra ℚ (K v)]
    (z : continuousCohomology 1 X) (hz : z ∈ ContinuousCohomology.tateShafarevich K X 1) :
    cohomMap f z ∈ ContinuousCohomology.tateShafarevich K Y 1 := by
  rw [mem_tateShafarevich] at hz ⊢
  intro v
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ (K v))
  have hzv : cohomRestrict φ X z = 0 := hz v
  change cohomRestrict φ Y (cohomMap f z) = 0
  let r : TopRep.{0} ℤ GalQ ⥤ TopRep.{0} ℤ (Field.absoluteGaloisGroup (K v)) :=
    resFunctor (φ : Field.absoluteGaloisGroup (K v) →* GalQ)
  calc
    _ = cohomMap (X := r.obj X) (Y := r.obj Y) (r.map f) (cohomRestrict φ X z) :=
      ConcreteCategory.congr_hom (restrict_natural φ f) z
    _ = 0 := by rw [hzv]; exact map_zero _

set_option maxHeartbeats 600000 in
private lemma cohomology_injective {X Y : TopRep.{0} ℤ GalQ} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : CategoryStruct.comp f g = 𝟙 X) : Function.Injective (cohomMap f) := by
  have hi : cohomMap (𝟙 X) = 𝟙 _ := map_id X 1
  have h' := (cohomMap_comp f g).symm.trans ((congrArg cohomMap h).trans hi)
  have hl (z : continuousCohomology 1 X) : cohomMap g (cohomMap f z) = z :=
    ConcreteCategory.congr_hom h' z
  exact Function.LeftInverse.injective hl

local instance (W : Affine ℚ) : DiscreteTopology W.galoisRepresentation.V := ⟨rfl⟩

private abbrev primary (W : Affine ℚ) :=
  Ideal.primaryComponent W.galoisRepresentation.V (Ideal.span {(2 : ℤ)})

private def geomHom {W V : Affine ℚ} (e : W.galoisRepresentation.V ≃+ V.galoisRepresentation.V)
    (he : ∀ σ p, e (W.galoisRepresentation.ρ σ p) = V.galoisRepresentation.ρ σ (e p)) :
    W.galoisRepresentation ⟶ V.galoisRepresentation :=
  ConcreteCategory.ofHom (C := TopRep.{0} ℤ GalQ)
    ⟨⟨e.toAddMonoidHom.toIntLinearMap, continuous_of_discreteTopology⟩,
      fun σ ↦ ContinuousLinearMap.ext (he σ)⟩

private def primaryHom {W V : Affine ℚ} (f : W.galoisRepresentation ⟶ V.galoisRepresentation) :
    primaryTwoRep W ⟶ primaryTwoRep V :=
  ofHom ⟨⟨Ideal.primaryComponent.map _ f.hom.toContinuousLinearMap.toLinearMap,
    continuous_of_discreteTopology⟩, fun σ ↦ ContinuousLinearMap.ext fun p ↦
      Subtype.ext (DFunLike.congr_fun (f.hom.isIntertwining' σ) p.1)⟩

private def primaryIncl (W : Affine ℚ) : primaryTwoRep W ⟶ W.galoisRepresentation :=
  ConcreteCategory.ofHom (C := TopRep.{0} ℤ GalQ)
    ⟨⟨(primary W).subtype, continuous_subtype_val⟩, fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩

private lemma primaryIncl_natural {W V : Affine ℚ} (f : W.galoisRepresentation ⟶ V.galoisRepresentation) :
    CategoryStruct.comp (primaryIncl W) f = CategoryStruct.comp (primaryHom f) (primaryIncl V) := by
  ext p
  rfl

private lemma primaryHom_left_inverse {W V : Affine ℚ}
    (f : W.galoisRepresentation ⟶ V.galoisRepresentation)
    (g : V.galoisRepresentation ⟶ W.galoisRepresentation)
    (h : CategoryStruct.comp f g = 𝟙 W.galoisRepresentation) :
    CategoryStruct.comp (primaryHom f) (primaryHom g) = 𝟙 (primaryTwoRep W) := by
  ext p
  exact Subtype.ext (congrArg (fun m : W.galoisRepresentation ⟶ W.galoisRepresentation ↦ m.hom p.1) h)

set_option maxHeartbeats 1500000 in
private lemma map_mem_sha {W V : Affine ℚ}
    (f : W.galoisRepresentation ⟶ V.galoisRepresentation)
    (z : continuousCohomology 1 W.galoisRepresentation) (hz : z ∈ W.tateShafarevich) :
    cohomMap f z ∈ V.tateShafarevich := by
  exact ⟨map_sha f (fun v : NumberField.InfinitePlace ℚ ↦ v.Completion) z hz.1,
    map_sha f (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) ↦
      v.adicCompletion ℚ) z hz.2⟩

set_option maxHeartbeats 1500000 in
private def restrictSelmer {W V : Affine ℚ}
    (f : W.galoisRepresentation ⟶ V.galoisRepresentation) :
    selmerTwoInf W →+ selmerTwoInf V := by
  let h := (cohomMap (primaryHom f)).hom.toAddMonoidHom
  exact (h.comp (selmerTwoInf W).subtype).codRestrict _ fun z ↦ by
    change cohomMap (primaryIncl V) (cohomMap (primaryHom f) z.1) ∈ V.tateShafarevich
    have hz : cohomMap (primaryIncl W) z.1 ∈ W.tateShafarevich := z.2
    have he := (cohomMap_comp (primaryIncl W) f).symm.trans
      ((congrArg cohomMap (primaryIncl_natural f)).trans
        (cohomMap_comp (primaryHom f) (primaryIncl V)))
    have heq : cohomMap f
        (cohomMap (primaryIncl W) z.1) =
        cohomMap (primaryIncl V)
          (cohomMap (primaryHom f) z.1) :=
      ConcreteCategory.congr_hom he z.1
    exact heq ▸ map_mem_sha f _ hz

private lemma restrictSelmer_injective_of_split {W V : Affine ℚ}
    (f : W.galoisRepresentation ⟶ V.galoisRepresentation)
    (g : V.galoisRepresentation ⟶ W.galoisRepresentation)
    (h : CategoryStruct.comp f g = 𝟙 W.galoisRepresentation) : Function.Injective (restrictSelmer f) := by
  intro x y hxy
  apply Subtype.ext
  exact cohomology_injective (primaryHom f) (primaryHom g) (primaryHom_left_inverse f g h)
    (congrArg Subtype.val hxy)

private lemma corank_transport {W V : Affine ℚ}
    (e : W.galoisRepresentation.V ≃+ V.galoisRepresentation.V)
    (he : ∀ σ p, e (W.galoisRepresentation.ρ σ p) = V.galoisRepresentation.ρ σ (e p))
    (hW : corankAtLeastTwo W) : corankAtLeastTwo V := by
  have he' (σ : GalQ) (p : V.galoisRepresentation.V) :
      e.symm (V.galoisRepresentation.ρ σ p) = W.galoisRepresentation.ρ σ (e.symm p) := by
    apply e.injective
    simpa using (he σ (e.symm p)).symm
  let f := geomHom e he
  let g := geomHom e.symm he'
  have hfg : CategoryStruct.comp f g = 𝟙 W.galoisRepresentation := by
    ext p
    exact e.symm_apply_apply p
  intro k
  obtain ⟨i, hi⟩ := hW k
  exact ⟨(restrictSelmer f).comp i, (restrictSelmer_injective_of_split f g hfg).comp hi⟩

private lemma twist_short (E : RatEllipticCurve) (d : ℤ) :
    E.quadraticTwist d = shortCurve ((d : ℚ) ^ 2 * E.A) ((d : ℚ) ^ 3 * E.B) := rfl

private lemma scaled_twist_short (E : RatEllipticCurve) (d : ℤ) (b : ℕ) :
    E.quadraticTwist ((b : ℤ) ^ 2 * d) =
      shortCurve ((b : ℚ) ^ 4 * ((d : ℚ) ^ 2 * E.A))
        ((b : ℚ) ^ 6 * ((d : ℚ) ^ 3 * E.B)) := by
  rw [twist_short]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  congr 1 <;> ring

private theorem remove_square (E : RatEllipticCurve) (d : ℤ) (b : ℕ) (hb : 0 < b) :
    corankAtLeastTwo (E.quadraticTwist ((b : ℤ) ^ 2 * d)) →
      corankAtLeastTwo (E.quadraticTwist d) := by
  rw [scaled_twist_short, twist_short]
  intro h
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  let e := scaleGeom ((d : ℚ) ^ 2 * E.A) ((d : ℚ) ^ 3 * E.B) b hb0
  refine corank_transport e.symm ?_ h
  intro σ p
  apply e.injective
  simpa [e] using (scaleGeom_equivariant _ _ _ hb0 σ (e.symm p)).symm

end
end OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1.H2 := by
  intro E d b _ hb
  exact OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1_H2.remove_square E d b hb
