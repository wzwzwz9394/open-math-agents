import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Padics.PadicNumbers

-- Credit: @bigdegenenergy
-- The matrix action and continuous cochain lemmas below use the sibling orbit reduction.

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine
open CategoryTheory ContinuousCohomology Matrix
open ContinuousLinearMap (mk_apply)
open ConcreteCategory (ofHom)
open Field (absoluteGaloisGroup)
open LinearMap (ker)
open TopRep (res)
open Rat (castHom)
open scoped BigOperators Classical

private abbrev Qbar := AlgebraicClosure ℚ
private abbrev F5 := Fin 5
private abbrev M5 (R : Type) := Matrix F5 F5 R
private abbrev G5 (R : Type) [CommRing R] := GL F5 R × GL F5 R

private def d1 {R : Type} [CommRing R] (g : G5 R) : Prop :=
  g.1.det * g.2.det ^ 2 = 1

private def act {R : Type} [CommRing R] (g : G5 R) (v : F5 → M5 R) : F5 → M5 R :=
  fun i => ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)

private def rel (u v : F5 → M5 ℚ) : Prop :=
  ∃ g : G5 ℚ, d1 g ∧ act g u = v

private def eMat (p q : F5) (c : ℚ) : M5 ℚ :=
  single p q c - single q p c

private def v0 (a b : ℤ) : F5 → M5 ℚ :=
  ![eMat 0 2 1 + eMat 2 4 (-a) + eMat 3 4 b, eMat 0 3 1 + eMat 1 2 1,
    eMat 0 4 1 + eMat 2 3 (-1), eMat 1 3 1 + eMat 2 4 (-1), eMat 1 4 1]

private def mv (K : Type) [Field K] [CharZero K] (v : F5 → M5 ℚ) : F5 → M5 K :=
  fun i => (v i).map (castHom K)

private noncomputable def embedE (E : RatEllipticCurve) : (E.toWeierstrass.baseChange Qbar).Point → (F5 → Qbar)
  | .zero => ![0, 0, 0, 0, 1]
  | .some x y _ => ![1, x, y, x ^ 2, x * y]

private noncomputable def mapG5 (σ : absoluteGaloisGroup ℚ) (g : G5 Qbar) : G5 Qbar :=
  (GeneralLinearGroup.map σ.toAlgHom.toRingHom g.1,
   GeneralLinearGroup.map σ.toAlgHom.toRingHom g.2)

private def isStab (E : RatEllipticCurve) (g : G5 Qbar) : Prop :=
  d1 g ∧ act g (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B)

private lemma act_one {R : Type} [CommRing R] (v : F5 → M5 R) : act (1, 1) v = v := by
  funext i
  simp [act, Matrix.one_apply]

private lemma act_mul {R : Type} [CommRing R] (g h : G5 R) (v : F5 → M5 R) :
    act (g.1 * h.1, g.2 * h.2) v = act g (act h v) := by
  funext i
  dsimp only [act]
  simp only [Units.val_mul, Matrix.mul_apply, Matrix.transpose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    Finset.sum_smul, Matrix.mul_assoc]
  rw [Finset.sum_comm]

private lemma act_prod {R : Type} [CommRing R] (g h : G5 R) (v : F5 → M5 R) :
    act (g * h) v = act g (act h v) :=
  act_mul g h v

private lemma d1_one {R : Type} [CommRing R] : d1 ((1, 1) : G5 R) := by
  simp [d1]

private lemma d1_mul {R : Type} [CommRing R] {g h : G5 R} (hg : d1 g) (hh : d1 h) :
    d1 (g.1 * h.1, g.2 * h.2) := by
  dsimp only [d1] at hg hh ⊢
  simp only [map_mul, mul_pow]
  rw [mul_mul_mul_comm, hg, hh, one_mul]

private lemma d1_inv {R : Type} [CommRing R] {g : G5 R} (hg : d1 g) :
    d1 (g.1⁻¹, g.2⁻¹) := by
  dsimp only [d1] at hg ⊢
  simp only [map_inv, inv_pow]
  have hi := congrArg Inv.inv hg
  simpa only [_root_.mul_inv_rev, inv_one, mul_comm] using hi

private lemma d1_mapG5 (σ : absoluteGaloisGroup ℚ) {g : G5 Qbar} (hg : d1 g) :
    d1 (mapG5 σ g) := by
  dsimp only [d1, mapG5] at hg ⊢
  rw [GeneralLinearGroup.map_det, GeneralLinearGroup.map_det, ← map_pow, ← map_mul, hg, map_one]

private lemma mapG5_one (σ : absoluteGaloisGroup ℚ) : mapG5 σ (1, 1) = (1, 1) := by
  ext a b <;> simp [mapG5, GeneralLinearGroup.map_apply, Matrix.one_apply, apply_ite]

private lemma mapG5_mul (σ : absoluteGaloisGroup ℚ) (g h : G5 Qbar) :
    mapG5 σ (g.1 * h.1, g.2 * h.2) =
      ((mapG5 σ g).1 * (mapG5 σ h).1, (mapG5 σ g).2 * (mapG5 σ h).2) := by
  ext a b <;> simp [mapG5, GeneralLinearGroup.map_apply, Matrix.mul_apply, map_sum, map_mul]

private lemma mapG5_inv (σ : absoluteGaloisGroup ℚ) (g : G5 Qbar) :
    mapG5 σ (g.1⁻¹, g.2⁻¹) = ((mapG5 σ g).1⁻¹, (mapG5 σ g).2⁻¹) := by
  have h1 : (mapG5 σ g).1 * (GeneralLinearGroup.map σ.toAlgHom.toRingHom g.1⁻¹) = 1 := by
    have := congrArg Prod.fst (mapG5_mul σ g (g.1⁻¹, g.2⁻¹))
    simp only [mul_inv_cancel, mapG5_one] at this
    exact this.symm
  have h2 : (mapG5 σ g).2 * (GeneralLinearGroup.map σ.toAlgHom.toRingHom g.2⁻¹) = 1 := by
    have := congrArg Prod.snd (mapG5_mul σ g (g.1⁻¹, g.2⁻¹))
    simp only [mul_inv_cancel, mapG5_one] at this
    exact this.symm
  exact Prod.ext (eq_inv_of_mul_eq_one_right h1) (eq_inv_of_mul_eq_one_right h2)

private lemma mapG5_prod (σ : absoluteGaloisGroup ℚ) (g h : G5 Qbar) :
    mapG5 σ (g * h) = mapG5 σ g * mapG5 σ h :=
  mapG5_mul σ g h

private lemma mapG5_inverse (σ : absoluteGaloisGroup ℚ) (g : G5 Qbar) :
    mapG5 σ g⁻¹ = (mapG5 σ g)⁻¹ :=
  mapG5_inv σ g

private lemma σ_castHom (σ : absoluteGaloisGroup ℚ) (q : ℚ) :
    σ.toAlgHom (castHom Qbar q) = castHom Qbar q := by
  have h : σ.toAlgHom.toRingHom.comp (castHom Qbar) = castHom Qbar := RingHom.ext_rat _ _
  exact RingHom.congr_fun h q

private lemma σ_ne_zero (σ : absoluteGaloisGroup ℚ) {x : Qbar} (hx : x ≠ 0) :
    σ.toAlgHom x ≠ 0 :=
  (map_ne_zero_iff σ.toAlgHom.toRingHom σ.toAlgHom.toRingHom.injective).mpr hx

private lemma act_mapG5_rat (σ : absoluteGaloisGroup ℚ) (g : G5 Qbar) (u v : F5 → M5 ℚ)
    (h : act g (mv Qbar u) = mv Qbar v) :
    act (mapG5 σ g) (mv Qbar u) = mv Qbar v := by
  funext i
  ext a b
  have hi := congrArg (fun M : M5 Qbar => σ.toAlgHom (M a b)) (congrFun h i)
  simp only [act, mv, mapG5, GeneralLinearGroup.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, smul_eq_mul, map_sum, map_mul,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, σ_castHom] at hi ⊢
  exact hi

private lemma embedE_proj_inj (E : RatEllipticCurve)
    {P₁ P₂ : (E.toWeierstrass.baseChange Qbar).Point} {c₁ c₂ : Qbar}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (heq : c₁ • embedE E P₁ = c₂ • embedE E P₂) :
    P₁ = P₂ := by
  cases P₁ with
  | zero =>
    cases P₂ with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      have h0 := congrFun heq 0
      simp [embedE] at h0
      exact absurd h0.symm hc₂
  | some x₁ y₁ h₁ =>
    cases P₂ with
    | zero =>
      have h0 := congrFun heq 0
      simp [embedE] at h0
      exact absurd h0 hc₁
    | some x₂ y₂ h₂ =>
      have h0 := congrFun heq 0
      have h1 := congrFun heq 1
      have h2 := congrFun heq 2
      simp only [embedE, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_one] at h0 h1 h2
      subst h0
      have hx : x₁ = x₂ := mul_left_cancel₀ hc₁ h1
      have hy : y₁ = y₂ := mul_left_cancel₀ hc₁ h2
      subst hx hy
      rfl

private noncomputable def pointAct (E : RatEllipticCurve) (σ : absoluteGaloisGroup ℚ)
    (P : (E.toWeierstrass.baseChange Qbar).Point) : (E.toWeierstrass.baseChange Qbar).Point :=
  WeierstrassCurve.Affine.Point.map σ.toAlgHom P

private lemma pointAct_eq (E : RatEllipticCurve) (σ : absoluteGaloisGroup ℚ)
    (P : (E.toWeierstrass.baseChange Qbar).Point) :
    pointAct E σ P = E.toWeierstrass.galoisRepresentation.ρ σ P :=
  rfl

private lemma embedE_map (E : RatEllipticCurve) (σ : absoluteGaloisGroup ℚ)
    (P : (E.toWeierstrass.baseChange Qbar).Point) :
    (fun i : F5 => σ.toAlgHom (embedE E P i)) =
      embedE E (pointAct E σ P) := by
  change (fun i : F5 => σ.toAlgHom (embedE E P i)) =
    embedE E (WeierstrassCurve.Affine.Point.map σ.toAlgHom P)
  cases P with
  | zero =>
    change (fun i : F5 => σ.toAlgHom (embedE E 0 i)) =
      embedE E (WeierstrassCurve.Affine.Point.map σ.toAlgHom 0)
    rw [WeierstrassCurve.Affine.Point.map_zero]
    funext i
    fin_cases i <;> simp [embedE]
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.map_some]
    funext i
    fin_cases i <;> simp [embedE]

private lemma topModuleCat_cokerπ_eq_zero_iff {R : Type*} [Ring R] [TopologicalSpace R]
    {M N : TopModuleCat R} (φ : M ⟶ N) (x : N) :
    TopModuleCat.cokerπ φ x = 0 ↔ ∃ m : M, φ m = x := by
  change Submodule.Quotient.mk (p := φ.hom.range) x = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

private noncomputable abbrev topModLeftData (S : ShortComplex (TopModuleCat ℤ)) :
    S.LeftHomologyData :=
  ⟨_, _, _, _, _, TopModuleCat.isLimitKer S.g, by simp, TopModuleCat.isColimitCoker _⟩

private noncomputable abbrev sc1 {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep ℤ G) : ShortComplex (TopModuleCat ℤ) :=
  (TopRep.homogeneousCochains X).sc' 0 1 2

private noncomputable def sc1Iso {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep ℤ G) :
    (TopRep.homogeneousCochains X).sc 1 ≅ sc1 X :=
  (TopRep.homogeneousCochains X).isoSc' 0 1 2 (by simp) (by simp)

private lemma d01_apply {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep ℤ G) (f : (TopRep.homogeneousCochains X).X 0) (x y : G) :
    (((TopRep.homogeneousCochains X).d 0 1) f).1 x y = f.1 y - f.1 x := by
  change (((TopRep.homogeneousCochains X).d 0 1).hom f).1 x y = f.1 y - f.1 x
  rw [TopRep.homogeneousCochains.d_apply]
  simp [TopRep.d_succ, TopRep.d_zero, TopRep.hom_sub, ContIntertwiningMap.sub_apply]

private noncomputable def classOfCycle {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep ℤ G) (F : (TopRep.homogeneousCochains X).X 1)
    (hF : (TopRep.homogeneousCochains X).d 1 2 F = 0) : continuousCohomology 1 X :=
  let D := topModLeftData (sc1 X)
  have hker : F ∈ (sc1 X).g.hom.ker := hF
  (ShortComplex.homologyMap (sc1Iso X).inv) (D.homologyIso.inv (D.π ⟨F, hker⟩))

private lemma classOfCycle_sub {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep ℤ G) (F₁ F₂ : (TopRep.homogeneousCochains X).X 1)
    (hF₁ : (TopRep.homogeneousCochains X).d 1 2 F₁ = 0)
    (hF₂ : (TopRep.homogeneousCochains X).d 1 2 F₂ = 0) :
    classOfCycle X F₂ hF₂ - classOfCycle X F₁ hF₁ =
      classOfCycle X (F₂ - F₁) (by rw [map_sub, hF₂, hF₁, sub_self]) := by
  dsimp only [classOfCycle]
  let D := topModLeftData (sc1 X)
  have h1 : (ShortComplex.homologyMap (sc1Iso X).inv) (D.homologyIso.inv (D.π ⟨F₂, hF₂⟩)) -
      (ShortComplex.homologyMap (sc1Iso X).inv) (D.homologyIso.inv (D.π ⟨F₁, hF₁⟩)) =
      (ShortComplex.homologyMap (sc1Iso X).inv)
        (D.homologyIso.inv (D.π (⟨F₂, hF₂⟩ - ⟨F₁, hF₁⟩))) := by
    rw [map_sub, map_sub, map_sub]
  exact h1

private lemma classOfCycle_eq_zero_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep ℤ G) (F : (TopRep.homogeneousCochains X).X 1)
    (hF : (TopRep.homogeneousCochains X).d 1 2 F = 0) :
    classOfCycle X F hF = 0 ↔
      ∃ f : (TopRep.homogeneousCochains X).X 0, (TopRep.homogeneousCochains X).d 0 1 f = F := by
  let D := topModLeftData (sc1 X)
  have hker : F ∈ (sc1 X).g.hom.ker := hF
  have hinjIso : Function.Injective (ShortComplex.homologyMap (sc1Iso X).inv) := by
    intro a b hab
    have h := congrArg (ShortComplex.homologyMap (sc1Iso X).hom) hab
    have hcomp : CategoryStruct.comp (ShortComplex.homologyMap (sc1Iso X).inv) (ShortComplex.homologyMap (sc1Iso X).hom) =
        𝟙 _ := by
      rw [← ShortComplex.homologyMap_comp, Iso.inv_hom_id, ShortComplex.homologyMap_id]
    have ha := ConcreteCategory.congr_hom hcomp a
    have hb := ConcreteCategory.congr_hom hcomp b
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at ha hb
    rw [← ha, ← hb, h]
  have hinjD : Function.Injective D.homologyIso.inv := by
    intro a b hab
    have := congrArg D.homologyIso.hom hab
    simpa using this
  have h0 : (ShortComplex.homologyMap (sc1Iso X).inv) (D.homologyIso.inv (D.π ⟨F, hker⟩)) = 0 ↔
      D.π ⟨F, hker⟩ = 0 := by
    constructor
    · intro h
      apply hinjD
      apply hinjIso
      simpa using h
    · intro h
      rw [h, map_zero, map_zero]
  change (ShortComplex.homologyMap (sc1Iso X).inv) (D.homologyIso.inv (D.π ⟨F, hker⟩)) = 0 ↔ _
  rw [h0]
  change TopModuleCat.cokerπ D.f' (⟨F, hker⟩ : D.K) = 0 ↔ _
  rw [topModuleCat_cokerπ_eq_zero_iff]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, congrArg Subtype.val hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, Subtype.ext hf⟩

private lemma continuous_of_right_inv_open {G α : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace α] (U : Subgroup G) (hU : IsOpen (U : Set G))
    (f : G → α) (hf : ∀ x : G, ∀ u ∈ U, f (x * u) = f x) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have hopen : IsOpen ((fun y : G => x * y) '' (U : Set G)) :=
    (Homeomorph.mulLeft x).isOpenMap _ hU
  have hmem : x ∈ (fun y : G => x * y) '' (U : Set G) := ⟨1, U.one_mem, mul_one x⟩
  have heq : f =ᶠ[nhds x] fun _ => f x := by
    filter_upwards [hopen.mem_nhds hmem] with y hy
    rcases hy with ⟨u, hu, rfl⟩
    exact hf x u hu
  exact continuousAt_const.congr heq.symm

private lemma classOfCocycle_eq_zero_of_coboundary {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep ℤ G) (F : (TopRep.homogeneousCochains X).X 1)
    (hF : (TopRep.homogeneousCochains X).d 1 2 F = 0)
    (P : X) (U : Subgroup G) (hU : IsOpen (U : Set G)) (hUP : ∀ u ∈ U, X.ρ u P = P)
    (hF_eq : ∀ x y : G, F.1 x y = X.ρ y P - X.ρ x P) :
    classOfCycle X F hF = 0 := by
  rw [classOfCycle_eq_zero_iff]
  let fC : C(G, X) :=
    ⟨fun x => X.ρ x P,
      continuous_of_right_inv_open U hU (fun x => X.ρ x P) fun x u hu => by
        rw [map_mul, ContinuousLinearMap.mul_apply, hUP u hu]⟩
  let f : (TopRep.homogeneousCochains X).X 0 :=
    ⟨fC, by
      intro g
      refine @ContinuousMap.ext G X _ _ _ _ fun x => ?_
      change X.ρ g (X.ρ (g⁻¹ * x) P) = X.ρ x P
      rw [← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel_left]⟩
  refine ⟨f, Subtype.ext ?_⟩
  ext x y
  rw [d01_apply]
  exact (hF_eq x y).symm

private lemma exists_open_fixing_point (E : RatEllipticCurve)
    (P : (E.toWeierstrass.baseChange Qbar).Point) :
    ∃ U : Subgroup (absoluteGaloisGroup ℚ),
      IsOpen (U : Set (absoluteGaloisGroup ℚ)) ∧
      ∀ u ∈ U, E.toWeierstrass.galoisRepresentation.ρ u P = P := by
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  cases P with
  | zero =>
    refine ⟨⊤, isOpen_univ, fun u _ => ?_⟩
    change WeierstrassCurve.Affine.Point.map u.toAlgHom
      (0 : (E.toWeierstrass.baseChange Qbar).Point) = 0
    rfl
  | some x y h =>
    let L : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ ({x, y} : Set Qbar)
    have : FiniteDimensional ℚ L :=
      IntermediateField.finiteDimensional_adjoin fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
    refine ⟨L.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen L, fun u hu => ?_⟩
    have hx : u.toAlgHom x = x := hu ⟨x, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
    have hy : u.toAlgHom y = y := hu ⟨y, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
    change WeierstrassCurve.Affine.Point.map u.toAlgHom (.some x y h) = .some x y h
    rw [WeierstrassCurve.Affine.Point.map_some]
    congr 1

private abbrev StabActProp : Prop :=
  ∀ E : RatEllipticCurve, ∀ g : G5 Qbar, d1 g → act g (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B) →
    ∃ T : (E.toWeierstrass.baseChange Qbar).Point, (5 : ℤ) • T = 0 ∧
      ∀ P : (E.toWeierstrass.baseChange Qbar).Point,
        ∃ c : Qbar, c ≠ 0 ∧ (fun i => ∑ k, embedE E P k * g.1⁻¹.1 k i) = c • embedE E (P + T)

private noncomputable def Phi (E : RatEllipticCurve) (h1 : StabActProp) (g : G5 Qbar) (hg : isStab E g) :
    (E.toWeierstrass.baseChange Qbar).Point :=
  Classical.choose (h1 E g hg.1 hg.2)

private lemma Phi_five (E : RatEllipticCurve) (h1 : StabActProp) (g : G5 Qbar) (hg : isStab E g) :
    (5 : ℤ) • Phi E h1 g hg = 0 :=
  (Classical.choose_spec (h1 E g hg.1 hg.2)).1

private lemma Phi_spec (E : RatEllipticCurve) (h1 : StabActProp) (g : G5 Qbar) (hg : isStab E g)
    (P : (E.toWeierstrass.baseChange Qbar).Point) :
    ∃ c : Qbar, c ≠ 0 ∧
      (fun i => ∑ k, embedE E P k * g.1⁻¹.1 k i) = c • embedE E (P + Phi E h1 g hg) :=
  (Classical.choose_spec (h1 E g hg.1 hg.2)).2 P

private lemma Phi_unique (E : RatEllipticCurve) (h1 : StabActProp) (g : G5 Qbar) (hg : isStab E g)
    (T : (E.toWeierstrass.baseChange Qbar).Point)
    (hT : ∃ c : Qbar, c ≠ 0 ∧ (fun i => ∑ k, embedE E 0 k * g.1⁻¹.1 k i) = c • embedE E T) :
    Phi E h1 g hg = T := by
  rcases hT with ⟨c, hc, hce⟩
  obtain ⟨c', hc', hc'e⟩ := Phi_spec E h1 g hg 0
  rw [zero_add] at hc'e
  exact embedE_proj_inj E hc' hc (hc'e.symm.trans hce)

private lemma Phi_one (E : RatEllipticCurve) (h1 : StabActProp) :
    Phi E h1 (1, 1) ⟨d1_one, act_one _⟩ = 0 := by
  refine Phi_unique E h1 (1, 1) ⟨d1_one, act_one _⟩ 0 ⟨1, one_ne_zero, ?_⟩
  funext i
  simp [Matrix.one_apply]

private lemma isStab_inv (E : RatEllipticCurve) {g : G5 Qbar} (hg : isStab E g) :
    isStab E (g.1⁻¹, g.2⁻¹) := by
  refine ⟨d1_inv hg.1, ?_⟩
  have := congrArg (act (g.1⁻¹, g.2⁻¹)) hg.2.symm
  rw [← act_mul, inv_mul_cancel, inv_mul_cancel, act_one] at this
  exact this

private lemma isStab_mul (E : RatEllipticCurve) {g h : G5 Qbar}
    (hg : isStab E g) (hh : isStab E h) :
    isStab E (g.1 * h.1, g.2 * h.2) :=
  ⟨d1_mul hg.1 hh.1, by rw [act_mul, hh.2, hg.2]⟩

private lemma isStab_mapG5 (E : RatEllipticCurve) (σ : absoluteGaloisGroup ℚ)
    {g : G5 Qbar} (hg : isStab E g) :
    isStab E (mapG5 σ g) :=
  ⟨d1_mapG5 σ hg.1, act_mapG5_rat σ g _ _ hg.2⟩

private lemma Phi_mul (E : RatEllipticCurve) (h1 : StabActProp) (g h : G5 Qbar)
    (hg : isStab E g) (hh : isStab E h) :
    Phi E h1 (g.1 * h.1, g.2 * h.2) (isStab_mul E hg hh) = Phi E h1 g hg + Phi E h1 h hh := by
  refine Phi_unique E h1 (g.1 * h.1, g.2 * h.2) (isStab_mul E hg hh)
    (Phi E h1 g hg + Phi E h1 h hh) ?_
  obtain ⟨ch, hch, hche⟩ := Phi_spec E h1 h hh 0
  rw [zero_add] at hche
  obtain ⟨cg, hcg, hcge⟩ := Phi_spec E h1 g hg (Phi E h1 h hh)
  refine ⟨ch * cg, mul_ne_zero hch hcg, ?_⟩
  funext i
  have hcomp : ∑ k, embedE E 0 k * (g.1 * h.1)⁻¹.1 k i =
      ∑ m, (∑ k, embedE E 0 k * h.1⁻¹.1 k m) * g.1⁻¹.1 m i := by
    simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
    rw [Finset.sum_comm]
  rw [hcomp]
  calc ∑ m, (∑ k, embedE E 0 k * h.1⁻¹.1 k m) * g.1⁻¹.1 m i
      = ∑ m, (ch * embedE E (Phi E h1 h hh) m) * g.1⁻¹.1 m i := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hm := congrFun hche m
        simp only [Pi.smul_apply, smul_eq_mul] at hm
        rw [hm]
    _ = ch * ∑ m, embedE E (Phi E h1 h hh) m * g.1⁻¹.1 m i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
    _ = ch * (cg * embedE E (Phi E h1 h hh + Phi E h1 g hg) i) := by
        have hi := congrFun hcge i
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        rw [hi]
    _ = (ch * cg) • embedE E (Phi E h1 g hg + Phi E h1 h hh) i := by
        rw [add_comm (Phi E h1 h hh) (Phi E h1 g hg)]
        simp [smul_eq_mul, mul_assoc]

private lemma Phi_congr (E : RatEllipticCurve) (h1 : StabActProp)
    {g h : G5 Qbar} (hg : isStab E g) (hh : isStab E h) (heq : g = h) :
    Phi E h1 g hg = Phi E h1 h hh := by
  subst h
  rfl

set_option maxHeartbeats 800000 in
private lemma Phi_inv (E : RatEllipticCurve) (h1 : StabActProp) (g : G5 Qbar) (hg : isStab E g) :
    Phi E h1 (g.1⁻¹, g.2⁻¹) (isStab_inv E hg) = -Phi E h1 g hg := by
  have hginv : isStab E g⁻¹ := isStab_inv E hg
  have hmul : isStab E (g * g⁻¹) := isStab_mul E (g := g) (h := g⁻¹) hg hginv
  have hm : Phi E h1 (g * g⁻¹) hmul = Phi E h1 g hg + Phi E h1 g⁻¹ hginv :=
    Phi_mul E h1 g g⁻¹ hg hginv
  have hpair : g * g⁻¹ = ((1, 1) : G5 Qbar) := mul_inv_cancel g
  have hz := (Phi_congr E h1 hmul ⟨d1_one, act_one _⟩ hpair).trans (Phi_one E h1)
  exact eq_neg_of_add_eq_zero_right (hm.symm.trans hz)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1200000 in
private lemma Phi_mapG5 (E : RatEllipticCurve) (h1 : StabActProp) (σ : absoluteGaloisGroup ℚ)
    (g : G5 Qbar) (hg : isStab E g) :
    Phi E h1 (mapG5 σ g) (isStab_mapG5 E σ hg) =
      pointAct E σ (Phi E h1 g hg) := by
  refine Phi_unique E h1 (mapG5 σ g) (isStab_mapG5 E σ hg)
    (pointAct E σ (Phi E h1 g hg)) ?_
  obtain ⟨c, hc, hce⟩ := Phi_spec E h1 g hg 0
  rw [zero_add] at hce
  refine ⟨σ.toAlgHom c, σ_ne_zero σ hc, ?_⟩
  funext i
  have hi := congrArg σ.toAlgHom (congrFun hce i)
  simp only [Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at hi
  have hzero : ∀ k, σ.toAlgHom (embedE E 0 k) = embedE E 0 k := fun k => by
    have h := congrFun (embedE_map E σ 0) k
    change σ.toAlgHom (embedE E 0 k) =
      embedE E (WeierstrassCurve.Affine.Point.map σ.toAlgHom 0) k at h
    rwa [WeierstrassCurve.Affine.Point.map_zero] at h
  have hinv_entry : ∀ k, σ.toAlgHom (g.1⁻¹.1 k i) = (mapG5 σ g).1⁻¹.1 k i := fun k => by
    have hmi := congrArg Prod.fst (mapG5_inv σ g)
    exact congrArg (fun m : GL F5 Qbar => m.1 k i) hmi
  have hemb := congrFun (embedE_map E σ (Phi E h1 g hg)) i
  simp_rw [hzero, hinv_entry] at hi
  rw [hemb] at hi
  simpa [Pi.smul_apply, smul_eq_mul] using hi

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1200000 in
private noncomputable def cocPair (g : G5 Qbar) (σ : absoluteGaloisGroup ℚ) : G5 Qbar :=
  g⁻¹ * mapG5 σ g

set_option maxHeartbeats 1200000 in
private lemma isStab_coc (E : RatEllipticCurve) (v : F5 → M5 ℚ) (g : G5 Qbar)
    (hg1 : d1 g) (hg2 : act g (mv Qbar (v0 E.A E.B)) = mv Qbar v) (σ : absoluteGaloisGroup ℚ) :
    isStab E (cocPair g σ) := by
  refine ⟨d1_mul (g := g⁻¹) (h := mapG5 σ g) (d1_inv hg1) (d1_mapG5 σ hg1), ?_⟩
  change act (g⁻¹ * mapG5 σ g) (mv Qbar (v0 E.A E.B)) = _
  rw [act_prod g⁻¹ (mapG5 σ g), act_mapG5_rat σ g _ _ hg2]
  have hv := congrArg (act g⁻¹) hg2
  rw [← act_prod g⁻¹ g] at hv
  have hone : g⁻¹ * g = 1 := inv_mul_cancel g
  change act (g⁻¹ * g) (mv Qbar (v0 E.A E.B)) = _ at hv
  rw [hone] at hv
  exact hv.symm.trans (act_one _)

private abbrev GQ := absoluteGaloisGroup ℚ

private noncomputable def rationalPair (g : G5 ℚ) : G5 Qbar :=
  (GeneralLinearGroup.map (castHom Qbar) g.1, GeneralLinearGroup.map (castHom Qbar) g.2)

private lemma rationalPair_fix (σ : GQ) (g : G5 ℚ) :
    mapG5 σ (rationalPair g) = rationalPair g := by
  apply Prod.ext
  · apply Units.ext
    ext a b
    simp [mapG5, rationalPair, GeneralLinearGroup.map_apply, σ_castHom]
  · apply Units.ext
    ext a b
    simp [mapG5, rationalPair, GeneralLinearGroup.map_apply, σ_castHom]

private lemma rationalPair_det (g : G5 ℚ) (hg : d1 g) : d1 (rationalPair g) := by
  dsimp [d1, rationalPair] at hg ⊢
  rw [GeneralLinearGroup.map_det, GeneralLinearGroup.map_det, ← map_pow, ← map_mul, hg, map_one]

private lemma rationalPair_action (g : G5 ℚ) (v : F5 → M5 ℚ) :
    act (rationalPair g) (mv Qbar v) = mv Qbar (act g v) := by
  funext i
  ext a b
  simp only [act, mv, rationalPair, GeneralLinearGroup.map_apply, Matrix.map_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul, map_sum, map_mul]

private lemma orbit_eqv : Equivalence rel := by
  refine ⟨fun v => ⟨(1, 1), d1_one, act_one v⟩, ?_, ?_⟩
  · rintro u v ⟨g, hg, rfl⟩
    refine ⟨g⁻¹, d1_inv hg, ?_⟩
    rw [← act_prod, inv_mul_cancel]
    exact act_one u
  · rintro u v w ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨h * g, d1_mul hh hg, act_prod h g u⟩

private noncomputable def torsionRep (E : RatEllipticCurve) : TopRep ℤ GQ :=
  let G := E.toWeierstrass.galoisRepresentation
  let E5 := ker ((5 : ℤ) • .id : G →ₗ[ℤ] G)
  .of (X := E5) (.ofMonoidHom {
    toFun σ := {
      toFun P := ⟨G.ρ σ P.1, by
        show (5 : ℤ) • G.ρ σ P.1 = 0
        rw [← map_smul, show (5 : ℤ) • P.1 = 0 from P.2, map_zero]⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp
      cont := by fun_prop }
    map_one' := by ext; simp [mk_apply]
    map_mul' _ _ := by ext; simp [mk_apply] })

private noncomputable def torsionIncl (E : RatEllipticCurve) :
    res (ContinuousMonoidHom.id GQ : _ →* _) (torsionRep E) ⟶
      E.toWeierstrass.galoisRepresentation :=
  ofHom (C := TopRep ℤ GQ) {
    toFun P := P.1, map_add' _ _ := rfl, map_smul' _ _ := rfl
    cont := continuous_subtype_val, isIntertwining' _ := by ext; rfl }

private noncomputable def selmer (E : RatEllipticCurve) : AddSubgroup
    (continuousCohomology 1 (torsionRep E)) :=
  E.toWeierstrass.tateShafarevich.comap
    (map (X := torsionRep E) (.id _) (torsionIncl E) 1).hom.toAddMonoidHom

private abbrev Cycle (E : RatEllipticCurve) :=
  {F : (TopRep.homogeneousCochains (torsionRep E)).X 1 //
    (TopRep.homogeneousCochains (torsionRep E)).d 1 2 F = 0}

private noncomputable def cycleClass (E : RatEllipticCurve) (c : Cycle E) :=
  classOfCycle (torsionRep E) c.1 c.2

private abbrev geom (E : RatEllipticCurve) (v : F5 → M5 ℚ) (g : G5 Qbar) : Prop :=
  d1 g ∧ act g (mv Qbar (v0 E.A E.B)) = mv Qbar v

private def realizes (E : RatEllipticCurve) (h : StabActProp) (v : F5 → M5 ℚ)
    (g : G5 Qbar) (hg : geom E v g) (c : Cycle E) : Prop :=
  ∀ σ : GQ, (c.1.1 1 σ).1 = Phi E h (cocPair g σ) (isStab_coc E v g hg.1 hg.2 σ)

private def rankSol (K : Type) [Field K] [CharZero K] (v : F5 → M5 ℚ) : Prop :=
  ∃ x : F5 → K, x ≠ 0 ∧ (∑ i, x i • mv K v i).rank ≤ 2

/-- Polynomial equations of the projective model, with all orderings of the indices. -/
private def PfaffiansZero {K : Type} [Field K] (A : M5 K) : Prop :=
  ∀ i j k l, A i j * A k l - A i k * A j l + A i l * A j k = 0

private def pfaffianSol (K : Type) [Field K] [CharZero K] (v : F5 → M5 ℚ) : Prop :=
  ∃ x : F5 → K, x ≠ 0 ∧ PfaffiansZero (∑ i, x i • mv K v i)

private def nontrivialOrbits (E : RatEllipticCurve) : Set (Quot rel) :=
  {O | ∃ v, Quot.mk rel v = O ∧ (∀ i, (v i)ᵀ = -v i) ∧
    (∃ g, geom E v g) ∧ ¬ rel (v0 E.A E.B) v ∧ rankSol ℝ v ∧
    ∀ p [Fact p.Prime], rankSol (Padic p) v}

private lemma cycle_eval (E : RatEllipticCurve) (c : Cycle E) (x y : GQ) :
    c.1.1 x y = (torsionRep E).ρ x (c.1.1 1 (x⁻¹ * y)) := by
  have h := DFunLike.ext_iff.mp (c.1.2 x) x
  have hh := DFunLike.ext_iff.mp h y
  simpa only [ContRepresentation.coind₁_apply_apply, inv_mul_cancel] using hh.symm

set_option maxHeartbeats 1200000 in
private lemma class_eq_of_coboundary (E : RatEllipticCurve) (c₁ c₂ : Cycle E)
    (T : torsionRep E)
    (h : ∀ σ : GQ, c₂.1.1 1 σ - c₁.1.1 1 σ = (torsionRep E).ρ σ T - T) :
    cycleClass E c₂ = cycleClass E c₁ := by
  have hdiff : (TopRep.homogeneousCochains (torsionRep E)).d 1 2 (c₂.1 - c₁.1) = 0 := by
    rw [map_sub, c₂.2, c₁.2, sub_self]
  obtain ⟨U, hU, hfix⟩ := exists_open_fixing_point E T.1
  have hzero : classOfCycle (torsionRep E) (c₂.1 - c₁.1) hdiff = 0 := by
    apply classOfCocycle_eq_zero_of_coboundary (torsionRep E) _ _ T U hU
    · intro σ hσ
      exact Subtype.ext (hfix σ hσ)
    · intro x y
      change c₂.1.1 x y - c₁.1.1 x y = _
      rw [cycle_eval E c₂ x y, cycle_eval E c₁ x y, ← map_sub, h, map_sub,
        ← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel_left]
  apply sub_eq_zero.mp
  exact (classOfCycle_sub _ _ _ c₁.2 c₂.2).trans hzero

set_option maxHeartbeats 1600000 in
private lemma orbit_class_eq (E : RatEllipticCurve) (h : StabActProp)
    (v₁ v₂ : F5 → M5 ℚ) (g₁ g₂ : G5 Qbar)
    (hg₁ : geom E v₁ g₁) (hg₂ : geom E v₂ g₂) (c₁ c₂ : Cycle E)
    (hc₁ : realizes E h v₁ g₁ hg₁ c₁) (hc₂ : realizes E h v₂ g₂ hg₂ c₂)
    (horb : rel v₁ v₂) : cycleClass E c₂ = cycleClass E c₁ := by
  obtain ⟨q, hq, hqv⟩ := horb
  let u := rationalPair q
  have hu : d1 u := rationalPair_det q hq
  have huv : act u (mv Qbar v₁) = mv Qbar v₂ :=
    (rationalPair_action q v₁).trans (congrArg (mv Qbar) hqv)
  let g := u * g₁
  have hg : geom E v₂ g := by
    refine ⟨d1_mul hu hg₁.1, ?_⟩
    rw [show act g _ = act u (act g₁ (mv Qbar (v0 E.A E.B))) from act_prod _ _ _,
      hg₁.2, huv]
  let T := g⁻¹ * g₂
  have hT : isStab E T := by
    refine ⟨d1_mul (d1_inv hg.1) hg₂.1, ?_⟩
    change act (g⁻¹ * g₂) (mv Qbar (v0 E.A E.B)) = _
    rw [act_prod, hg₂.2, ← hg.2, ← act_prod, inv_mul_cancel]
    exact act_one _
  have hg₂eq : g₂ = g * T := by simp [T]
  refine class_eq_of_coboundary E c₁ c₂ ⟨Phi E h T hT, Phi_five E h T hT⟩ ?_
  intro σ
  apply Subtype.ext
  change (c₂.1.1 1 σ).1 - (c₁.1.1 1 σ).1 =
    pointAct E σ (Phi E h T hT) - Phi E h T hT
  rw [hc₂ σ, hc₁ σ]
  let s := cocPair g₁ σ
  have hs : isStab E s := isStab_coc E v₁ g₁ hg₁.1 hg₁.2 σ
  have hleft : cocPair g σ = s := by
    change (u * g₁)⁻¹ * mapG5 σ (u * g₁) = g₁⁻¹ * mapG5 σ g₁
    rw [mapG5_prod, show mapG5 σ u = u from rationalPair_fix σ q]
    group
  have hpair : cocPair g₂ σ = T⁻¹ * s * mapG5 σ T := by
    have hcalc : cocPair (g * T) σ = T⁻¹ * cocPair g σ * mapG5 σ T := by
      dsimp only [cocPair]
      rw [mapG5_prod]
      group
    rw [hg₂eq, hcalc, hleft]
  have hTi : isStab E T⁻¹ := isStab_inv E hT
  have hmid : isStab E (T⁻¹ * s) := isStab_mul E (g := T⁻¹) (h := s) hTi hs
  have hmap : isStab E (mapG5 σ T) := isStab_mapG5 E σ hT
  have hfull : isStab E (T⁻¹ * s * mapG5 σ T) :=
    isStab_mul E (g := T⁻¹ * s) (h := mapG5 σ T) hmid hmap
  have hval :
      Phi E h (cocPair g₂ σ) (isStab_coc E v₂ g₂ hg₂.1 hg₂.2 σ) =
        -Phi E h T hT + Phi E h s hs + pointAct E σ (Phi E h T hT) := by
    calc
      _ = Phi E h _ hfull := Phi_congr E h _ hfull hpair
      _ = Phi E h (T⁻¹ * s) hmid + Phi E h (mapG5 σ T) hmap :=
        Phi_mul E h (T⁻¹ * s) (mapG5 σ T) hmid hmap
      _ = _ := by
        have hm : Phi E h (T⁻¹ * s) hmid = Phi E h T⁻¹ hTi + Phi E h s hs :=
          Phi_mul E h T⁻¹ s hTi hs
        have hi : Phi E h T⁻¹ hTi = -Phi E h T hT := Phi_inv E h T hT
        rw [hm, hi, Phi_mapG5 E h σ T hT]
  rw [hval]
  change -Phi E h T hT + Phi E h s hs + _ - Phi E h s hs = _
  abel

private noncomputable def zeroCycle (E : RatEllipticCurve) : Cycle E :=
  ⟨0, map_zero _⟩

set_option maxHeartbeats 1200000 in
private lemma zero_cycle_realizes (E : RatEllipticCurve) (h : StabActProp) :
    realizes E h (v0 E.A E.B) (1, 1) ⟨d1_one, act_one _⟩ (zeroCycle E) := by
  intro σ
  change 0 = _
  have heq : cocPair ((1, 1) : G5 Qbar) σ = (1, 1) := by
    change (1 : G5 Qbar)⁻¹ * mapG5 σ (1, 1) = 1
    rw [mapG5_one, inv_one]
    exact one_mul (1 : G5 Qbar)
  exact ((Phi_congr E h _ ⟨d1_one, act_one _⟩ heq).trans (Phi_one E h)).symm

private lemma zero_cycle_class (E : RatEllipticCurve) : cycleClass E (zeroCycle E) = 0 := by
  apply classOfCocycle_eq_zero_of_coboundary (torsionRep E) _ _ 0 ⊤ isOpen_univ
  · simp
  · intro x y
    rfl


private abbrev GlobalLift : Prop :=
  ∀ (h : StabActProp) (E : RatEllipticCurve), 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 →
    ∀ ξ : selmer E, ∃ (v : F5 → M5 ℚ) (g : G5 Qbar) (hg : geom E v g) (c : Cycle E),
      (∀ i, (v i)ᵀ = -v i) ∧ realizes E h v g hg c ∧ cycleClass E c = ξ.1

private abbrev LocalPoints : Prop :=
  ∀ (h : StabActProp) (E : RatEllipticCurve), 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 →
    ∀ (v : F5 → M5 ℚ) (g : G5 Qbar) (hg : geom E v g) (c : Cycle E),
      (∀ i, (v i)ᵀ = -v i) → realizes E h v g hg c → cycleClass E c ∈ selmer E →
      pfaffianSol ℝ v ∧ ∀ p [Fact p.Prime], pfaffianSol (Padic p) v

private abbrev RankCriterion : Prop :=
  ∀ (K : Type) [Field K] (A : M5 K), PfaffiansZero A → A.rank ≤ 2

set_option maxHeartbeats 1800000 in
private theorem assemble : StabActProp → GlobalLift → LocalPoints → RankCriterion → OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1.H4 := by
  classical
  intro hstab hlift hlocal hrank E hdisc
  have rankSol_of_pfaffianSol (K : Type) [Field K] [CharZero K] (v : F5 → M5 ℚ) :
      pfaffianSol K v → rankSol K v := by
    rintro ⟨x, hx, hp⟩
    exact ⟨x, hx, hrank K _ hp⟩
  change ∃ f : {ξ : selmer E // ξ ≠ 0} → nontrivialOrbits E, Function.Injective f
  have lifts : ∀ ξ : selmer E,
      ∃ (v : F5 → M5 ℚ) (g : G5 Qbar) (hg : geom E v g) (c : Cycle E),
        (∀ i, (v i)ᵀ = -v i) ∧ realizes E hstab v g hg c ∧ cycleClass E c = ξ.1 :=
    hlift hstab E hdisc
  choose v g hg c hskew hc hclass using lifts
  have hnt : ∀ ξ : {ξ : selmer E // ξ ≠ 0}, ¬ rel (v0 E.A E.B) (v ξ.1) := by
    intro ξ he
    apply ξ.2
    apply Subtype.ext
    exact (hclass ξ.1).symm.trans
      ((orbit_class_eq E hstab _ _ _ _ ⟨d1_one, act_one _⟩ (hg ξ.1) _ _
        (zero_cycle_realizes E hstab) (hc ξ.1) he).trans (zero_cycle_class E))
  let f : {ξ : selmer E // ξ ≠ 0} → nontrivialOrbits E := fun ξ => by
    have hmem : cycleClass E (c ξ.1) ∈ selmer E := (hclass ξ.1).symm ▸ ξ.1.2
    have hp := hlocal hstab E hdisc (v ξ.1) (g ξ.1) (hg ξ.1) (c ξ.1)
      (hskew ξ.1) (hc ξ.1) hmem
    exact ⟨Quot.mk rel (v ξ.1), v ξ.1, rfl, hskew ξ.1, ⟨g ξ.1, hg ξ.1⟩, hnt ξ,
      rankSol_of_pfaffianSol ℝ _ hp.1, fun p _ => rankSol_of_pfaffianSol (Padic p) _ (hp.2 p)⟩
  refine ⟨f, ?_⟩
  intro ξ ζ he
  have hrel : rel (v ξ.1) (v ζ.1) := by
    let s : Setoid (F5 → M5 ℚ) := ⟨rel, orbit_eqv⟩
    have he' : Quot.mk rel (v ξ.1) = Quot.mk rel (v ζ.1) :=
      congrArg (fun x : nontrivialOrbits E => x.1) he
    exact @Quotient.exact _ s _ _ he' 
  apply Subtype.ext
  apply Subtype.ext
  exact (hclass ξ.1).symm.trans ((orbit_class_eq E hstab _ _ _ _ (hg ξ.1) (hg ζ.1)
    _ _ (hc ξ.1) (hc ζ.1) hrel).symm.trans (hclass ζ.1))

/-- The stabilizer acts by translations by geometric 5-torsion points. -/
def H1 : Prop := StabActProp

/-- The global lift of a Selmer class to a rational model in the split geometric orbit. -/
def H2 : Prop := GlobalLift

/-- The local projective points of a rational model with a Selmer cohomology class. -/
def H3 : Prop := LocalPoints

/-- Vanishing Pfaffians imply rank at most two. -/
def H4 : Prop := RankCriterion

theorem main : H1 → H2 → H3 → H4 → OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1.H4 := by
  exact assemble

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
