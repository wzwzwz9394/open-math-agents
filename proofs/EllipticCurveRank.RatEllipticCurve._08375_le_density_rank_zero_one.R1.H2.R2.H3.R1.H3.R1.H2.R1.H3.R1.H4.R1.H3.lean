import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.FieldTheory.Galois.Infinite

-- Local projective Pfaffian points from 5-Selmer classes (H3 := LocalPoints)

-- Step EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R2.H3.R1.H3.R1.H2.R1.H3.R1.H4.R1.H3: hypothesis H3 of reduction EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R2.H3.R1.H3.R1.H2.R1.H3.R1.H4.R1
-- Credit: @benfavre
-- H3 := LocalPoints

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine
open CategoryTheory ContinuousCohomology Matrix NumberField
open Field (absoluteGaloisGroup)
open TopRep (res)
open Rat (castHom)
open scoped BigOperators Classical

namespace EllipticCurveLocalPoints

private abbrev Qbar := AlgebraicClosure ℚ
private abbrev F5 := Fin 5
private abbrev M5 (R : Type) := Matrix F5 F5 R
private abbrev G5 (R : Type) [CommRing R] := GL F5 R × GL F5 R

private def d1 {R : Type} [CommRing R] (g : G5 R) : Prop :=
  g.1.det * g.2.det ^ 2 = 1

private def act {R : Type} [CommRing R] (g : G5 R) (v : F5 → M5 R) : F5 → M5 R :=
  fun i => ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)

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

private lemma pfaffiansZero_wedge {K : Type} [Field K] (u w : F5 → K) :
    ∀ i j k l : F5,
      (u i * w j - w i * u j) * (u k * w l - w k * u l) -
      (u i * w k - w i * u k) * (u j * w l - w j * u l) +
      (u i * w l - w i * u l) * (u j * w k - w j * u k) = 0 := by
  intro i j k l
  ring

private lemma v0_wedge (E : RatEllipticCurve) (P : (E.toWeierstrass.baseChange Qbar).Point) :
    ∃ u w : F5 → Qbar, ∀ a b : F5,
      (∑ k : F5, embedE E P k • mv Qbar (v0 E.A E.B) k) a b = u a * w b - w a * u b := by
  cases P with
  | zero =>
    refine ⟨![0, 1, 0, 0, 0], ![0, 0, 0, 0, 1], fun a b => ?_⟩
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_five, embedE, mv, v0, eMat, Matrix.single]
  | some x y h =>
    have heq : y ^ 2 = x ^ 3 + (E.A : Qbar) * x + (E.B : Qbar) := by
      have h1 := (WeierstrassCurve.Affine.equation_iff ..).mp h.left
      simp only [RatEllipticCurve.toWeierstrass, WeierstrassCurve.baseChange] at h1
      simpa [map_intCast] using h1
    refine ⟨![0, 0, 1, x, y], ![-1, -x, 0, -y, -(E.A : Qbar) - x ^ 2], fun a b => ?_⟩
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_five, embedE, mv, v0, eMat, Matrix.single] <;>
      (try rw [← sq]) <;> (try rw [heq]) <;> ring

private lemma pfaffiansZero_of_orbit (E : RatEllipticCurve) (v : F5 → M5 ℚ) (g : G5 Qbar)
    (hg : act g (mv Qbar (v0 E.A E.B)) = mv Qbar v)
    (P : (E.toWeierstrass.baseChange Qbar).Point) (c : Qbar) :
    let x : F5 → Qbar := fun i => c * ∑ k : F5, embedE E P k * g.1⁻¹.1 k i
    ∀ i j k l : F5,
      (∑ m : F5, x m • mv Qbar v m) i j * (∑ m : F5, x m • mv Qbar v m) k l -
      (∑ m : F5, x m • mv Qbar v m) i k * (∑ m : F5, x m • mv Qbar v m) j l +
      (∑ m : F5, x m • mv Qbar v m) i l * (∑ m : F5, x m • mv Qbar v m) j k = 0 := by
  intro x
  obtain ⟨u, w, huw⟩ := v0_wedge E P
  have hmat : ∀ a b : F5, (∑ m : F5, x m • mv Qbar v m) a b =
      c * ((g.2.1.mulVec u) a * (g.2.1.mulVec w) b - (g.2.1.mulVec w) a * (g.2.1.mulVec u) b) := by
    intro a b
    have hsum : ∑ m : F5, x m • mv Qbar v m =
        c • (g.2.1 * (∑ k : F5, embedE E P k • mv Qbar (v0 E.A E.B) k) * g.2.1ᵀ) := by
      have h1 : ∑ m : F5, x m • mv Qbar v m =
          c • ∑ m : F5, (∑ k : F5, embedE E P k * g.1⁻¹.1 k m) •
            (∑ j : F5, g.1.1 m j • (g.2.1 * mv Qbar (v0 E.A E.B) j * g.2.1ᵀ)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← congrFun hg m]
        dsimp only [x, act]
        rw [smul_smul]
      rw [h1]
      congr 1
      calc
        ∑ m : F5, (∑ k : F5, embedE E P k * g.1⁻¹.1 k m) •
            (∑ j : F5, g.1.1 m j • (g.2.1 * mv Qbar (v0 E.A E.B) j * g.2.1ᵀ))
            = ∑ k : F5, ∑ j : F5, (embedE E P k * ∑ m : F5, g.1⁻¹.1 k m * g.1.1 m j) •
                (g.2.1 * mv Qbar (v0 E.A E.B) j * g.2.1ᵀ) := by
              simp_rw [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun m _ => by rw [mul_assoc]
        _ = ∑ k : F5, embedE E P k • (g.2.1 * mv Qbar (v0 E.A E.B) k * g.2.1ᵀ) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have hinv : ∀ j : F5, (∑ m : F5, g.1⁻¹.1 k m * g.1.1 m j) = if k = j then 1 else 0 := by
                intro j
                have hmul : (g.1⁻¹.1 * g.1.1) k j = (1 : M5 Qbar) k j := by
                  rw [← Units.val_mul, inv_mul_cancel]; rfl
                simpa only [Matrix.mul_apply, Matrix.one_apply] using hmul
              simp_rw [hinv]
              simp
        _ = g.2.1 * (∑ k : F5, embedE E P k • mv Qbar (v0 E.A E.B) k) * g.2.1ᵀ := by
              simp [Matrix.mul_sum, Matrix.sum_mul]
    rw [hsum]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct]
    congr 1
    calc
      ∑ p : F5, (∑ q : F5, g.2.1 a q * (∑ k : F5, embedE E P k • mv Qbar (v0 E.A E.B) k) q p) * g.2.1 b p
          = ∑ p : F5, ∑ q : F5, g.2.1 a q * (u q * w p - w q * u p) * g.2.1 b p := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [huw q p]
      _ = (∑ q : F5, g.2.1 a q * u q) * (∑ p : F5, g.2.1 b p * w p) -
          (∑ q : F5, g.2.1 a q * w q) * (∑ p : F5, g.2.1 b p * u p) := by
            simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
            · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  intro i j k l
  rw [hmat i j, hmat k l, hmat i k, hmat j l, hmat i l, hmat j k]
  ring

private lemma embedE_ne_zero (E : RatEllipticCurve) (P : (E.toWeierstrass.baseChange Qbar).Point) :
    embedE E P ≠ 0 := by
  cases P with
  | zero =>
    intro h0
    have := congrFun h0 4
    simp [embedE] at this
  | some x y h =>
    intro h0
    have := congrFun h0 0
    simp [embedE] at this

private lemma embedE_map (E : RatEllipticCurve) (σ : absoluteGaloisGroup ℚ)
    (P : (E.toWeierstrass.baseChange Qbar).Point) :
    (fun i : F5 => σ.toAlgHom (embedE E P i)) =
      embedE E (WeierstrassCurve.Affine.Point.map σ.toAlgHom P) := by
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

private noncomputable def mapG5 (σ : absoluteGaloisGroup ℚ) (g : G5 Qbar) : G5 Qbar :=
  (GeneralLinearGroup.map σ.toAlgHom.toRingHom g.1,
   GeneralLinearGroup.map σ.toAlgHom.toRingHom g.2)

private lemma mapG5_inv_fst (σ : absoluteGaloisGroup ℚ) (g : G5 Qbar) (k i : F5) :
    σ.toAlgHom (g.1⁻¹.1 k i) = (mapG5 σ g).1⁻¹.1 k i := by
  have hmul : (mapG5 σ g).1 * GeneralLinearGroup.map σ.toAlgHom.toRingHom g.1⁻¹ = 1 := by
    apply Units.ext
    ext a b
    have h1 := congrArg (fun M : M5 Qbar => σ.toAlgHom (M a b))
      (show (g.1 * g.1⁻¹).1 = (1 : M5 Qbar) by rw [mul_inv_cancel]; rfl)
    simp only [Units.val_mul, Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul] at h1
    rw [apply_ite σ.toAlgHom, map_one, map_zero] at h1
    simpa only [mapG5, GeneralLinearGroup.map_apply, Units.val_mul, Units.val_one, Matrix.mul_apply,
      Matrix.one_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h1
  have hinv : GeneralLinearGroup.map σ.toAlgHom.toRingHom g.1⁻¹ = (mapG5 σ g).1⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul
  exact congrArg (fun m : GL F5 Qbar => m.1 k i) hinv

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

private noncomputable def classOfCycle {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep ℤ G) (F : (TopRep.homogeneousCochains X).X 1)
    (hF : (TopRep.homogeneousCochains X).d 1 2 F = 0) : continuousCohomology 1 X :=
  let D := topModLeftData (sc1 X)
  have hker : F ∈ (sc1 X).g.hom.ker := hF
  (ShortComplex.homologyMap (sc1Iso X).inv) (D.homologyIso.inv (D.π ⟨F, hker⟩))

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
    have hcomp : CategoryStruct.comp (ShortComplex.homologyMap (sc1Iso X).inv)
        (ShortComplex.homologyMap (sc1Iso X).hom) = 𝟙 _ := by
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

private lemma map_classOfCycle {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep ℤ G} {Y : TopRep ℤ H} (φ : H →ₜ* G) (f : res φ X ⟶ Y)
    (F : (TopRep.homogeneousCochains X).X 1) (hF : (TopRep.homogeneousCochains X).d 1 2 F = 0) :
    (ContinuousCohomology.map φ f 1) (classOfCycle X F hF) =
      classOfCycle Y ((cochainsMap φ f).f 1 F) (by
        have hc := ConcreteCategory.congr_hom ((cochainsMap φ f).comm 1 2) F
        simp only [ConcreteCategory.comp_apply] at hc
        rw [hc, hF, map_zero]) := by
  let α := cochainsMap φ f
  let m : sc1 X ⟶ sc1 Y :=
    (HomologicalComplex.shortComplexFunctor' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2).map α
  let DX := topModLeftData (sc1 X)
  let DY := topModLeftData (sc1 Y)
  have hF' : (TopRep.homogeneousCochains Y).d 1 2 (α.f 1 F) = 0 := by
    have hc := ConcreteCategory.congr_hom (α.comm 1 2) F
    simp only [ConcreteCategory.comp_apply] at hc
    rw [hc, hF, map_zero]
  have hsc : CategoryStruct.comp (sc1Iso X).inv
      ((HomologicalComplex.shortComplexFunctor (TopModuleCat ℤ) (ComplexShape.up ℕ) 1).map α) =
      CategoryStruct.comp m (sc1Iso Y).inv :=
    ((HomologicalComplex.natIsoSc' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2
      (by simp) (by simp)).inv.naturality α).symm
  have hstep1 : (ContinuousCohomology.map φ f 1) (classOfCycle X F hF) =
      (ShortComplex.homologyMap (sc1Iso Y).inv)
        (ShortComplex.homologyMap m (DX.homologyIso.inv (DX.π ⟨F, hF⟩))) := by
    change ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor (TopModuleCat ℤ) (ComplexShape.up ℕ) 1).map α)
      (ShortComplex.homologyMap (sc1Iso X).inv (DX.homologyIso.inv (DX.π ⟨F, hF⟩))) = _
    have hmap_eq : CategoryStruct.comp (ShortComplex.homologyMap (sc1Iso X).inv)
        (ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor (TopModuleCat ℤ) (ComplexShape.up ℕ) 1).map α)) =
        CategoryStruct.comp (ShortComplex.homologyMap m) (ShortComplex.homologyMap (sc1Iso Y).inv) := by
      rw [← ShortComplex.homologyMap_comp, hsc, ShortComplex.homologyMap_comp]
    have h1 := ConcreteCategory.congr_hom hmap_eq (DX.homologyIso.inv (DX.π ⟨F, hF⟩))
    simpa [ConcreteCategory.comp_apply] using h1
  rw [hstep1]
  change ShortComplex.homologyMap (sc1Iso Y).inv _ =
    ShortComplex.homologyMap (sc1Iso Y).inv (DY.homologyIso.inv (DY.π ⟨α.f 1 F, hF'⟩))
  congr 1
  have hnat : CategoryStruct.comp DX.π
      (CategoryStruct.comp DX.homologyIso.inv (ShortComplex.homologyMap m)) =
      CategoryStruct.comp
        (CategoryStruct.comp DX.cyclesIso.inv
          (CategoryStruct.comp (ShortComplex.cyclesMap m) DY.cyclesIso.hom))
        (CategoryStruct.comp DY.π DY.homologyIso.inv) := by
    calc
      CategoryStruct.comp DX.π (CategoryStruct.comp DX.homologyIso.inv (ShortComplex.homologyMap m))
          = CategoryStruct.comp (CategoryStruct.comp DX.π DX.homologyIso.inv) (ShortComplex.homologyMap m) :=
            (Category.assoc _ _ _).symm
      _ = CategoryStruct.comp (CategoryStruct.comp DX.cyclesIso.inv (ShortComplex.homologyπ (sc1 X)))
            (ShortComplex.homologyMap m) := by rw [DX.π_comp_homologyIso_inv]
      _ = CategoryStruct.comp DX.cyclesIso.inv
            (CategoryStruct.comp (ShortComplex.homologyπ (sc1 X)) (ShortComplex.homologyMap m)) :=
            Category.assoc _ _ _
      _ = CategoryStruct.comp DX.cyclesIso.inv
            (CategoryStruct.comp (ShortComplex.cyclesMap m) (ShortComplex.homologyπ (sc1 Y))) := by
            rw [ShortComplex.homologyπ_naturality]
      _ = CategoryStruct.comp DX.cyclesIso.inv
            (CategoryStruct.comp (ShortComplex.cyclesMap m)
              (CategoryStruct.comp (CategoryStruct.comp DY.cyclesIso.hom DY.cyclesIso.inv)
                (ShortComplex.homologyπ (sc1 Y)))) := by
            rw [Iso.hom_inv_id, Category.id_comp]
      _ = CategoryStruct.comp
            (CategoryStruct.comp DX.cyclesIso.inv
              (CategoryStruct.comp (ShortComplex.cyclesMap m) DY.cyclesIso.hom))
            (CategoryStruct.comp DY.cyclesIso.inv (ShortComplex.homologyπ (sc1 Y))) := by
            simp only [Category.assoc]
      _ = CategoryStruct.comp
            (CategoryStruct.comp DX.cyclesIso.inv
              (CategoryStruct.comp (ShortComplex.cyclesMap m) DY.cyclesIso.hom))
            (CategoryStruct.comp DY.π DY.homologyIso.inv) := by
            rw [DY.π_comp_homologyIso_inv]
  have hcy : (CategoryStruct.comp DX.cyclesIso.inv
      (CategoryStruct.comp (ShortComplex.cyclesMap m) DY.cyclesIso.hom)) ⟨F, hF⟩ =
      ⟨α.f 1 F, hF'⟩ := by
    apply Subtype.ext
    have hi : CategoryStruct.comp
        (CategoryStruct.comp DX.cyclesIso.inv
          (CategoryStruct.comp (ShortComplex.cyclesMap m) DY.cyclesIso.hom)) DY.i =
        CategoryStruct.comp DX.i m.τ₂ := by
      rw [Category.assoc, Category.assoc, ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i,
        ShortComplex.cyclesMap_i, ← Category.assoc,
        ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles]
    exact ConcreteCategory.congr_hom hi ⟨F, hF⟩
  have heval := ConcreteCategory.congr_hom hnat ⟨F, hF⟩
  simp only [ConcreteCategory.comp_apply] at heval hcy
  rw [hcy] at heval
  exact heval

private lemma cochainsMap_apply_1 {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep ℤ G} {Y : TopRep ℤ H} (φ : H →ₜ* G) (f : res φ X ⟶ Y)
    (F : (TopRep.homogeneousCochains X).X 1) (x y : H) :
    ((cochainsMap φ f).f 1 F).1 x y = f.hom (F.1 (φ x) (φ y)) :=
  rfl

private lemma d01_apply {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep ℤ G) (f : (TopRep.homogeneousCochains X).X 0) (x y : G) :
    (((TopRep.homogeneousCochains X).d 0 1) f).1 x y = f.1 y - f.1 x := by
  change (((TopRep.homogeneousCochains X).d 0 1).hom f).1 x y = f.1 y - f.1 x
  rw [TopRep.homogeneousCochains.d_apply]
  simp [TopRep.d_succ, TopRep.d_zero, TopRep.hom_sub, ContIntertwiningMap.sub_apply]

private lemma pfaffianSol_of_ringHom {L K : Type} [Field L] [CharZero L] [Field K] [CharZero K]
    (φ : L →+* K) {v : F5 → M5 ℚ}
    (hL : ∃ x : F5 → L, x ≠ 0 ∧ ∀ i j k l : F5,
      (∑ m : F5, x m • mv L v m) i j * (∑ m : F5, x m • mv L v m) k l -
      (∑ m : F5, x m • mv L v m) i k * (∑ m : F5, x m • mv L v m) j l +
      (∑ m : F5, x m • mv L v m) i l * (∑ m : F5, x m • mv L v m) j k = 0) :
    ∃ x : F5 → K, x ≠ 0 ∧ ∀ i j k l : F5,
      (∑ m : F5, x m • mv K v m) i j * (∑ m : F5, x m • mv K v m) k l -
      (∑ m : F5, x m • mv K v m) i k * (∑ m : F5, x m • mv K v m) j l +
      (∑ m : F5, x m • mv K v m) i l * (∑ m : F5, x m • mv K v m) j k = 0 := by
  obtain ⟨x, hx, hpf⟩ := hL
  refine ⟨fun i => φ (x i), ?_, ?_⟩
  · intro h0
    apply hx
    funext i
    exact φ.injective (by simpa using congrFun h0 i)
  · intro i j k l
    have hcomp : φ.comp (castHom L) = castHom K := RingHom.ext_rat _ _
    have hmap : ∀ a b : F5, (∑ m : F5, φ (x m) • mv K v m) a b =
        φ ((∑ m : F5, x m • mv L v m) a b) := by
      intro a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mv, Matrix.map_apply,
        map_sum, map_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      exact (RingHom.congr_fun hcomp (v m a b)).symm
    rw [hmap i j, hmap k l, hmap i k, hmap j l, hmap i l, hmap j k,
      ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_add, hpf i j k l, map_zero]

private lemma descent_via_map {K L : Type} [Field K] [Field L] [CharZero L] (fL : K →+* L) :
    ∃ (emb : AlgebraicClosure K →+* AlgebraicClosure L),
      (∀ (α : AlgebraicClosure K),
        (∀ τ : absoluteGaloisGroup L, (absoluteGaloisGroup.map fL τ).toAlgHom α = α) →
        ∃ z : L, algebraMap L (AlgebraicClosure L) z = emb α) := by
  let : Algebra K L := fL.toAlgebra
  have : Algebra.IsAlgebraic K (AlgebraicClosure K) := AlgebraicClosure.isAlgebraic K
  have : Algebra.IsAlgebraic L (AlgebraicClosure L) := AlgebraicClosure.isAlgebraic L
  have : Normal K (AlgebraicClosure K) :=
    { isAlgebraic := (AlgebraicClosure.isAlgebraic K).isAlgebraic
      splits' := fun x => IsAlgClosed.splits _ }
  have : Normal L (AlgebraicClosure L) :=
    { isAlgebraic := (AlgebraicClosure.isAlgebraic L).isAlgebraic
      splits' := fun x => IsAlgClosed.splits _ }
  have : Algebra.IsSeparable L (AlgebraicClosure L) :=
    ⟨fun x => (minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic x).isIntegral).separable⟩
  have : IsGalois L (AlgebraicClosure L) := IsGalois.mk
  let liftL : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
    IsAlgClosed.lift (M := AlgebraicClosure L)
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := liftL.toRingHom.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq fun q => (liftL.commutes q).symm
  refine ⟨liftL.toRingHom, fun α hfix => ?_⟩
  rw [← Set.mem_range, InfiniteGalois.mem_range_algebraMap_iff_fixed]
  intro τ
  have hcomm : τ (liftL α) = liftL ((absoluteGaloisGroup.map fL τ).toAlgHom α) :=
    ((τ.restrictScalarsHom K).restrictNormal_commutes (AlgebraicClosure K) α).symm
  exact hcomm.trans (congrArg liftL (hfix τ))

private lemma local_pfaffianSol_of_coboundary (E : RatEllipticCurve)
    (hStab : ∀ E' : RatEllipticCurve, ∀ g : G5 Qbar, d1 g →
      act g (mv Qbar (v0 E'.A E'.B)) = mv Qbar (v0 E'.A E'.B) →
      ∃ T : (E'.toWeierstrass.baseChange Qbar).Point, (5 : ℤ) • T = 0 ∧
        ∀ P : (E'.toWeierstrass.baseChange Qbar).Point,
          ∃ c : Qbar, c ≠ 0 ∧ (fun i => ∑ k, embedE E' P k * g.1⁻¹.1 k i) = c • embedE E' (P + T))
    (v : F5 → M5 ℚ) (g : G5 Qbar) (hg1 : d1 g) (hg2 : act g (mv Qbar (v0 E.A E.B)) = mv Qbar v)
    (L : Type) [Field L] [CharZero L] (fL : ℚ →+* L)
    (PL : (E.toWeierstrass.baseChange Qbar).Point)
    (hcob : ∀ τ : absoluteGaloisGroup L,
      let σ := absoluteGaloisGroup.map fL τ
      let s : G5 Qbar := g⁻¹ * mapG5 σ g
      ∃ c : Qbar, c ≠ 0 ∧
        (fun i => ∑ k, embedE E (WeierstrassCurve.Affine.Point.map σ.toAlgHom (-PL)) k * s.1⁻¹.1 k i) =
          c • embedE E (-PL)) :
    ∃ z : F5 → L, z ≠ 0 ∧ ∀ i j k l : F5,
      (∑ m : F5, z m • mv L v m) i j * (∑ m : F5, z m • mv L v m) k l -
      (∑ m : F5, z m • mv L v m) i k * (∑ m : F5, z m • mv L v m) j l +
      (∑ m : F5, z m • mv L v m) i l * (∑ m : F5, z m • mv L v m) j k = 0 := by
  let _ := hStab
  let _ := hg1
  let xQ : F5 → Qbar := fun i => ∑ k : F5, embedE E (-PL) k * g.1⁻¹.1 k i
  have hxQ_ne : xQ ≠ 0 := by
    intro h0
    apply embedE_ne_zero E (-PL)
    funext j
    have hcalc : embedE E (-PL) j = ∑ i : F5, xQ i * g.1.1 i j := by
      dsimp only [xQ]
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      have hinv : ∀ k : F5, (∑ i : F5, g.1⁻¹.1 k i * g.1.1 i j) = if k = j then 1 else 0 := by
        intro k
        have hmul : (g.1⁻¹.1 * g.1.1) k j = (1 : M5 Qbar) k j := by
          rw [← Units.val_mul, inv_mul_cancel]; rfl
        simpa only [Matrix.mul_apply, Matrix.one_apply] using hmul
      simp_rw [← Finset.mul_sum, hinv]
      simp
    rw [hcalc, h0]
    simp
  have hex_i0 : ∃ i0 : F5, xQ i0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hxQ_ne (funext hall)
  obtain ⟨i0, hi0⟩ := hex_i0
  let yQ : F5 → Qbar := fun i => (xQ i0)⁻¹ * xQ i
  have hyQ_i0 : yQ i0 = 1 := inv_mul_cancel₀ hi0
  have hyQ_fix : ∀ τ : absoluteGaloisGroup L, ∀ i : F5,
      (absoluteGaloisGroup.map fL τ).toAlgHom (yQ i) = yQ i := by
    intro τ
    set σ := absoluteGaloisGroup.map fL τ
    set s : G5 Qbar := g⁻¹ * mapG5 σ g
    obtain ⟨c, hc, hce⟩ := hcob τ
    have hxσ : ∀ i : F5, σ.toAlgHom (xQ i) = c * xQ i := by
      intro i
      have hinv_s : (mapG5 σ g).1⁻¹ = s.1⁻¹ * g.1⁻¹ := by
        have hs : mapG5 σ g = g * s := by simp [s]
        have h1 : (mapG5 σ g).1 = g.1 * s.1 := congrArg Prod.fst hs
        rw [h1, _root_.mul_inv_rev]
      calc
        σ.toAlgHom (xQ i)
            = ∑ k : F5, σ.toAlgHom (embedE E (-PL) k) * σ.toAlgHom (g.1⁻¹.1 k i) := by
              simp [xQ, map_sum, map_mul]
        _ = ∑ k : F5, embedE E (WeierstrassCurve.Affine.Point.map σ.toAlgHom (-PL)) k *
              (mapG5 σ g).1⁻¹.1 k i := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [congrFun (embedE_map E σ (-PL)) k, mapG5_inv_fst σ g k i]
        _ = ∑ k : F5, embedE E (WeierstrassCurve.Affine.Point.map σ.toAlgHom (-PL)) k *
              (∑ m : F5, s.1⁻¹.1 k m * g.1⁻¹.1 m i) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hinv_s]
              rfl
        _ = ∑ m : F5, (∑ k : F5, embedE E (WeierstrassCurve.Affine.Point.map σ.toAlgHom (-PL)) k *
              s.1⁻¹.1 k m) * g.1⁻¹.1 m i := by
              simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
        _ = ∑ m : F5, (c * embedE E (-PL) m) * g.1⁻¹.1 m i := by
              refine Finset.sum_congr rfl fun m _ => ?_
              have hm := congrFun hce m
              simp only [Pi.smul_apply, smul_eq_mul] at hm
              rw [hm]
        _ = c * xQ i := by
              dsimp only [xQ]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by ring
    intro i
    dsimp only [yQ]
    rw [map_mul, map_inv₀, hxσ i0, hxσ i]
    field_simp
  -- Now descend yQ from Qbar to L via descent_via_map
  obtain ⟨emb, hemb⟩ := descent_via_map fL
  have hdesc : ∀ i : F5, ∃ z : L, algebraMap L (AlgebraicClosure L) z = emb (yQ i) :=
    fun i => hemb (yQ i) (fun τ => hyQ_fix τ i)
  choose z hz using hdesc
  refine ⟨z, ?_, ?_⟩
  · intro h0
    have h1 := hz i0
    rw [h0, Pi.zero_apply, map_zero, hyQ_i0, map_one] at h1
    exact zero_ne_one h1
  · intro i j k l
    apply (algebraMap L (AlgebraicClosure L)).injective
    have hcomp_L : (algebraMap L (AlgebraicClosure L)).comp (castHom L) = castHom (AlgebraicClosure L) :=
      RingHom.ext_rat _ _
    have hcomp_Q : emb.comp (castHom Qbar) = castHom (AlgebraicClosure L) :=
      RingHom.ext_rat _ _
    have hmat_eq : ∀ a b : F5,
        algebraMap L (AlgebraicClosure L) ((∑ m : F5, z m • mv L v m) a b) =
          emb ((∑ m : F5, yQ m • mv Qbar v m) a b) := by
      intro a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mv, Matrix.map_apply,
        map_sum, map_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hz m]
      congr 1
      exact (RingHom.congr_fun hcomp_L (v m a b)).trans (RingHom.congr_fun hcomp_Q (v m a b)).symm
    rw [map_zero, map_add, map_sub, map_mul, map_mul, map_mul,
      hmat_eq i j, hmat_eq k l, hmat_eq i k, hmat_eq j l, hmat_eq i l, hmat_eq j k,
      ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_add]
    have hpfQ := pfaffiansZero_of_orbit E v g hg2 (-PL) (xQ i0)⁻¹ i j k l
    rw [hpfQ, map_zero]

end EllipticCurveLocalPoints

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro hStab E _ v g hg c _ hreal hsel
  have hg1 : EllipticCurveLocalPoints.d1 g := hg.1
  have hg2 : EllipticCurveLocalPoints.act g
      (EllipticCurveLocalPoints.mv (AlgebraicClosure ℚ) (EllipticCurveLocalPoints.v0 E.A E.B)) =
      EllipticCurveLocalPoints.mv (AlgebraicClosure ℚ) v := hg.2
  -- Helper: extract a local solution in any completion L where the class restricts to 0
  have solve_at : ∀ (L : Type) [Field L] [CharZero L] (fL : ℚ →+* L)
      {X : TopRep ℤ (absoluteGaloisGroup ℚ)}
      (ι : res (↑(ContinuousMonoidHom.id (absoluteGaloisGroup ℚ))) X ⟶ E.toWeierstrass.galoisRepresentation)
      (F : (TopRep.homogeneousCochains X).X 1)
      (hF : (TopRep.homogeneousCochains X).d 1 2 F = 0)
      (x : continuousCohomology 1 X),
      (ContinuousCohomology.map (absoluteGaloisGroup.map fL) (𝟙 _) 1).hom
        ((ContinuousCohomology.map (ContinuousMonoidHom.id (absoluteGaloisGroup ℚ)) ι 1).hom.toAddMonoidHom x) = 0 →
      x = EllipticCurveLocalPoints.classOfCycle X F hF →
      (∀ σ, ι.hom (F.1 1 σ) = (c.1.1 1 σ).1) →
      ∃ z : Fin 5 → L, z ≠ 0 ∧ ∀ i j k l : Fin 5,
        (∑ m : Fin 5, z m • EllipticCurveLocalPoints.mv L v m) i j *
          (∑ m : Fin 5, z m • EllipticCurveLocalPoints.mv L v m) k l -
        (∑ m : Fin 5, z m • EllipticCurveLocalPoints.mv L v m) i k *
          (∑ m : Fin 5, z m • EllipticCurveLocalPoints.mv L v m) j l +
        (∑ m : Fin 5, z m • EllipticCurveLocalPoints.mv L v m) i l *
          (∑ m : Fin 5, z m • EllipticCurveLocalPoints.mv L v m) j k = 0 := by
    intro L _ _ fL X ι F hF x hzero hx hF_eq
    subst hx
    change (ContinuousCohomology.map (absoluteGaloisGroup.map fL) (𝟙 _) 1)
      ((ContinuousCohomology.map (ContinuousMonoidHom.id (absoluteGaloisGroup ℚ)) ι 1)
        (EllipticCurveLocalPoints.classOfCycle X F hF)) = 0 at hzero
    rw [EllipticCurveLocalPoints.map_classOfCycle, EllipticCurveLocalPoints.map_classOfCycle,
      EllipticCurveLocalPoints.classOfCycle_eq_zero_iff] at hzero
    obtain ⟨f0, hf0⟩ := hzero
    let PL : (E.toWeierstrass.baseChange (AlgebraicClosure ℚ)).Point := f0.1 1
    refine EllipticCurveLocalPoints.local_pfaffianSol_of_coboundary E hStab v g hg1 hg2 L fL PL ?_
    intro τ
    set σ := absoluteGaloisGroup.map fL τ
    set s := g⁻¹ * EllipticCurveLocalPoints.mapG5 σ g
    have hs1 : EllipticCurveLocalPoints.d1 s := by
      have h1 := hg1
      dsimp only [s, EllipticCurveLocalPoints.d1, EllipticCurveLocalPoints.mapG5] at h1 ⊢
      simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv,
        map_mul, map_inv, mul_pow, inv_pow, GeneralLinearGroup.map_det]
      apply Units.ext
      have h1v : (g.1.det : AlgebraicClosure ℚ) * (g.2.det : AlgebraicClosure ℚ) ^ 2 = 1 := by
        simpa using congrArg Units.val h1
      have hmap := congrArg σ.toAlgHom.toRingHom h1v
      simp only [map_mul, map_pow, map_one] at hmap
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one, Units.val_inv_eq_inv_val,
        Units.coe_map, MonoidHom.coe_coe]
      rw [mul_mul_mul_comm]
      have hinv : ((g.1.det : AlgebraicClosure ℚ))⁻¹ * (((g.2.det : AlgebraicClosure ℚ)) ^ 2)⁻¹ = 1 := by
        rw [← _root_.mul_inv_rev, mul_comm ((g.2.det : AlgebraicClosure ℚ) ^ 2), h1v, inv_one]
      rw [hinv, hmap, mul_one]
    have hs2 : EllipticCurveLocalPoints.act s
        (EllipticCurveLocalPoints.mv (AlgebraicClosure ℚ) (EllipticCurveLocalPoints.v0 E.A E.B)) =
        EllipticCurveLocalPoints.mv (AlgebraicClosure ℚ) (EllipticCurveLocalPoints.v0 E.A E.B) := by
      have hact_mul : ∀ (a b : EllipticCurveLocalPoints.G5 (AlgebraicClosure ℚ))
          (u : Fin 5 → Matrix (Fin 5) (Fin 5) (AlgebraicClosure ℚ)),
          EllipticCurveLocalPoints.act (a * b) u =
            EllipticCurveLocalPoints.act a (EllipticCurveLocalPoints.act b u) := by
        intro a b u
        funext i
        dsimp only [EllipticCurveLocalPoints.act]
        simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Matrix.mul_apply,
          Matrix.transpose_mul, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, smul_mul_assoc,
          mul_smul_comm, smul_smul, Finset.sum_smul, Matrix.mul_assoc]
        rw [Finset.sum_comm]
      have hact_map : EllipticCurveLocalPoints.act (EllipticCurveLocalPoints.mapG5 σ g)
          (EllipticCurveLocalPoints.mv (AlgebraicClosure ℚ) (EllipticCurveLocalPoints.v0 E.A E.B)) =
          EllipticCurveLocalPoints.mv (AlgebraicClosure ℚ) v := by
        funext i
        ext a b
        have hi := congrArg (fun M : Matrix (Fin 5) (Fin 5) (AlgebraicClosure ℚ) => σ.toAlgHom (M a b))
          (congrFun hg2 i)
        have hfix : ∀ q : ℚ, σ.toAlgHom (castHom (AlgebraicClosure ℚ) q) = castHom (AlgebraicClosure ℚ) q := by
          intro q
          exact RingHom.congr_fun (RingHom.ext_rat (σ.toAlgHom.toRingHom.comp (castHom _)) (castHom _)) q
        simpa [EllipticCurveLocalPoints.act, EllipticCurveLocalPoints.mv,
          EllipticCurveLocalPoints.mapG5, GeneralLinearGroup.map_apply, Matrix.sum_apply,
          Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
          smul_eq_mul, map_sum, map_mul, hfix] using hi
      rw [show s = g⁻¹ * EllipticCurveLocalPoints.mapG5 σ g from rfl, hact_mul, hact_map, ← hg2,
        ← hact_mul, inv_mul_cancel]
      funext i
      simp [EllipticCurveLocalPoints.act, Matrix.one_apply]
    have hcob_val : (c.1.1 1 σ).1 =
        WeierstrassCurve.Affine.Point.map σ.toAlgHom PL - PL := by
      have hev := congrArg (fun G => G.1 1 τ) hf0
      rw [EllipticCurveLocalPoints.d01_apply, EllipticCurveLocalPoints.cochainsMap_apply_1,
        EllipticCurveLocalPoints.cochainsMap_apply_1] at hev
      have h1 : absoluteGaloisGroup.map fL 1 = 1 := map_one _
      have hf0_τ : f0.1 τ = WeierstrassCurve.Affine.Point.map σ.toAlgHom PL := by
        have hinv := DFunLike.ext_iff.mp (f0.2 τ) τ
        simp only [ContRepresentation.coind₁_apply_apply, inv_mul_cancel] at hinv
        exact hinv.symm
      have hev' : f0.1 τ - f0.1 1 = ι.hom (F.1 (absoluteGaloisGroup.map fL 1) σ) := hev
      rw [h1, hF_eq σ, hf0_τ] at hev'
      exact hev'.symm
    have hT_eq : (Classical.choose (hStab E s hs1 hs2)) =
        WeierstrassCurve.Affine.Point.map σ.toAlgHom PL - PL := by
      rw [← hcob_val]
      exact (hreal σ).symm
    obtain ⟨c0, hc0, hce0⟩ := (Classical.choose_spec (hStab E s hs1 hs2)).2
      (WeierstrassCurve.Affine.Point.map σ.toAlgHom (-PL))
    refine ⟨c0, hc0, ?_⟩
    change (fun i => ∑ k, EllipticCurveLocalPoints.embedE E
        (WeierstrassCurve.Affine.Point.map σ.toAlgHom (-PL)) k * s.1⁻¹.1 k i) =
      c0 • EllipticCurveLocalPoints.embedE E (-PL)
    have hce0' : (fun i => ∑ k, EllipticCurveLocalPoints.embedE E
        (WeierstrassCurve.Affine.Point.map σ.toAlgHom (-PL)) k * s.1⁻¹.1 k i) =
      c0 • EllipticCurveLocalPoints.embedE E
        (WeierstrassCurve.Affine.Point.map σ.toAlgHom (-PL) + Classical.choose (hStab E s hs1 hs2)) :=
      hce0
    rw [hce0', hT_eq, map_neg]
    congr 2
    abel
  constructor
  · -- Real place: Rat.infinitePlace
    let vR : InfinitePlace ℚ := Rat.infinitePlace
    have : CharZero vR.Completion :=
      charZero_of_injective_algebraMap (algebraMap ℚ vR.Completion).injective
    have hvR_real : vR.IsReal := by
      rw [InfinitePlace.isReal_iff]
      exact RingHom.ext_rat _ _
    have hzeroR := (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp hsel.1 vR
    exact EllipticCurveLocalPoints.pfaffianSol_of_ringHom
      (InfinitePlace.Completion.ringEquivRealOfIsReal hvR_real).toRingHom
      (solve_at vR.Completion _ _ c.1 c.2 _ hzeroR rfl (fun _ => rfl))
  · -- Finite places: Padic p
    intro p hp
    let e := (Padic.adicCompletionEquiv (RingOfIntegers ℚ) ⟨p, hp.out⟩).symm
    have : CharZero (((Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).symm ⟨p, hp.out⟩).adicCompletion ℚ) :=
      ⟨fun a b h => by
        have h' := congrArg e h
        simpa using h'⟩
    have hzeroP := (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp hsel.2
      ((Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).symm ⟨p, hp.out⟩)
    have hsolP := solve_at
      (((Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).symm ⟨p, hp.out⟩).adicCompletion ℚ)
      _ _ c.1 c.2 _ hzeroP rfl (fun _ => rfl)
    exact EllipticCurveLocalPoints.pfaffianSol_of_ringHom e.toRingHom hsolP
