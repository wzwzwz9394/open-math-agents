import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4
/-!
Mod-two sphere homology, using the PoincareLib construction of the singular subdivision, excision and sphere recurrence.
Adapted from the PoincareLib contributors, LehengChen/PoincareConjecture at
60de1a94ca7038d04ed123b490a3229f8aa5fa75, via frenzymath/Poincare-Conjecture at
432c38f2aa5a30efb13871292d17b4a3309a496a and its byte-identical PoincareLib
delivery in frenzymath/PoincareConjecture at 62db01af9388dc1d9b56b66d6674f4c09b2318a2.
Licensed under Apache-2.0. Copyright (c) 2026 The PoincareLib contributors.
The original module names are preserved in section headings. This adaptation makes
category composition explicit, combines the modules, transports the module-valued
homology to coefficients in the field with two elements.
-/


namespace ModTwoSphere

abbrev F2 := ZMod 2

noncomputable section ModTwoRelativeChains

/-!
Actual mod-two relative singular chains

Relative chains are the cokernel of the actual subspace-chain inclusion.
The coefficient object and all topological spaces retain the same universe.
Homotopies of pairs descend the natural singular prism through these cokernels.
-/


open CategoryTheory Limits MonoidalCategory
open scoped Simplicial BigOperators unitInterval

universe u

namespace Poincare.Topology

abbrev modTwoCoefficient : ModuleCat.{u} F2 :=
  ModuleCat.of F2 (ULift.{u} F2)

abbrev modTwoChainsFunctor :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} F2) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} F2)).obj
    modTwoCoefficient

abbrev ic (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} F2) Nat :=
  modTwoChainsFunctor.obj (TopCat.of X)

abbrev modTwoHomology (X : Type u) [TopologicalSpace X] (n : Nat) :
    ModuleCat.{u} F2 :=
  (ic X).homology n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def modTwoSubspaceChains (A : Set X) : ic A ⟶ ic X :=
  modTwoChainsFunctor.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem modTwoSubspaceChains_mono (A : Set X) : Mono (modTwoSubspaceChains A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (modTwoChainsFunctor.map i)
  infer_instance

abbrev modTwoRelativeChains (A : Set X) : ChainComplex (ModuleCat.{u} F2) Nat :=
  cokernel (modTwoSubspaceChains A)

abbrev modTwoRelativeHomology (A : Set X) (n : Nat) : ModuleCat.{u} F2 :=
  (modTwoRelativeChains A).homology n

abbrev modTwoRelativeProjection (A : Set X) :
    ic X ⟶ modTwoRelativeChains A :=
  cokernel.π (modTwoSubspaceChains A)

abbrev modTwoToRelativeHomology (A : Set X) (n : Nat) :
    modTwoHomology X n ⟶ modTwoRelativeHomology A n :=
  HomologicalComplex.homologyMap (modTwoRelativeProjection A) n

def modTwoRelativeMap (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : modTwoRelativeChains A ⟶ modTwoRelativeChains B :=
  cokernel.map (modTwoSubspaceChains A) (modTwoSubspaceChains B)
    (modTwoChainsFunctor.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (modTwoChainsFunctor.map (TopCat.ofHom f)) (by
      simp only [modTwoSubspaceChains, ← Functor.map_comp]
      rfl)

theorem modTwoRelativeMap_projection (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (modTwoRelativeProjection A ) ( modTwoRelativeMap f hf)) =
      (CategoryStruct.comp (modTwoChainsFunctor.map (TopCat.ofHom f) ) ( modTwoRelativeProjection B)) :=
  cokernel.π_desc _ _ _

abbrev modTwoPairSequence (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} F2) Nat) :=
  ShortComplex.cokernelSequence (modTwoSubspaceChains A)

theorem modTwoPairSequence_shortExact (A : Set X) :
    (modTwoPairSequence A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (modTwoSubspaceChains A)
  mono_f := modTwoSubspaceChains_mono A

theorem integral_contractible_homology_isZero
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (n : Nat) (hn : n ≠ 0) : IsZero (modTwoHomology X n) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let a : TopCat.of X ⟶ TopCat.of (ULift.{u} Unit) :=
    TopCat.ofHom (ContinuousMap.const X (ULift.up ()))
  let b : TopCat.of (ULift.{u} Unit) ⟶ TopCat.of X :=
    TopCat.ofHom (ContinuousMap.const (ULift.{u} Unit) x)
  have hz : IsZero (modTwoHomology (ULift.{u} Unit) n) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} F2) n modTwoCoefficient (TopCat.of (ULift.{u} Unit)) hn
  have H' : TopCat.Homotopy (𝟙 (TopCat.of X)) ((CategoryStruct.comp (a ) ( b))) := H
  have heq := H'.congr_homologyMap_singularChainComplexFunctor modTwoCoefficient n
  rw [IsZero.iff_id_eq_zero]
  have hmap : HomologicalComplex.homologyMap (modTwoChainsFunctor.map ((CategoryStruct.comp (a ) ( b)))) n = 0 := by
    rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
    rw [hz.eq_of_tgt (HomologicalComplex.homologyMap (modTwoChainsFunctor.map a) n) 0,
      zero_comp]
  have hid : HomologicalComplex.homologyMap
      (modTwoChainsFunctor.map (𝟙 (TopCat.of X))) n = 0 := heq.trans hmap
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at hid
  exact hid

end Poincare.Topology

end ModTwoRelativeChains

noncomputable section ModTwoChainCoordinates

/-!
Coordinates of actual mod-two singular chains

The coproduct coordinates are indexed by continuous maps from the standard
simplex. Subspace chains correspond to the coordinates whose entire simplex
image lies in the subspace. The resulting splitting is degreewise.
-/


open CategoryTheory Limits
open scoped Simplicial BigOperators

universe u

namespace Poincare.Topology

abbrev isp (n : Nat) := stdSimplex Real (Fin (n + 1))

def modTwoSimplexFace (n : Nat) (i : Fin (n + 2)) :
    C(isp n, isp (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def isg {n : Nat} (s : C(isp n, X)) :
    modTwoCoefficient.{u} ⟶ (ic X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def modTwoChainCoordinates (X : Type u) [TopologicalSpace X] (n : Nat) :
    (ic X).X n ≃ₗ[F2]
      (C(isp n, X) →₀ ULift.{u} F2) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan modTwoCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit F2 (ULift.{u} F2) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem modTwoChainCoordinates_generator {n : Nat}
    (s : C(isp n, X)) (a : ULift.{u} F2) :
    modTwoChainCoordinates X n (isg s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan modTwoCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit F2 (ULift.{u} F2) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan modTwoCoefficient n)
    (ModuleCat.finsuppCoconeIsColimit F2 (ULift.{u} F2) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (isg s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := F2) (M := ULift.{u} F2) E
    (e.hom (isg s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem modTwoSingularGenerator_boundary {n : Nat}
    (s : C(isp (n + 1), X)) :
    (CategoryStruct.comp (isg s ) ( (ic X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : F2) ^ i.val) •
        isg (s.comp (modTwoSimplexFace n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex modTwoCoefficient).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : F2) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (modTwoSimplexFace n i)))
  rw [SSet.ιChainComplex_d]
  simp_rw [← Int.cast_smul_eq_zsmul F2, Int.cast_pow, Int.cast_neg, Int.cast_one]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : F2) ^ i.val) • S.ιChainComplex (R := modTwoCoefficient) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (modTwoSimplexFace n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem modTwoSingularGenerator_map {n : Nat}
    (s : C(isp n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (isg s ) (
      (modTwoChainsFunctor.map (TopCat.ofHom f)).f n)) =
        isg (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) modTwoCoefficient).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem integral_subspace_range_iff (A : Set X) (n : Nat)
    (c : (ic X).X n) :
    c ∈ LinearMap.range ((modTwoSubspaceChains A).f n).hom ↔
      ∀ s ∈ (modTwoChainCoordinates X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(isp n, A) → C(isp n, X) := fun s => v.comp s
  let i := (modTwoSubspaceChains A).f n
  let EA := modTwoChainCoordinates A n
  let EX := modTwoChainCoordinates X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(isp n, X) => k z) h
  have hgen (s : C(isp n, A)) :
      (CategoryStruct.comp (isg s ) ( i)) = isg (f s) :=
    modTwoSingularGenerator_map s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} F2) F2 f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = isg s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (modTwoChainCoordinates_generator s a).symm
    have hg : i (isg s a) = isg (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, modTwoChainCoordinates_generator, Finsupp.mapDomain_single]
  have happ (a : (ic A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(isp n, X)) :
      s ∈ Set.range f ↔ Set.range s ⊆ A := by
    constructor
    · rintro ⟨t, rfl⟩ y ⟨z, rfl⟩
      exact (t z).property
    · intro hs
      refine ⟨⟨fun z => ⟨s z, hs ⟨z, rfl⟩⟩, s.continuous.subtype_mk _⟩, ?_⟩
      ext z
      rfl
  have hrange : c ∈ LinearMap.range i.hom ↔ EX c ∈ Set.range (Finsupp.mapDomain f) := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨EA a, (happ a).symm⟩
    · rintro ⟨a, ha⟩
      refine ⟨EA.symm a, EX.injective ?_⟩
      rw [happ, EA.apply_symm_apply, ha]
  change c ∈ LinearMap.range i.hom ↔ ∀ s ∈ (EX c).support, Set.range s ⊆ A
  rw [hrange, Finsupp.mem_range_mapDomain_iff f hf]
  constructor
  · intro h s hs
    apply (hfrange s).mp
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hs) (h s hn)
  · intro h s hs
    by_contra hn
    exact hs ((hfrange s).mpr (h s (Finsupp.mem_support_iff.mpr hn)))

theorem integral_chain_finite_representation (n : Nat)
    (c : (ic X).X n) :
    c = ∑ s ∈ (modTwoChainCoordinates X n c).support,
      isg s (modTwoChainCoordinates X n c s) := by
  apply (modTwoChainCoordinates X n).injective
  simp only [map_sum]
  calc
    modTwoChainCoordinates X n c =
        ∑ s ∈ (modTwoChainCoordinates X n c).support,
          Finsupp.single s (modTwoChainCoordinates X n c s) :=
      (Finsupp.sum_single (modTwoChainCoordinates X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (modTwoChainCoordinates_generator s _).symm

end Poincare.Topology

end ModTwoChainCoordinates

noncomputable section ModTwoHomologyZero

/-!
The augmentation of mod-two homology in degree zero

Point classes generate degree-zero singular homology. The augmentation sends
each point class to one and is natural for every continuous map.
-/


open CategoryTheory Limits
open scoped Simplicial

universe u

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def modTwoHomologyZeroAugmentation (X : Type u) [TopologicalSpace X] :
    modTwoHomology X 0 ⟶ modTwoCoefficient :=
  (TopCat.of X).singularHomology₀ε modTwoCoefficient

def modTwoPointClass (x : X) : modTwoCoefficient ⟶ modTwoHomology X 0 :=
  (CategoryStruct.comp ((ic X).liftCycles
    (isg (ContinuousMap.const (isp 0) x))
    0 (by simp) (by simp) ) ( (ic X).homologyπ 0))

theorem modTwoPointClass_augmentation (x : X) :
    (CategoryStruct.comp (modTwoPointClass x ) ( modTwoHomologyZeroAugmentation X)) = 𝟙 _ := by
  exact (TopCat.toSSet.obj (TopCat.of X)).liftCycles_ιChainComplex_homologyπ_homology₀ε
    modTwoCoefficient _

theorem modTwoHomologyZero_hom_ext {M : ModuleCat.{u} F2}
    (f g : modTwoHomology X 0 ⟶ M)
    (h : ∀ x : X, (CategoryStruct.comp (modTwoPointClass x ) ( f)) = (CategoryStruct.comp (modTwoPointClass x ) ( g))) : f = g := by
  let K := ic X
  let e := K.iCyclesIso 0 0 (by simp) (by simp)
  apply (cancel_epi (K.homologyπ 0)).mp
  apply (cancel_epi e.inv).mp
  apply SSet.chainComplex_hom_ext
  intro z
  obtain ⟨s, rfl⟩ := ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌)).symm.surjective z
  have hs : s = ContinuousMap.const (isp 0) (s default) := by
    ext t
    exact congrArg s (Subsingleton.elim t default)
  have hl : (CategoryStruct.comp (isg s ) ( e.inv)) =
      K.liftCycles (isg s) 0 (by simp) (by simp) := by
    apply (cancel_mono (K.iCycles 0)).mp
    rw [Category.assoc, HomologicalComplex.iCyclesIso_inv_hom_id,
      Category.comp_id, HomologicalComplex.liftCycles_i]
  change (CategoryStruct.comp (isg s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( f)))))) =
    (CategoryStruct.comp (isg s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( g))))))
  rw [← Category.assoc (isg s), hl,
    ← Category.assoc (isg s), hl, hs]
  exact h (s default)

theorem modTwoPointClass_map (f : C(X, Y)) (x : X) :
    (CategoryStruct.comp (modTwoPointClass x ) ( HomologicalComplex.homologyMap
        (modTwoChainsFunctor.map (TopCat.ofHom f)) 0)) = modTwoPointClass (f x) := by
  let F := modTwoChainsFunctor.map (TopCat.ofHom f)
  let sx := isg (ContinuousMap.const (isp 0) x)
  let sy := isg (ContinuousMap.const (isp 0) (f x))
  have hs : (CategoryStruct.comp (sx ) ( F.f 0)) = sy := by
    exact modTwoSingularGenerator_map (ContinuousMap.const (isp 0) x) f
  have hl : (ic Y).liftCycles ((CategoryStruct.comp (sx ) ( F.f 0))) 0 (by simp)
      (by rw [Category.assoc, F.comm, ← Category.assoc]; simp) =
        (ic Y).liftCycles sy 0 (by simp) (by simp) := by
    apply (cancel_mono ((ic Y).iCycles 0)).mp
    rw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, hs]
  change (CategoryStruct.comp (((CategoryStruct.comp ((ic X).liftCycles sx 0 (by simp) (by simp) ) (
      (ic X).homologyπ 0))) ) ( HomologicalComplex.homologyMap F 0)) =
    (CategoryStruct.comp ((ic Y).liftCycles sy 0 (by simp) (by simp) ) (
      (ic Y).homologyπ 0))
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap, hl]

theorem modTwoHomologyZeroAugmentation_natural (f : C(X, Y)) :
    (CategoryStruct.comp (HomologicalComplex.homologyMap (modTwoChainsFunctor.map (TopCat.ofHom f)) 0 ) (
      modTwoHomologyZeroAugmentation Y)) = modTwoHomologyZeroAugmentation X := by
  apply modTwoHomologyZero_hom_ext
  intro x
  rw [← Category.assoc, modTwoPointClass_map,
    modTwoPointClass_augmentation, modTwoPointClass_augmentation]

theorem modTwoHomologyZeroAugmentation_isIso (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] : IsIso (modTwoHomologyZeroAugmentation X) := by
  change IsIso ((TopCat.of X).singularHomology₀ε modTwoCoefficient)
  infer_instance

/-- For a path-connected target the kernel on `H_0` is the augmentation kernel. -/
def modTwoHomologyZeroMapKernelIso (f : C(X, Y)) [PathConnectedSpace Y] :
    kernel (HomologicalComplex.homologyMap (modTwoChainsFunctor.map (TopCat.ofHom f)) 0) ≅
      kernel (modTwoHomologyZeroAugmentation X) := by
  let := modTwoHomologyZeroAugmentation_isIso Y
  exact (kernelCompMono _ (modTwoHomologyZeroAugmentation Y)).symm ≪≫
    kernelIsoOfEq (modTwoHomologyZeroAugmentation_natural f)

end Poincare.Topology

end ModTwoHomologyZero

noncomputable section ModTwoZeroSphere

/-!
The mod-two reduced homology of the zero-sphere

The two point classes give two free integral coordinates. Augmentation is
their sum, whose kernel is the integral module generated by their difference.
-/


open CategoryTheory Limits

universe u

namespace Poincare.Topology

private def modTwoPairSum :
    ModuleCat.of F2 (Bool → ULift.{u} F2) ⟶ modTwoCoefficient :=
  ModuleCat.ofHom
    ((LinearMap.proj false : (Bool → ULift.{u} F2) →ₗ[F2] ULift.{u} F2) +
      LinearMap.proj true)

private def modTwoPairSumKernelIso : kernel modTwoPairSum.{u} ≅ modTwoCoefficient := by
  let e : LinearMap.ker modTwoPairSum.{u}.hom ≃ₗ[F2] ULift.{u} F2 :=
    { toFun := fun z => z.val false
      invFun := fun a => ⟨fun b => if b then -a else a, by
        change a + -a = 0
        exact add_neg_cancel a⟩
      left_inv := by
        intro z
        apply Subtype.ext
        funext b
        cases b
        · rfl
        · have hz : z.val false + z.val true = 0 := z.property
          have ht : z.val true = -z.val false := by
            simpa using congrArg (fun a => a - z.val false) hz
          exact ht.symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ModuleCat.kernelIsoKer modTwoPairSum ≪≫ e.toModuleIso

/-- A space with exactly two path components has augmentation kernel `Z`. -/
def modTwoTwoComponentsAugmentationKernelIso
    (X : Type u) [TopologicalSpace X] (e : ZerothHomotopy X ≃ Bool) :
    kernel (modTwoHomologyZeroAugmentation X) ≅ modTwoCoefficient := by
  classical
  let Q : ZerothHomotopy X → ModuleCat.{u} F2 := fun _ => modTwoCoefficient
  let eS : (∐ Q) ≅ ModuleCat.of F2 (ZerothHomotopy X →₀ ULift.{u} F2) :=
    colimit.isoColimitCocone
      ⟨_, ModuleCat.finsuppCoconeIsColimit F2 (ULift.{u} F2) (ZerothHomotopy X)⟩
  let eF : ModuleCat.of F2 (ZerothHomotopy X →₀ ULift.{u} F2) ≅
      ModuleCat.of F2 (Bool → ULift.{u} F2) :=
    ((Finsupp.domLCongr (R := F2) (M := ULift.{u} F2) e).trans
      (Finsupp.linearEquivFunOnFinite F2 (ULift.{u} F2) Bool)).toModuleIso
  let eH := (TopCat.of X).singularHomology₀Iso modTwoCoefficient
  let E := eH ≪≫ eS ≪≫ eF
  have hsum : (CategoryStruct.comp (eS.hom ) ( (CategoryStruct.comp (eF.hom ) ( modTwoPairSum)))) = Limits.Sigma.desc (fun _ => 𝟙 modTwoCoefficient) := by
    apply Sigma.hom_ext
    intro i
    have hi : (CategoryStruct.comp (Sigma.ι Q i ) ( eS.hom)) =
        ModuleCat.ofHom (Finsupp.lsingle i (R := F2) (M := ULift.{u} F2)) :=
      colimit.isoColimitCocone_ι_hom _ _
    rw [← Category.assoc, hi, Sigma.ι_desc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change ((Finsupp.linearEquivFunOnFinite F2 (ULift.{u} F2) Bool)
        ((Finsupp.domLCongr (R := F2) (M := ULift.{u} F2) e) (Finsupp.single i a))) false +
      ((Finsupp.linearEquivFunOnFinite F2 (ULift.{u} F2) Bool)
        ((Finsupp.domLCongr (R := F2) (M := ULift.{u} F2) e) (Finsupp.single i a))) true = a
    rw [Finsupp.domLCongr_single, Finsupp.linearEquivFunOnFinite_single]
    cases e i <;> simp
  have hE : (CategoryStruct.comp (modTwoHomologyZeroAugmentation X ) ( (Iso.refl modTwoCoefficient).hom)) =
      (CategoryStruct.comp (E.hom ) ( modTwoPairSum)) := by
    rw [Iso.refl_hom, Category.comp_id]
    change modTwoHomologyZeroAugmentation X = (CategoryStruct.comp (((CategoryStruct.comp (eH.hom ) ( (CategoryStruct.comp (eS.hom ) ( eF.hom))))) ) ( modTwoPairSum))
    rw [Category.assoc, Category.assoc, hsum]
    exact ((TopCat.of X).singularHomology₀Iso_sigma_desc_id modTwoCoefficient).symm
  exact kernel.mapIso _ _ E (Iso.refl _) hE ≪≫ modTwoPairSumKernelIso

private def modTwoZerothHomotopyEquivOfTotallyDisconnected
    (X : Type u) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    ZerothHomotopy X ≃ X where
  toFun := ZerothHomotopy.lift id (by
    intro x y p
    have h := TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1
    simpa using h)
  invFun := ZerothHomotopy.mk
  left_inv := by
    intro q
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective q
    rfl
  right_inv := fun _ => rfl

private def modTwoRealUnitSphereEquivBool : Metric.sphere (0 : Real) 1 ≃ Bool where
  toFun x := if x.val = 1 then true else false
  invFun b := ⟨if b then 1 else -1, by cases b <;> simp⟩
  left_inv x := by
    have hxnorm : |x.val| = 1 := by
      have hx : dist x.val (0 : Real) = 1 := x.property
      rw [Real.dist_eq, sub_zero] at hx
      exact hx
    have hx : x.val = 1 ∨ x.val = -1 := abs_eq_abs.mp (by simpa using hxnorm)
    apply Subtype.ext
    rcases hx with hx | hx <;> norm_num [hx]
  right_inv b := by cases b <;> norm_num

private def modTwoZeroSphereEquivBool :
    Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1 ≃ Bool := by
  let e := (OrthonormalBasis.singleton (Fin 1) Real).repr.symm
  let eS : Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1 ≃ Metric.sphere (0 : Real) 1 :=
    e.toEquiv.subtypeEquiv (fun x => by
      simp only [Metric.mem_sphere, dist_zero_right]
      change (‖x‖ = 1) ↔ ‖e x‖ = 1
      rw [e.norm_map]
      rfl)
  exact eS.trans modTwoRealUnitSphereEquivBool

/-- The zero-sphere supplies the explicit integral base of sphere homology. -/
def modTwoZeroSphereAugmentationKernelIso :
    kernel (modTwoHomologyZeroAugmentation
      (Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1)) ≅ modTwoCoefficient := by
  let S := Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1
  let : Finite S := Finite.of_equiv Bool modTwoZeroSphereEquivBool.symm
  exact modTwoTwoComponentsAugmentationKernelIso S
    ((modTwoZerothHomotopyEquivOfTotallyDisconnected S).trans modTwoZeroSphereEquivBool)

end Poincare.Topology

end ModTwoZeroSphere

noncomputable section ModTwoSmallChains

/-!
Small mod-two singular chains

Small chains are the integer span of singular simplices whose entire image
lies in one member of the supplied family. The differential and inclusion
are restrictions of the actual singular-chain maps.
-/


open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

def ModTwoSmallSimplex (U : I → Set X) {n : Nat}
    (s : C(isp n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def modTwoSmallChains (U : I → Set X) (n : Nat) :
    Submodule F2 ((ic X).X n) :=
  Submodule.span F2 (Set.range (fun s : {s : C(isp n, X) //
    ModTwoSmallSimplex U s} => isg s.val (ULift.up 1)))

def modTwoSmallChainComplex (U : I → Set X) :
    ChainComplex (ModuleCat.{u} F2) Nat := by
  have hpres (i j : Nat) (c : modTwoSmallChains U i) :
      (ic X).d i j c.val ∈ modTwoSmallChains U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : modTwoSmallChains U (j + 1) ≤
          (modTwoSmallChains U j).comap ((ic X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (ic X).d (j + 1) j
          (isg s.val (ULift.up 1)) ∈ modTwoSmallChains U j
        let ev : (modTwoCoefficient.{u} ⟶ (ic X).X j) →ₗ[F2]
            (ic X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_smul' := fun _ _ => rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (modTwoSingularGenerator_boundary s.val)
        rw [map_sum] at he
        change (ic X).d (j + 1) j
          (isg s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_smul]
        apply (modTwoSmallChains U j).smul_mem _
        change isg (s.val.comp (modTwoSimplexFace j k))
          (ULift.up 1) ∈ modTwoSmallChains U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (modTwoSimplexFace j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨modTwoSimplexFace j k z, rfl⟩
      exact hle c.property
    · rw [(ic X).shape i j hij]
      exact (modTwoSmallChains U j).zero_mem
  let C : Nat → ModuleCat.{u} F2 := fun n =>
    letI : Module F2 (modTwoSmallChains U n) := (modTwoSmallChains U n).module
    ModuleCat.of F2 (modTwoSmallChains U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module F2 (modTwoSmallChains U i) := (modTwoSmallChains U i).module
    letI : Module F2 (modTwoSmallChains U j) := (modTwoSmallChains U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (modTwoSmallChains U j)
      (((ic X).d i j).hom.domRestrict (modTwoSmallChains U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (ic X).d i j c.val = 0
    rw [(ic X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (ic X).d j k ((ic X).d i j c.val) = 0
    exact congrArg (fun f : (ic X).X i ⟶ (ic X).X k =>
      f c.val) ((ic X).d_comp_d i j k)

def modTwoSmallChainInclusion (U : I → Set X) :
    modTwoSmallChainComplex U ⟶ ic X where
  f n := by
    letI : Module F2 (modTwoSmallChains U n) := (modTwoSmallChains U n).module
    exact ModuleCat.ofHom (modTwoSmallChains U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem modTwoSmallChainInclusion_mono (U : I → Set X) :
    Mono (modTwoSmallChainInclusion U) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  exact Subtype.ext h

end Poincare.Topology

end ModTwoSmallChains

noncomputable section ModTwoChainSupport

/-!
Support of mod-two singular chains

These identities express the sum and intersection used in singular excision
in the actual free modules on continuous singular simplices.
-/


open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {I : Type v}

theorem modTwoChainCoordinates_map (f : C(X, Y)) (n : Nat)
    (c : (ic X).X n) :
    modTwoChainCoordinates Y n ((modTwoChainsFunctor.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (modTwoChainCoordinates X n c) := by
  let EX := modTwoChainCoordinates X n
  let EY := modTwoChainCoordinates Y n
  let q := (modTwoChainsFunctor.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} F2) F2 (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = isg s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (modTwoChainCoordinates_generator s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (isg s a) = isg (f.comp s) a :=
      congrArg (fun k => k a) (modTwoSingularGenerator_map s f)
    rw [hq, modTwoChainCoordinates_generator, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem modTwoSingularGenerator_mem_small (U : I → Set X) {n : Nat}
    (s : C(isp n, X)) (hs : ModTwoSmallSimplex U s)
    (a : ULift.{u} F2) : isg s a ∈ modTwoSmallChains U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} F2) := by
    apply ULift.ext
    simp
  rw [ha, map_smul]
  apply (modTwoSmallChains U n).smul_mem _
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem modTwoSmallChains_of_support (U : I → Set X) (n : Nat)
    (c : (ic X).X n)
    (hc : ∀ s ∈ (modTwoChainCoordinates X n c).support, ModTwoSmallSimplex U s) :
    c ∈ modTwoSmallChains U n := by
  rw [integral_chain_finite_representation n c]
  apply Submodule.sum_mem
  intro s hs
  exact modTwoSingularGenerator_mem_small U s (hc s hs) _

theorem modTwoSmallChains_eq_top_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : modTwoSmallChains U n = ⊤ := by
  apply top_unique
  intro c _
  apply modTwoSmallChains_of_support U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩

theorem modTwoSmallChainInclusion_isIso_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (modTwoSmallChainInclusion U) := by
  have hdeg (n : Nat) : IsIso ((modTwoSmallChainInclusion U).f n) := by
    let : Mono ((modTwoSmallChainInclusion U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((modTwoSmallChainInclusion U).f n) :=
      (ModuleCat.epi_iff_surjective _).mpr (by
        intro c
        refine ⟨⟨c, ?_⟩, rfl⟩
        rw [modTwoSmallChains_eq_top_of_univ U i hi n]
        exact Submodule.mem_top)
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

theorem modTwoSubspaceChains_range_le_small (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((modTwoSubspaceChains A).f n).hom ≤ modTwoSmallChains U n := by
  rintro _ ⟨c, rfl⟩
  apply modTwoSmallChains_of_support
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := modTwoChainCoordinates_map v n c
  change modTwoChainCoordinates X n ((modTwoSubspaceChains A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem modTwoSingularGenerator_mem_subspace (A : Set X) {n : Nat}
    (s : C(isp n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} F2) :
    isg s a ∈ LinearMap.range ((modTwoSubspaceChains A).f n).hom := by
  classical
  apply (integral_subspace_range_iff A n _).mpr
  rw [modTwoChainCoordinates_generator]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem modTwoSubspaceChains_range_preimage (A B : Set X) (n : Nat)
    (c : (ic B).X n) :
    (modTwoSubspaceChains B).f n c ∈ LinearMap.range ((modTwoSubspaceChains A).f n).hom ↔
      c ∈ LinearMap.range
        ((modTwoSubspaceChains ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(isp n, B) → C(isp n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(isp n, X) => q z) h
  rw [integral_subspace_range_iff, integral_subspace_range_iff]
  have hcoord := modTwoChainCoordinates_map v n c
  change modTwoChainCoordinates X n ((modTwoSubspaceChains B).f n c) =
    Finsupp.mapDomain g (modTwoChainCoordinates B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (modTwoChainCoordinates B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (modTwoChainCoordinates B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem modTwoSmallChains_two_eq_sup (A B : Set X) (n : Nat) :
    modTwoSmallChains (fun b : Bool => if b then A else B) n =
      LinearMap.range ((modTwoSubspaceChains A).f n).hom ⊔
        LinearMap.range ((modTwoSubspaceChains B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (modTwoSingularGenerator_mem_subspace B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (modTwoSingularGenerator_mem_subspace A s.val hb _)
  · apply sup_le
    · exact modTwoSubspaceChains_range_le_small _ A true (fun _ h => h) n
    · exact modTwoSubspaceChains_range_le_small _ B false (fun _ h => h) n

end Poincare.Topology

end ModTwoChainSupport

noncomputable section ModTwoOrderedChains

/-!
mod-two chains on ordered vertex tuples

The index counts vertices. The empty tuple supplies the auxiliary
augmentation used by the cone formula and the finite subdivision recursion.
-/


open scoped BigOperators

universe u v w

namespace Poincare.Topology

abbrev modTwoOrderedChains (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ F2

def iob (V : Type u) (k : Nat) :
    modTwoOrderedChains V (k + 1) →ₗ[F2] modTwoOrderedChains V k :=
  ∑ i : Fin (k + 1), ((-1 : F2) ^ i.val) •
    Finsupp.lmapDomain F2 F2 (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def modTwoOrderedCone {V : Type u} (k : Nat) (b : V) :
    modTwoOrderedChains V k →ₗ[F2] modTwoOrderedChains V (k + 1) :=
  Finsupp.lmapDomain F2 F2
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def modTwoOrderedMap {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    modTwoOrderedChains V k →ₗ[F2] modTwoOrderedChains W k :=
  Finsupp.lmapDomain F2 F2 (fun v : Fin k → V => f ∘ v)

theorem modTwoOrderedBoundary_single {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : F2) :
    iob V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : F2) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [iob, Finsupp.lmapDomain_apply]

theorem modTwoOrderedCone_single {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : F2) :
    modTwoOrderedCone k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [modTwoOrderedCone, Finsupp.lmapDomain_apply]

theorem modTwoOrderedMap_single {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : F2) :
    modTwoOrderedMap k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [modTwoOrderedMap, Finsupp.lmapDomain_apply]

theorem modTwoOrderedBoundary_cone_zero {V : Type u} (b : V)
    (c : modTwoOrderedChains V 0) :
    iob V 0 (modTwoOrderedCone 0 b c) = c := by
  have h : (iob V 0).comp (modTwoOrderedCone 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change iob V 0 (modTwoOrderedCone 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [modTwoOrderedCone_single, modTwoOrderedBoundary_single, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem modTwoOrderedBoundary_cone_succ {V : Type u} (k : Nat) (b : V)
    (c : modTwoOrderedChains V (k + 1)) :
    iob V (k + 1) (modTwoOrderedCone (k + 1) b c) =
      c - modTwoOrderedCone k b (iob V k c) := by
  have h : (iob V (k + 1)).comp (modTwoOrderedCone (k + 1) b) =
      LinearMap.id - (modTwoOrderedCone k b).comp (iob V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change iob V (k + 1)
        (modTwoOrderedCone (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - modTwoOrderedCone k b
        (iob V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [modTwoOrderedCone_single, modTwoOrderedBoundary_single,
      modTwoOrderedBoundary_single, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_smul, modTwoOrderedCone_single,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem modTwoOrderedBoundary_boundary {V : Type u} (k : Nat)
    (c : modTwoOrderedChains V (k + 2)) :
    iob V k (iob V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (iob V 0).comp (iob V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change iob V 0
          (iob V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            modTwoOrderedCone 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [modTwoOrderedCone_single, Fin.cons_self_tail]
        rw [hv, modTwoOrderedBoundary_cone_succ, map_sub,
          modTwoOrderedBoundary_cone_zero, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (iob V (k + 1)).comp
          (iob V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change iob V (k + 1)
          (iob V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            modTwoOrderedCone (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [modTwoOrderedCone_single, Fin.cons_self_tail]
        rw [hv, modTwoOrderedBoundary_cone_succ, map_sub,
          modTwoOrderedBoundary_cone_succ, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem modTwoOrderedMap_boundary {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : modTwoOrderedChains V (k + 1)) :
    modTwoOrderedMap k f (iob V k c) =
      iob W k (modTwoOrderedMap (k + 1) f c) := by
  have h : (modTwoOrderedMap k f).comp (iob V k) =
      (iob W k).comp (modTwoOrderedMap (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change modTwoOrderedMap k f (iob V k (Finsupp.single v a)) =
      iob W k (modTwoOrderedMap (k + 1) f (Finsupp.single v a))
    rw [modTwoOrderedBoundary_single, map_sum, modTwoOrderedMap_single,
      modTwoOrderedBoundary_single]
    simp only [map_smul, modTwoOrderedMap_single, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem modTwoOrderedMap_cone {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : modTwoOrderedChains V k) :
    modTwoOrderedMap (k + 1) f (modTwoOrderedCone k b c) =
      modTwoOrderedCone k (f b) (modTwoOrderedMap k f c) := by
  have h : (modTwoOrderedMap (k + 1) f).comp (modTwoOrderedCone k b) =
      (modTwoOrderedCone k (f b)).comp (modTwoOrderedMap k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change modTwoOrderedMap (k + 1) f (modTwoOrderedCone k b (Finsupp.single v a)) =
      modTwoOrderedCone k (f b) (modTwoOrderedMap k f (Finsupp.single v a))
    rw [modTwoOrderedCone_single, modTwoOrderedMap_single,
      modTwoOrderedMap_single, modTwoOrderedCone_single]
    apply congrArg (fun t : Fin (k + 1) → W => Finsupp.single t a)
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h c

end Poincare.Topology

end ModTwoOrderedChains

noncomputable section ModTwoOrderedSubdivision

/-!
Subdivision and prism on ordered mod-two chains

Both maps use the augmented vertex-count grading. Their recursions require
only a center of each nonempty tuple; geometric properties of the center
are explicit hypotheses of the naturality and support statements.
-/


open scoped BigOperators

universe u v

namespace Poincare.Topology

def ios {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    modTwoOrderedChains V k →ₗ[F2] modTwoOrderedChains V k :=
  Nat.rec (motive := fun k => modTwoOrderedChains V k →ₗ[F2] modTwoOrderedChains V k)
    LinearMap.id
    (fun k S => Finsupp.lsum F2 (fun v : Fin (k + 1) → V =>
      (LinearMap.id : F2 →ₗ[F2] F2).smulRight
        (modTwoOrderedCone k (b k v)
          (S (iob V k (Finsupp.single v 1)))))) k

def modTwoOrderedPrism {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    modTwoOrderedChains V k →ₗ[F2] modTwoOrderedChains V (k + 1) :=
  Nat.rec (motive := fun k =>
      modTwoOrderedChains V k →ₗ[F2] modTwoOrderedChains V (k + 1))
    0
    (fun k T => Finsupp.lsum F2 (fun v : Fin (k + 1) → V =>
      (LinearMap.id : F2 →ₗ[F2] F2).smulRight
        (modTwoOrderedCone (k + 1) (b k v)
          (Finsupp.single v 1 -
            ios b (k + 1) (Finsupp.single v 1) -
            T (iob V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem modTwoOrderedSubdivision_zero :
    ios b 0 = LinearMap.id := rfl

theorem modTwoOrderedSubdivision_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    ios b (k + 1) (Finsupp.single v 1) =
      modTwoOrderedCone k (b k v)
        (ios b k
          (iob V k (Finsupp.single v 1))) := by
  simp [ios, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem modTwoOrderedPrism_zero : modTwoOrderedPrism b 0 = 0 := rfl

theorem modTwoOrderedPrism_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    modTwoOrderedPrism b (k + 1) (Finsupp.single v 1) =
      modTwoOrderedCone (k + 1) (b k v)
        (Finsupp.single v 1 -
          ios b (k + 1) (Finsupp.single v 1) -
          modTwoOrderedPrism b k
            (iob V k (Finsupp.single v 1))) := by
  simp [modTwoOrderedPrism, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem modTwoOrderedSubdivision_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    ios b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change ios b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [modTwoOrderedSubdivision_single_succ, modTwoOrderedSubdivision_zero]
  change modTwoOrderedCone 0 (b 0 v)
    (iob V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [modTwoOrderedBoundary_single, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, modTwoOrderedCone_single, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : F2))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem modTwoOrderedPrism_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    modTwoOrderedPrism b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change modTwoOrderedPrism b 1 (Finsupp.single v 1) = 0
  rw [modTwoOrderedPrism_single_succ, modTwoOrderedSubdivision_one b hb,
    modTwoOrderedPrism_zero]
  simp

theorem modTwoOrderedSubdivision_boundary (k : Nat)
    (c : modTwoOrderedChains V (k + 1)) :
    iob V k (ios b (k + 1) c) =
      ios b k (iob V k c) := by
  induction k with
  | zero =>
      have h : (iob V 0).comp (ios b 1) =
          (ios b 0).comp (iob V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change iob V 0
          (ios b 1 (Finsupp.single v 1)) =
            ios b 0
              (iob V 0 (Finsupp.single v 1))
        rw [modTwoOrderedSubdivision_single_succ, modTwoOrderedBoundary_cone_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (iob V (k + 1)).comp
          (ios b (k + 2)) =
          (ios b (k + 1)).comp
            (iob V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change iob V (k + 1)
          (ios b (k + 2) (Finsupp.single v 1)) =
            ios b (k + 1)
              (iob V (k + 1) (Finsupp.single v 1))
        rw [modTwoOrderedSubdivision_single_succ, modTwoOrderedBoundary_cone_succ,
          ih, modTwoOrderedBoundary_boundary, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem modTwoOrderedPrism_boundary (k : Nat)
    (c : modTwoOrderedChains V (k + 1)) :
    iob V (k + 1) (modTwoOrderedPrism b (k + 1) c) +
      modTwoOrderedPrism b k (iob V k c) =
        c - ios b (k + 1) c := by
  induction k with
  | zero =>
      have h : (iob V 1).comp (modTwoOrderedPrism b 1) +
          (modTwoOrderedPrism b 0).comp (iob V 0) =
          LinearMap.id - ios b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change iob V 1
            (modTwoOrderedPrism b 1 (Finsupp.single v 1)) +
          modTwoOrderedPrism b 0 (iob V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - ios b 1 (Finsupp.single v 1)
        rw [modTwoOrderedPrism_single_succ, modTwoOrderedPrism_zero]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : iob V 0
            (Finsupp.single v 1 - ios b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, modTwoOrderedSubdivision_boundary, modTwoOrderedSubdivision_zero]
          exact sub_self _
        rw [modTwoOrderedBoundary_cone_succ, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (iob V (k + 2)).comp
          (modTwoOrderedPrism b (k + 2)) +
          (modTwoOrderedPrism b (k + 1)).comp (iob V (k + 1)) =
          LinearMap.id - ios b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change iob V (k + 2)
            (modTwoOrderedPrism b (k + 2) (Finsupp.single v 1)) +
          modTwoOrderedPrism b (k + 1)
            (iob V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - ios b (k + 2) (Finsupp.single v 1)
        have ht := ih (iob V (k + 1) (Finsupp.single v 1))
        rw [modTwoOrderedBoundary_boundary, map_zero, add_zero] at ht
        have hz : iob V (k + 1)
            (Finsupp.single v 1 - ios b (k + 2) (Finsupp.single v 1) -
              modTwoOrderedPrism b (k + 1)
                (iob V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, modTwoOrderedSubdivision_boundary, ht, sub_self]
        rw [modTwoOrderedPrism_single_succ, modTwoOrderedBoundary_cone_succ,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem modTwoOrderedSubdivision_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : modTwoOrderedChains V k) :
    modTwoOrderedMap k f (ios b k c) =
      ios bW k (modTwoOrderedMap k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (modTwoOrderedMap (k + 1) f).comp (ios b (k + 1)) =
          (ios bW (k + 1)).comp (modTwoOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change modTwoOrderedMap (k + 1) f
            (ios b (k + 1) (Finsupp.single v 1)) =
          ios bW (k + 1)
            (modTwoOrderedMap (k + 1) f (Finsupp.single v 1))
        rw [modTwoOrderedSubdivision_single_succ, modTwoOrderedMap_cone, ih,
          modTwoOrderedMap_boundary, modTwoOrderedMap_single,
          modTwoOrderedSubdivision_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem modTwoOrderedPrism_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : modTwoOrderedChains V k) :
    modTwoOrderedMap (k + 1) f (modTwoOrderedPrism b k c) =
      modTwoOrderedPrism bW k (modTwoOrderedMap k f c) := by
  induction k with
  | zero => simp only [modTwoOrderedPrism_zero, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (modTwoOrderedMap (k + 2) f).comp (modTwoOrderedPrism b (k + 1)) =
          (modTwoOrderedPrism bW (k + 1)).comp (modTwoOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change modTwoOrderedMap (k + 2) f
            (modTwoOrderedPrism b (k + 1) (Finsupp.single v 1)) =
          modTwoOrderedPrism bW (k + 1)
            (modTwoOrderedMap (k + 1) f (Finsupp.single v 1))
        rw [modTwoOrderedPrism_single_succ, modTwoOrderedMap_cone,
          (modTwoOrderedMap (k + 1) f).map_sub,
          (modTwoOrderedMap (k + 1) f).map_sub,
          modTwoOrderedMap_single, modTwoOrderedSubdivision_map b bW f hb,
          ih, modTwoOrderedMap_boundary, modTwoOrderedMap_single,
          modTwoOrderedPrism_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem modTwoOrderedSubdivision_support (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : modTwoOrderedChains V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (ios b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (iob V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [modTwoOrderedBoundary_single] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • modTwoOrderedCone k (b k v)
        (ios b k
          (iob V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (ios b k
          (iob V k (Finsupp.single v 1)))).support at hwcone
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hwcone)
      have htA : Set.range t ⊆ A :=
        ih _ (hfaces v (hc v hvc)) t ht
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hA k v (hc v hvc)
      · exact htA ⟨i, rfl⟩

end Poincare.Topology

end ModTwoOrderedSubdivision

noncomputable section ModTwoSimplexSubdivisionGeometry

/-!
Geometry of mod-two simplex subdivision

The mean and affine maps use the ambient real coordinates of the actual
standard simplex. The mesh estimates concern every supported ordered tuple,
including repeated vertices and zero-dimensional simplices.
-/


open scoped BigOperators

namespace Poincare.Topology

def modTwoSimplexVertices (n : Nat) : Fin (n + 1) → isp n :=
  fun i => stdSimplex.vertex (S := Real) i

def isb (d n : Nat)
    (v : Fin (n + 1) → isp d) : isp d := by
  refine ⟨((n + 1 : Real)⁻¹) • ∑ i, (v i).val, ?_⟩
  rw [Finset.smul_sum]
  apply (convex_stdSimplex Real (Fin (d + 1))).sum_mem
  · intro i _
    positivity
  · have hn : (n + 1 : Real) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ hn
  · intro i _
    exact (v i).property

def modTwoSimplexAffine {d n : Nat}
    (v : Fin (n + 1) → isp d) :
    C(isp n, isp d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem modTwoSimplexBarycenter_val (d n : Nat)
    (v : Fin (n + 1) → isp d) :
    (isb d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem modTwoSimplexBarycenter_one (d : Nat) (v : Fin 1 → isp d) :
    isb d 0 v = v 0 := by
  apply Subtype.ext
  simp [modTwoSimplexBarycenter_val]

theorem modTwoSimplexAffine_apply {d n : Nat}
    (v : Fin (n + 1) → isp d) (x : isp n) :
    (modTwoSimplexAffine v x).val = ∑ i, x.val i • (v i).val := rfl

theorem modTwoSimplexAffine_vertex {d n : Nat}
    (v : Fin (n + 1) → isp d) (i : Fin (n + 1)) :
    modTwoSimplexAffine v (modTwoSimplexVertices n i) = v i := by
  apply Subtype.ext
  funext j
  simp [modTwoSimplexAffine, modTwoSimplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem modTwoSimplexAffine_vertices (n : Nat) :
    modTwoSimplexAffine (modTwoSimplexVertices n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [modTwoSimplexAffine, modTwoSimplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem modTwoSimplexAffine_comp {d n k : Nat}
    (v : Fin (n + 1) → isp d)
    (w : Fin (k + 1) → isp n) :
    (modTwoSimplexAffine v).comp (modTwoSimplexAffine w) =
      modTwoSimplexAffine (fun i => modTwoSimplexAffine v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, modTwoSimplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem modTwoSimplexAffine_barycenter {d n k : Nat}
    (v : Fin (n + 1) → isp d)
    (w : Fin (k + 1) → isp n) :
    modTwoSimplexAffine v (isb n k w) =
      isb d k (fun i => modTwoSimplexAffine v (w i)) := by
  apply Subtype.ext
  simp only [modTwoSimplexAffine_apply, modTwoSimplexBarycenter_val]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem modTwoSimplexAffine_face {d n : Nat}
    (v : Fin (n + 2) → isp d) (i : Fin (n + 2)) :
    (modTwoSimplexAffine v).comp (modTwoSimplexFace n i) =
      modTwoSimplexAffine (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, modTwoSimplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ k : Fin (n + 2),
      FunOnFinite.linearMap Real Real i.succAbove x.val k * (v k).val j) =
    ∑ k : Fin (n + 1), x.val k * (v (i.succAbove k)).val j
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul,
    Finset.sum_filter, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

theorem modTwoSimplexBarycenter_dist_le {d n : Nat}
    (v : Fin (n + 1) → isp d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : isp d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (isb d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (isb d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [modTwoSimplexBarycenter_val]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (isb d n v).val (v j).val ≤
        (n : Real) / (n + 1) * D := by
    have hsum : ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤ (n : Real) * D := by
      rw [Fin.sum_univ_succAbove (fun i => (v i).val - (v j).val) j]
      simp only [sub_self, zero_add]
      calc
        ‖∑ i : Fin n, ((v (j.succAbove i)).val - (v j).val)‖ ≤
            ∑ i : Fin n, ‖(v (j.succAbove i)).val - (v j).val‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum (fun i _ => by
          simpa only [Subtype.dist_eq, dist_eq_norm] using hv (j.succAbove i) j)
        _ = (n : Real) * D := by simp
    rw [dist_eq_norm, hmean, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      (n + 1 : Real)⁻¹ * ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤
          (n + 1 : Real)⁻¹ * ((n : Real) * D) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (n : Real) / (n + 1) * D := by rw [div_eq_mul_inv]; ring
  have hball : convexHull Real (Set.range (fun i => (v i).val)) ⊆
      Metric.closedBall (isb d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (isb d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem modTwoSimplexAffine_dist_le {d n : Nat}
    (v : Fin (n + 1) → isp d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : isp n) : dist (modTwoSimplexAffine v x)
      (modTwoSimplexAffine v y) ≤ D := by
  have _ := hD
  have hmem (z : isp n) :
      (modTwoSimplexAffine v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [modTwoSimplexAffine_apply]
    apply (convex_convexHull Real _).sum_mem
    · intro i _
      exact z.property.1 i
    · exact z.property.2
    · intro i _
      exact subset_convexHull Real _ ⟨i, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ :=
    convexHull_exists_dist_ge2 (hmem x) (hmem y)
  exact h.trans (hv i j)

theorem modTwoSimplexSubdivision_mesh {d n : Nat}
    (v : Fin (n + 1) → isp d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → isp d)
    (hw : w ∈ (ios (isb d)
      (n + 1) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ (n : Real) / (n + 1) * D := by
  classical
  induction n generalizing D with
  | zero =>
      intro i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst i
      subst j
      simp
  | succ n ih =>
      rw [modTwoOrderedSubdivision_single_succ] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → isp d =>
          Fin.cons (α := fun _ : Fin (n + 2) => isp d)
            (isb d (n + 1) v) t)
        (ios (isb d) (n + 1)
          (iob (isp d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [modTwoOrderedBoundary_single, map_sum] at ht
      simp only [map_smul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (isp d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → isp d)
          (hu : Set.range u ⊆ A) : isb d m u ∈ A := by
        change (isb d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [modTwoSimplexBarycenter_val, Finset.smul_sum]
        apply (convex_convexHull Real _).sum_mem
        · intro i _
          positivity
        · have hm : (m + 1 : Real) ≠ 0 := by positivity
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          exact mul_inv_cancel₀ hm
        · intro i _
          exact hu ⟨i, rfl⟩
      have hunit : ∀ u ∈ (Finsupp.single (v ∘ a.succAbove) (1 : F2)).support,
          Set.range u ⊆ A := by
        intro u hu
        have he : u = v ∘ a.succAbove := ((Finsupp.mem_support_single _ _ _).mp hu).1
        subst u
        rintro _ ⟨j, rfl⟩
        exact subset_convexHull Real _ ⟨a.succAbove j, rfl⟩
      have htA : Set.range t ⊆ A :=
        modTwoOrderedSubdivision_support (isb d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (isb d (n + 1) v) (t j) ≤
            ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) * D :=
        modTwoSimplexBarycenter_dist_le v D hD hv (t j) (htA ⟨j, rfl⟩)
      have hfactor : (n : Real) / (n + 1) ≤
          ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      have hR : 0 ≤ ((n + 1 : Nat) : Real) /
          (((n + 1 : Nat) : Real) + 1) * D := by positivity
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [dist_self] using hR
        · exact hcenter j
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [Fin.cons_succ, Fin.cons_zero, dist_comm] using hcenter i
        · exact (htail i j).trans (mul_le_mul_of_nonneg_right hfactor hD)

theorem modTwoSimplexSubdivision_iterate_mesh {d n : Nat}
    (r : Nat) (v : Fin (n + 1) → isp d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → isp d)
    (hw : w ∈ (((ios (isb d)
      (n + 1)) ^ r) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ ((n : Real) / (n + 1)) ^ r * D := by
  classical
  induction r generalizing w with
  | zero =>
      simp only [pow_zero, Module.End.one_apply, Finsupp.mem_support_single] at hw
      obtain ⟨rfl, _⟩ := hw
      simpa only [pow_zero, one_mul] using hv
  | succ r ih =>
      rw [pow_succ', Module.End.mul_apply] at hw
      let c := ((ios (isb d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • modTwoOrderedCone n
        (isb d n u)
        (ios (isb d) n
          (iob (isp d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (ios (isb d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [modTwoOrderedSubdivision_single_succ]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := modTwoSimplexSubdivision_mesh u
        (((n : Real) / (n + 1)) ^ r * D) (by positivity) huD w hwu'
      simpa only [pow_succ', mul_assoc] using hbound

end Poincare.Topology

end ModTwoSimplexSubdivisionGeometry

noncomputable section ModTwoTupleRealization

/-!
Realization of ordered tuples in actual mod-two singular chains

Each tuple realizes as its affine singular simplex. Mod-two linear
extension preserves boundaries, affine changes of model and small support.
-/


open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

def modTwoTupleRealization (d n : Nat) (s : C(isp d, X)) :
    modTwoOrderedChains (isp d) (n + 1) →ₗ[F2]
      (ic X).X n :=
  letI : MulAction F2 ((ic X).X n) :=
    ((ic X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (ic X).X n) F2
    (fun v : Fin (n + 1) → isp d =>
      (LinearMap.id : F2 →ₗ[F2] F2).smulRight (M := (ic X).X n)
        (isg (s.comp (modTwoSimplexAffine v)) (ULift.up 1)))

theorem modTwoTupleRealization_single (d n : Nat)
    (s : C(isp d, X))
    (v : Fin (n + 1) → isp d) (a : F2) :
    modTwoTupleRealization d n s (Finsupp.single v a) =
      a • isg (s.comp (modTwoSimplexAffine v)) (ULift.up 1) := by
  simp only [modTwoTupleRealization, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]


theorem modTwoTupleRealization_boundary (d n : Nat)
    (s : C(isp d, X))
    (c : modTwoOrderedChains (isp d) (n + 2)) :
    (ic X).d (n + 1) n (modTwoTupleRealization d (n + 1) s c) =
      modTwoTupleRealization d n s
        (iob (isp d) (n + 1) c) := by
  have h : ((ic X).d (n + 1) n).hom.comp
        (modTwoTupleRealization d (n + 1) s) =
      (modTwoTupleRealization d n s).comp
        (iob (isp d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (ic X).d (n + 1) n
        (modTwoTupleRealization d (n + 1) s (Finsupp.single v 1)) =
      modTwoTupleRealization d n s
        (iob (isp d) (n + 1) (Finsupp.single v 1))
    rw [modTwoTupleRealization_single, one_smul,
      modTwoOrderedBoundary_single, map_sum]
    simp only [map_smul, modTwoTupleRealization_single, one_smul]
    let ev : (modTwoCoefficient.{u} ⟶ (ic X).X n) →ₗ[F2]
        (ic X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_smul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (modTwoSingularGenerator_boundary (s.comp (modTwoSimplexAffine v)))
    rw [map_sum] at hg
    change (ic X).d (n + 1) n
      (isg (s.comp (modTwoSimplexAffine v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    apply congrArg (fun x : (ic X).X n => ((-1 : F2) ^ i.val) • x)
    change isg
        (s.comp ((modTwoSimplexAffine v).comp (modTwoSimplexFace n i)))
          (ULift.up 1) =
      isg (s.comp (modTwoSimplexAffine (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [modTwoSimplexAffine_face]
  exact LinearMap.congr_fun h c

theorem modTwoTupleRealization_affine {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → isp e) (s : C(isp e, X))
    (c : modTwoOrderedChains (isp d) (n + 1)) :
    modTwoTupleRealization d n (s.comp (modTwoSimplexAffine v)) c =
      modTwoTupleRealization e n s
        (modTwoOrderedMap (n + 1) (modTwoSimplexAffine v) c) := by
  have h : modTwoTupleRealization d n (s.comp (modTwoSimplexAffine v)) =
      (modTwoTupleRealization e n s).comp
        (modTwoOrderedMap (n + 1) (modTwoSimplexAffine v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change modTwoTupleRealization d n (s.comp (modTwoSimplexAffine v))
        (Finsupp.single w a) =
      modTwoTupleRealization e n s
        (modTwoOrderedMap (n + 1) (modTwoSimplexAffine v) (Finsupp.single w a))
    rw [modTwoOrderedMap_single, modTwoTupleRealization_single,
      modTwoTupleRealization_single]
    apply congrArg (fun x : (ic X).X n => a • x)
    change isg
        (s.comp ((modTwoSimplexAffine v).comp (modTwoSimplexAffine w)))
          (ULift.up 1) =
      isg
        (s.comp (modTwoSimplexAffine ((modTwoSimplexAffine v) ∘ w))) (ULift.up 1)
    rw [modTwoSimplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem modTwoTupleRealization_small (U : I → Set X) (d n : Nat)
    (s : C(isp d, X)) (hs : ModTwoSmallSimplex U s)
    (c : modTwoOrderedChains (isp d) (n + 1)) :
    modTwoTupleRealization d n s c ∈ modTwoSmallChains U n := by
  classical
  have hgen (v : Fin (n + 1) → isp d) (a : F2) :
      modTwoTupleRealization d n s (Finsupp.single v a) ∈
        modTwoSmallChains U n := by
    rw [modTwoTupleRealization_single]
    apply (modTwoSmallChains U n).smul_mem _
    apply Submodule.subset_span
    refine ⟨⟨s.comp (modTwoSimplexAffine v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨modTwoSimplexAffine v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change modTwoTupleRealization d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ modTwoSmallChains U n
  rw [map_sum]
  apply Submodule.sum_mem
  intro v _
  exact hgen v (c v)

end Poincare.Topology

end ModTwoTupleRealization

noncomputable section ModTwoSubdivision

/-!
Barycentric subdivision of actual mod-two singular chains

The signed ordered operators are realized on each singular simplex.
Their prism, support bounds and geometric mesh control the actual iterates.
-/


open CategoryTheory
open scoped BigOperators Simplicial

universe u v

namespace Poincare.Topology

def modTwoBarycentricSubdivision (X : Type u) [TopologicalSpace X] :
    ic X ⟶ ic X := by
  classical
  let R (n : Nat) (s : C(isp n, X)) :=
    modTwoTupleRealization n n s
      (ios (isb n) (n + 1)
        (Finsupp.single (modTwoSimplexVertices n) 1))
  let F (n : Nat) : (ic X).X n ⟶ (ic X).X n :=
    letI : MulAction F2 ((ic X).X n) :=
      ((ic X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (ic X).X n) F2
        (fun s : C(isp n, X) =>
          (ULift.moduleEquiv : ULift.{u} F2 ≃ₗ[F2] F2).toLinearMap.smulRight
            (M := (ic X).X n) (R n s))).comp
        (modTwoChainCoordinates X n).toLinearMap)
  have hF (n : Nat) (s : C(isp n, X)) (a : ULift.{u} F2) :
      F n (isg s a) = a.down • R n s := by
    let : MulAction F2 ((ic X).X n) :=
      ((ic X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (ic X).X n) F2
      (fun t : C(isp n, X) =>
        (ULift.moduleEquiv : ULift.{u} F2 ≃ₗ[F2] F2).toLinearMap.smulRight
          (M := (ic X).X n) (R n t)))
      (modTwoChainCoordinates X n (isg s a)) = _
    rw [modTwoChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    rfl
  have hface (n : Nat) (s : C(isp (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (modTwoSimplexFace n i)) =
        modTwoTupleRealization (n + 1) n s
          (ios (isb (n + 1)) (n + 1)
            (Finsupp.single (modTwoSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := modTwoSimplexVertices (n + 1) ∘ i.succAbove
    have hw : modTwoSimplexAffine w = modTwoSimplexFace n i := by
      simpa only [w, modTwoSimplexAffine_vertices, ContinuousMap.id_comp] using
        (modTwoSimplexAffine_face (modTwoSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → isp n) :
        modTwoSimplexAffine w (isb n k v) =
          isb (n + 1) k (modTwoSimplexAffine w ∘ v) :=
      modTwoSimplexAffine_barycenter w v
    have hvertex : modTwoSimplexAffine w ∘ modTwoSimplexVertices n = w := by
      funext j
      exact modTwoSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, modTwoTupleRealization_affine,
      modTwoOrderedSubdivision_map (isb n)
        (isb (n + 1)) (modTwoSimplexAffine w) hb,
      modTwoOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(isp (n + 1), X)) :
      (ic X).d (n + 1) n
          (F (n + 1) (isg s (ULift.up 1))) =
        F n ((ic X).d (n + 1) n
          (isg s (ULift.up 1))) := by
    let ev : (modTwoCoefficient.{u} ⟶ (ic X).X n) →ₗ[F2]
        (ic X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_smul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (modTwoSingularGenerator_boundary s)
    rw [map_sum] at hd
    change (ic X).d (n + 1) n
      (isg s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [modTwoTupleRealization_boundary, modTwoOrderedSubdivision_boundary,
      modTwoOrderedBoundary_single, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul]
    have hFi : F n (ev (isg (s.comp (modTwoSimplexFace n i)))) =
        R n (s.comp (modTwoSimplexFace n i)) := by
      change F n (isg (s.comp (modTwoSimplexFace n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_smul F2 _)
    exact congrArg (fun c : (ic X).X n => ((-1 : F2) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (isg s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (ic X).d (j + 1) j))))) =
    (CategoryStruct.comp (isg s ) ( ((CategoryStruct.comp ((ic X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} F2) := by
    apply ULift.ext
    simp
  change (ic X).d (j + 1) j (F (j + 1) (isg s a)) =
    F j ((ic X).d (j + 1) j (isg s a))
  rw [ha]
  simp only [map_smul]
  exact congrArg (fun c : (ic X).X j => a.down • c) (hunit j s)

def modTwoSubdivisionPrism (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (ic X)) (modTwoBarycentricSubdivision X) := by
  classical
  let R (n : Nat) (s : C(isp n, X)) :=
    modTwoTupleRealization n (n + 1) s
      (modTwoOrderedPrism (isb n) (n + 1)
        (Finsupp.single (modTwoSimplexVertices n) 1))
  let T (n : Nat) : (ic X).X n ⟶ (ic X).X (n + 1) :=
    letI : MulAction F2 ((ic X).X (n + 1)) :=
      ((ic X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (ic X).X (n + 1)) F2
        (fun s : C(isp n, X) =>
          (ULift.moduleEquiv : ULift.{u} F2 ≃ₗ[F2] F2).toLinearMap.smulRight
            (M := (ic X).X (n + 1)) (R n s))).comp
        (modTwoChainCoordinates X n).toLinearMap)
  let P (i j : Nat) : (ic X).X i ⟶ (ic X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (ic X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(isp n, X)) (a : ULift.{u} F2) :
      T n (isg s a) = a.down • R n s := by
    let : MulAction F2 ((ic X).X (n + 1)) :=
      ((ic X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (ic X).X (n + 1)) F2
      (fun t : C(isp n, X) =>
        (ULift.moduleEquiv : ULift.{u} F2 ≃ₗ[F2] F2).toLinearMap.smulRight
          (M := (ic X).X (n + 1)) (R n t)))
      (modTwoChainCoordinates X n (isg s a)) = _
    rw [modTwoChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    rfl
  have hS (n : Nat) (s : C(isp n, X)) :
      (modTwoBarycentricSubdivision X).f n (isg s (ULift.up 1)) =
        modTwoTupleRealization n n s
          (ios (isb n) (n + 1)
            (Finsupp.single (modTwoSimplexVertices n) 1)) := by
    let Q (t : C(isp n, X)) :=
      modTwoTupleRealization n n t
        (ios (isb n) (n + 1)
          (Finsupp.single (modTwoSimplexVertices n) 1))
    let : MulAction F2 ((ic X).X n) :=
      ((ic X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (ic X).X n) F2
      (fun t : C(isp n, X) =>
        (ULift.moduleEquiv : ULift.{u} F2 ≃ₗ[F2] F2).toLinearMap.smulRight
          (M := (ic X).X n) (Q t)))
      (modTwoChainCoordinates X n (isg s (ULift.up 1))) = Q s
    rw [modTwoChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact one_smul F2 _
  have hface (n : Nat) (s : C(isp (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (modTwoSimplexFace n i)) =
        modTwoTupleRealization (n + 1) (n + 1) s
          (modTwoOrderedPrism (isb (n + 1)) (n + 1)
            (Finsupp.single (modTwoSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := modTwoSimplexVertices (n + 1) ∘ i.succAbove
    have hw : modTwoSimplexAffine w = modTwoSimplexFace n i := by
      simpa only [w, modTwoSimplexAffine_vertices, ContinuousMap.id_comp] using
        (modTwoSimplexAffine_face (modTwoSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → isp n) :
        modTwoSimplexAffine w (isb n k v) =
          isb (n + 1) k (modTwoSimplexAffine w ∘ v) :=
      modTwoSimplexAffine_barycenter w v
    have hvertex : modTwoSimplexAffine w ∘ modTwoSimplexVertices n = w := by
      funext j
      exact modTwoSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, modTwoTupleRealization_affine,
      modTwoOrderedPrism_map (isb n)
        (isb (n + 1)) (modTwoSimplexAffine w) hb,
      modTwoOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(isp n, X)) :
      isg s (ULift.up 1) =
        (dNext n P + prevD n P + (modTwoBarycentricSubdivision X).f n)
          (isg s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (isg s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [modTwoOrderedPrism_one _ (modTwoSimplexBarycenter_one 0),
            LinearMap.zero_apply, map_zero]
          exact one_smul F2 _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change isg s (ULift.up 1) =
          0 + (ic X).d 1 0 (T 0 (isg s (ULift.up 1))) +
            (modTwoBarycentricSubdivision X).f 0 (isg s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [modTwoOrderedSubdivision_one _ (modTwoSimplexBarycenter_one 0)]
        simp only [LinearMap.id_apply, modTwoTupleRealization_single,
          one_smul, modTwoSimplexAffine_vertices, ContinuousMap.comp_id]
    | succ n =>
        let ev : (modTwoCoefficient.{u} ⟶ (ic X).X n) →ₗ[F2]
            (ic X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_smul' := fun _ _ => rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (modTwoSingularGenerator_boundary s)
        rw [map_sum] at hd
        change (ic X).d (n + 1) n
          (isg s (ULift.up 1)) = _ at hd
        have htd : T n ((ic X).d (n + 1) n
            (isg s (ULift.up 1))) =
          modTwoTupleRealization (n + 1) (n + 1) s
            (modTwoOrderedPrism (isb (n + 1)) (n + 1)
              (iob (isp (n + 1)) (n + 1)
                (Finsupp.single (modTwoSimplexVertices (n + 1)) 1))) := by
          rw [hd, map_sum, modTwoOrderedBoundary_single, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_smul]
          have hTi : T n (ev (isg (s.comp (modTwoSimplexFace n i)))) =
              R n (s.comp (modTwoSimplexFace n i)) := by
            change T n
              (isg (s.comp (modTwoSimplexFace n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_smul F2 _)
          exact congrArg (fun c : (ic X).X (n + 1) =>
            ((-1 : F2) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (modTwoTupleRealization (n + 1) (n + 1) s)
          (modTwoOrderedPrism_boundary (isb (n + 1))
            (n + 1) (Finsupp.single (modTwoSimplexVertices (n + 1)) 1))
        rw [map_add, map_sub, modTwoTupleRealization_single, one_smul,
          modTwoSimplexAffine_vertices, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change isg s (ULift.up 1) =
          T n ((ic X).d (n + 1) n (isg s (ULift.up 1))) +
            (ic X).d (n + 2) (n + 1)
              (T (n + 1) (isg s (ULift.up 1))) +
            (modTwoBarycentricSubdivision X).f (n + 1)
              (isg s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [modTwoTupleRealization_boundary]
        calc
          _ = _ := sub_eq_iff_eq_add.mp hpr.symm
          _ = _ := by abel
  refine { hom := P, zero := ?_, comm := ?_ }
  · intro i j hij
    exact dif_neg hij
  · intro n
    apply SSet.chainComplex_hom_ext
    intro x
    obtain ⟨s, rfl⟩ :=
      ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm.surjective x
    change (CategoryStruct.comp (isg s ) ( 𝟙 ((ic X).X n))) =
      (CategoryStruct.comp (isg s ) (
        (dNext n P + prevD n P + (modTwoBarycentricSubdivision X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} F2) := by
      apply ULift.ext
      simp
    change isg s a =
      (dNext n P + prevD n P + (modTwoBarycentricSubdivision X).f n)
        (isg s a)
    rw [ha]
    simp only [map_smul]
    exact congrArg (fun c : (ic X).X n => a.down • c) (hunit n s)

def modTwoSubdivisionIterate (X : Type u) [TopologicalSpace X] (k : Nat) :
    ic X ⟶ ic X :=
  let S : CategoryTheory.End (ic X) :=
    CategoryTheory.End.of (modTwoBarycentricSubdivision X)
  CategoryTheory.End.asHom (S ^ k)

def modTwoIteratedSubdivisionPrism (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (ic X)) (modTwoSubdivisionIterate X k) := by
  classical
  let S : CategoryTheory.End (ic X) :=
    CategoryTheory.End.of (modTwoBarycentricSubdivision X)
  let T := modTwoSubdivisionPrism X
  let P (k i j : Nat) :=
    ∑ r ∈ Finset.range k, (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( T.hom i j))
  have hstep (r i : Nat) :
      (CategoryTheory.End.asHom (S ^ r)).f i =
        dNext i (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) +
        prevD i (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) +
        (CategoryTheory.End.asHom (S ^ (r + 1))).f i := by
    have h := (T.compLeft (CategoryTheory.End.asHom (S ^ r))).comm i
    dsimp only [Homotopy.compLeft] at h
    simpa only [Category.comp_id, pow_succ',
      CategoryTheory.End.mul_def, S, CategoryTheory.End.of, CategoryTheory.End.asHom] using h
  have hc (r i : Nat) : 𝟙 ((ic X).X i) =
      dNext i (P r) + prevD i (P r) + (CategoryTheory.End.asHom (S ^ r)).f i := by
    induction r with
    | zero =>
        have hP : P 0 = 0 := by
          funext a b
          exact Finset.sum_range_zero _
        rw [hP, map_zero, map_zero, zero_add, zero_add]
        rfl
    | succ r ih =>
        have hP : P (r + 1) = P r +
            (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) := by
          funext a b
          exact Finset.sum_range_succ _ r
        rw [hP, map_add, map_add]
        calc
          _ = _ := ih
          _ = _ := by rw [hstep r i]; abel
  refine { hom := P k, zero := ?_, comm := hc k }
  intro i j hij
  dsimp only [P]
  apply Finset.sum_eq_zero
  intro r _
  rw [T.zero i j hij, CategoryTheory.Limits.comp_zero]

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

theorem modTwoSubdivision_small (U : I → Set X) (n : Nat)
    (c : (ic X).X n) (hc : c ∈ modTwoSmallChains U n) :
    (modTwoBarycentricSubdivision X).f n c ∈ modTwoSmallChains U n := by
  have hle : modTwoSmallChains U n ≤
      (modTwoSmallChains U n).comap ((modTwoBarycentricSubdivision X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (modTwoBarycentricSubdivision X).f n
      (isg s.val (ULift.up 1)) ∈ modTwoSmallChains U n
    have hS : (modTwoBarycentricSubdivision X).f n
        (isg s.val (ULift.up 1)) =
      modTwoTupleRealization n n s.val
        (ios (isb n) (n + 1)
          (Finsupp.single (modTwoSimplexVertices n) 1)) := by
      let Q (t : C(isp n, X)) :=
        modTwoTupleRealization n n t
          (ios (isb n) (n + 1)
            (Finsupp.single (modTwoSimplexVertices n) 1))
      let : MulAction F2 ((ic X).X n) :=
        ((ic X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (ic X).X n) F2
        (fun t : C(isp n, X) =>
          (ULift.moduleEquiv : ULift.{u} F2 ≃ₗ[F2] F2).toLinearMap.smulRight
            (M := (ic X).X n) (Q t)))
        (modTwoChainCoordinates X n (isg s.val (ULift.up 1))) = Q s.val
      rw [modTwoChainCoordinates_generator, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact one_smul F2 _
    rw [hS]
    exact modTwoTupleRealization_small U n n s.val s.property _
  exact hle hc

theorem modTwoIteratedSubdivisionPrism_small (U : I → Set X) (k i j : Nat)
    (c : (ic X).X i) (hc : c ∈ modTwoSmallChains U i) :
    (modTwoIteratedSubdivisionPrism X k).hom i j c ∈ modTwoSmallChains U j := by
  let S : CategoryTheory.End (ic X) :=
    CategoryTheory.End.of (modTwoBarycentricSubdivision X)
  have hpow (r n : Nat) (c : (ic X).X n)
      (hc : c ∈ modTwoSmallChains U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ modTwoSmallChains U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact modTwoSubdivision_small U n _ ih
  have hT (a b : Nat) (c : (ic X).X a)
      (hc : c ∈ modTwoSmallChains U a) :
      (modTwoSubdivisionPrism X).hom a b c ∈ modTwoSmallChains U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : modTwoSmallChains U a ≤ (modTwoSmallChains U (a + 1)).comap
          ((modTwoSubdivisionPrism X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (modTwoSubdivisionPrism X).hom a (a + 1)
          (isg s.val (ULift.up 1)) ∈ modTwoSmallChains U (a + 1)
        have hgen : (modTwoSubdivisionPrism X).hom a (a + 1)
            (isg s.val (ULift.up 1)) =
          modTwoTupleRealization a (a + 1) s.val
            (modTwoOrderedPrism (isb a) (a + 1)
              (Finsupp.single (modTwoSimplexVertices a) 1)) := by
          let Q (t : C(isp a, X)) :=
            modTwoTupleRealization a (a + 1) t
              (modTwoOrderedPrism (isb a) (a + 1)
                (Finsupp.single (modTwoSimplexVertices a) 1))
          let : MulAction F2 ((ic X).X (a + 1)) :=
            ((ic X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [modTwoSubdivisionPrism, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (ic X).X (a + 1)) F2
            (fun t : C(isp a, X) =>
              (ULift.moduleEquiv : ULift.{u} F2 ≃ₗ[F2] F2).toLinearMap.smulRight
                (M := (ic X).X (a + 1)) (Q t)))
            (modTwoChainCoordinates X a (isg s.val (ULift.up 1))) = Q s.val
          rw [modTwoChainCoordinates_generator, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact one_smul F2 _
        rw [hgen]
        exact modTwoTupleRealization_small U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(modTwoSubdivisionPrism X).zero a b hab]
      exact (modTwoSmallChains U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (modTwoSubdivisionPrism X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem integral_subdivision_eventually_small (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (ic X).X n) :
    ∃ k : Nat, (modTwoSubdivisionIterate X k).f n c ∈ modTwoSmallChains U n := by
  let S : CategoryTheory.End (ic X) :=
    CategoryTheory.End.of (modTwoBarycentricSubdivision X)
  have hS (m : Nat) (s : C(isp m, X)) :
      (modTwoBarycentricSubdivision X).f m (isg s (ULift.up 1)) =
        modTwoTupleRealization m m s
          (ios (isb m) (m + 1)
            (Finsupp.single (modTwoSimplexVertices m) 1)) := by
    let Q (t : C(isp m, X)) :=
      modTwoTupleRealization m m t
        (ios (isb m) (m + 1)
          (Finsupp.single (modTwoSimplexVertices m) 1))
    let : MulAction F2 ((ic X).X m) :=
      ((ic X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (ic X).X m) F2
      (fun t : C(isp m, X) =>
        (ULift.moduleEquiv : ULift.{u} F2 ≃ₗ[F2] F2).toLinearMap.smulRight
          (M := (ic X).X m) (Q t)))
      (modTwoChainCoordinates X m (isg s (ULift.up 1))) = Q s
    rw [modTwoChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact one_smul F2 _
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(isp d, X))
      (b : modTwoOrderedChains (isp d) (m + 1)) :
      (modTwoBarycentricSubdivision X).f m (modTwoTupleRealization d m s b) =
        modTwoTupleRealization d m s
          (ios (isb d) (m + 1) b) := by
    have he : ((modTwoBarycentricSubdivision X).f m).hom.comp
          (modTwoTupleRealization d m s) =
        (modTwoTupleRealization d m s).comp
          (ios (isb d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (modTwoBarycentricSubdivision X).f m
          (modTwoTupleRealization d m s (Finsupp.single w 1)) =
        modTwoTupleRealization d m s
          (ios (isb d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → isp m) :
          modTwoSimplexAffine w (isb m k v) =
            isb d k (modTwoSimplexAffine w ∘ v) :=
        modTwoSimplexAffine_barycenter w v
      have hvertex : modTwoSimplexAffine w ∘ modTwoSimplexVertices m = w := by
        funext i
        exact modTwoSimplexAffine_vertex w i
      rw [modTwoTupleRealization_single, one_smul, hS,
        modTwoTupleRealization_affine,
        modTwoOrderedSubdivision_map (isb m)
          (isb d) (modTwoSimplexAffine w) hb,
        modTwoOrderedMap_single, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(isp d, X))
      (b : modTwoOrderedChains (isp d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (modTwoTupleRealization d m s b) =
        modTwoTupleRealization d m s
          ((ios (isb d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (modTwoBarycentricSubdivision X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (modTwoTupleRealization d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (ic X).X m)
      (hb : b ∈ modTwoSmallChains U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ modTwoSmallChains U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact modTwoSubdivision_small U m _ ih
  have hgen (s : C(isp n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (isg s (ULift.up 1)) ∈ modTwoSmallChains U n := by
    cases n with
    | zero =>
        have hx : s (modTwoSimplexVertices 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : ModTwoSmallSimplex U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (modTwoSimplexVertices 0 0)] using hi
        refine ⟨0, ?_⟩
        change isg s (ULift.up 1) ∈ modTwoSmallChains U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (isp (m + 1)) := fun i => s ⁻¹' U i
        have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage s.continuous
        have hVc : Set.univ ⊆ ⋃ i, V i := by
          intro z _
          have hz : s z ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
          exact Set.mem_iUnion.mpr ⟨i, hi⟩
        obtain ⟨δ, hδ, hball⟩ :=
          lebesgue_number_lemma_of_metric (s := Set.univ) isCompact_univ hV hVc
        let q : Real := ((m + 1 : Nat) : Real) / (((m + 1 : Nat) : Real) + 1)
        have hq0 : 0 ≤ q := by dsimp only [q]; positivity
        have hq1 : q < 1 := by
          dsimp only [q]
          rw [div_lt_one (by positivity)]
          exact lt_add_one _
        have hlim : ∀ᶠ r in Filter.atTop, q ^ r < δ :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).eventually (gt_mem_nhds hδ)
        obtain ⟨r, hr⟩ := hlim.exists
        let b := (ios (isb (m + 1))
          (m + 2) ^ r) (Finsupp.single (modTwoSimplexVertices (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (modTwoSimplexVertices (m + 1) i)
              (modTwoSimplexVertices (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (modTwoSimplexVertices (m + 1) i).property
            (modTwoSimplexVertices (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → isp (m + 1)) (hw : w ∈ b.support) :
            ModTwoSmallSimplex U (s.comp (modTwoSimplexAffine w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              modTwoSimplexSubdivision_iterate_mesh r (modTwoSimplexVertices (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (modTwoSimplexAffine w z) (w 0) < δ
          have hd := modTwoSimplexAffine_dist_le w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (modTwoSimplexVertices (m + 1) 0)
          rw [modTwoSimplexAffine_vertex] at hd
          exact hd.trans_lt hr
        have hbase : modTwoTupleRealization (m + 1) (m + 1) s
            (Finsupp.single (modTwoSimplexVertices (m + 1)) 1) =
              isg s (ULift.up 1) := by
          rw [modTwoTupleRealization_single, one_smul,
            modTwoSimplexAffine_vertices, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change modTwoTupleRealization (m + 1) (m + 1) s b ∈ modTwoSmallChains U (m + 1)
        rw [← Finsupp.sum_single b]
        change modTwoTupleRealization (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ modTwoSmallChains U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [modTwoTupleRealization_single]
        apply (modTwoSmallChains U (m + 1)).smul_mem _
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (modTwoChainCoordinates X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ modTwoSmallChains U n
  rw [integral_chain_finite_representation n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := modTwoChainCoordinates X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} F2) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (isg s a) ∈ _
  rw [ha]
  simp only [map_smul]
  apply (modTwoSmallChains U n).smul_mem _
  have hle : count s ≤ k := Finset.le_sup hs
  have hk : k = (k - count s) + count s := (Nat.sub_add_cancel hle).symm
  rw [hk, pow_add, CategoryTheory.End.mul_def]
  exact hpow (k - count s) n _ (hcount s)

end Poincare.Topology

end ModTwoSubdivision

noncomputable section ModTwoSmallHomology

/-!
Small chains compute mod-two singular homology

The proof works with elements of the actual cycle and homology modules.
Subdivision provides small representatives, and the subdivision prism turns
an ambient bounding chain into a small bounding chain. This includes degree zero.
-/


open CategoryTheory Limits

universe u v

namespace Poincare.Topology

private theorem modTwoHomologyπ_eq_zero_iff
    (K : ChainComplex (ModuleCat.{u} F2) Nat) (n : Nat) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔
      ∃ b : K.X (n + 1), K.d (n + 1) n b = K.iCycles n z := by
  let T := ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n)
    (K.toCycles_comp_homologyπ (n + 1) n)
  have hT : T.Exact := T.exact_of_g_is_cokernel
    (K.homologyIsCokernel (n + 1) n (by simp))
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff T).mp hT z hz
    refine ⟨b, ?_⟩
    have he := congrArg (K.iCycles n) hb
    simpa only [T, ← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using he
  · rintro ⟨b, hb⟩
    have hb' : K.toCycles (n + 1) n b = z := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      simpa only [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using hb
    rw [← hb']
    exact congrArg (fun q => q b) (K.toCycles_comp_homologyπ (n + 1) n)

private theorem modTwoSmall_boundary
    {X : Type u} [TopologicalSpace X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat)
    (c : (ic X).X n)
    (hc : (ic X).d n (n - 1) c = 0)
    (hsmall : c ∈ modTwoSmallChains U n)
    (b : (ic X).X (n + 1))
    (hb : (ic X).d (n + 1) n b = c) :
    ∃ b' : (ic X).X (n + 1),
      b' ∈ modTwoSmallChains U (n + 1) ∧
      (ic X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover (n + 1) b
  let K := ic X
  let S := modTwoSubdivisionIterate X k
  let H := modTwoIteratedSubdivisionPrism X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (modTwoSmallChains U (n + 1)).add_mem hk
      (modTwoIteratedSubdivisionPrism_small U k n (n + 1) c hsmall), ?_⟩
  have hbS : K.d (n + 1) n (S.f (n + 1) b) = S.f n c := by
    have he := congrArg (fun q => q b) (S.comm (n + 1) n)
    change K.d (n + 1) n (S.f (n + 1) b) = S.f n (K.d (n + 1) n b) at he
    rw [hb] at he
    exact he
  rw [map_add, hbS]
  have he := congrArg (fun q => q c) (H.comm n)
  rw [HomologicalComplex.id_f] at he
  cases n with
  | zero =>
      rw [dNext_eq_zero H.hom 0 (by simp),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel 1 0 from rfl)] at he
      change c = 0 + K.d 1 0 (H.hom 0 1 c) + S.f 0 c at he
      rw [zero_add] at he
      exact (add_comm _ _).trans he.symm
  | succ m =>
      rw [dNext_eq H.hom (show (ComplexShape.down Nat).Rel (m + 1) m from rfl),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel (m + 2) (m + 1) from rfl)] at he
      change c = H.hom m (m + 1) (K.d (m + 1) m c) +
        K.d (m + 2) (m + 1) (H.hom (m + 1) (m + 2) c) + S.f (m + 1) c at he
      have hc' : K.d (m + 1) m c = 0 := by simpa using hc
      rw [hc', map_zero, zero_add] at he
      exact (add_comm _ _).trans he.symm

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- The inclusion of small mod-two chains induces an isomorphism in every degree. -/
theorem modTwoSmallChainInclusion_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (modTwoSmallChainInclusion U) n) := by
  let K := ic X
  let L := modTwoSmallChainComplex U
  let f := modTwoSmallChainInclusion U
  have hi (z : L.cycles n) :
      K.iCycles n (HomologicalComplex.cyclesMap f n z) =
        f.f n (L.iCycles n z) := by
    exact congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i f n)
  have hπ (z : L.cycles n) :
      K.homologyπ n (HomologicalComplex.cyclesMap f n z) =
        HomologicalComplex.homologyMap f n (L.homologyπ n z) := by
    exact (congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := f) (i := n))).symm
  have hinj : Function.Injective (HomologicalComplex.homologyMap f n) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).mp inferInstance y
    have hz0 : K.homologyπ n (HomologicalComplex.cyclesMap f n z) = 0 := by
      rw [hπ, hz, hy]
    obtain ⟨b, hb⟩ := (modTwoHomologyπ_eq_zero_iff K n _).mp hz0
    rw [hi] at hb
    let c := L.iCycles n z
    have hc : K.d n (n - 1) (f.f n c) = 0 := by
      have he := congrArg (fun q => q c) (f.comm n (n - 1))
      change K.d n (n - 1) (f.f n c) = f.f (n - 1) (L.d n (n - 1) c) at he
      have hcz : L.d n (n - 1) c = 0 :=
        congrArg (fun q => q z) (L.iCycles_d n (n - 1))
      rw [hcz, map_zero] at he
      exact he
    obtain ⟨b', hb'small, hb'⟩ := modTwoSmall_boundary U hU hcover n
      (f.f n c) hc c.property b hb
    have hzsmall : L.homologyπ n z = 0 := by
      apply (modTwoHomologyπ_eq_zero_iff L n z).mpr
      refine ⟨⟨b', hb'small⟩, ?_⟩
      apply Subtype.ext
      exact hb'
    exact hz.symm.trans hzsmall
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap f n) := by
    intro y
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance y
    obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover n (K.iCycles n z)
    let S := modTwoSubdivisionIterate X k
    let z' := HomologicalComplex.cyclesMap S n z
    have hi' : K.iCycles n z' = S.f n (K.iCycles n z) :=
      congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i S n)
    let c : L.X n := ⟨K.iCycles n z', by rw [hi']; exact hk⟩
    have hc : (L.sc n).g c = 0 := by
      apply Subtype.ext
      exact congrArg (fun q => q z') (K.iCycles_d n ((ComplexShape.down Nat).next n))
    let w : L.cycles n := (L.sc n).cyclesMk c hc
    have hw : L.iCycles n w = c := (L.sc n).i_cyclesMk c hc
    have hwmap : HomologicalComplex.cyclesMap f n w = z' := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      rw [hi, hw]
      rfl
    refine ⟨L.homologyπ n w, ?_⟩
    rw [← hπ, hwmap]
    have hS : HomologicalComplex.homologyMap S n = 𝟙 _ := by
      simpa only [HomologicalComplex.homologyMap_id] using
        (modTwoIteratedSubdivisionPrism X k).homologyMap_eq n |>.symm
    have he := congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := S) (i := n))
    rw [hS] at he
    exact he.symm.trans hz
  let : Mono (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.mono_iff_injective _).mpr hinj
  let : Epi (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

/-- Small chains and all singular chains have the same mod-two homology. -/
theorem modTwoSmallChainInclusion_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (modTwoSmallChainInclusion U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact modTwoSmallChainInclusion_homology_isIso U hU hcover n

end Poincare.Topology

end ModTwoSmallHomology

noncomputable section ModTwoSmallRelativeChains

/-!
Small relative mod-two chains

The small chains of a pair are the cokernel of the restricted-cover subspace
inclusion. The canonical map to relative singular chains is a quasi-isomorphism.
-/


open CategoryTheory Limits

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

private theorem modTwoSubspaceChains_small (U : I → Set X) (A : Set X)
    (n : Nat) (c : (ic A).X n)
    (hc : c ∈ modTwoSmallChains (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (modTwoSubspaceChains A).f n c ∈ modTwoSmallChains U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : modTwoSmallChains V n ≤
      (modTwoSmallChains U n).comap ((modTwoSubspaceChains A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (modTwoSingularGenerator_map s.val v)
    change (modTwoSubspaceChains A).f n (isg s.val (ULift.up 1)) =
      isg (v.comp s.val) (ULift.up 1) at he
    change (modTwoSubspaceChains A).f n (isg s.val (ULift.up 1))
      ∈ modTwoSmallChains U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc

/-- The subspace-chain inclusion restricted to small chains. -/
def modTwoSmallSubspaceChains (U : I → Set X) (A : Set X) :
    modTwoSmallChainComplex (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      modTwoSmallChainComplex U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module F2 (modTwoSmallChains V n) := (modTwoSmallChains V n).module
    letI : Module F2 (modTwoSmallChains U n) := (modTwoSmallChains U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (modTwoSmallChains U n)
      (((modTwoSubspaceChains A).f n).hom.domRestrict (modTwoSmallChains V n))
      (fun c => modTwoSubspaceChains_small U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((modTwoSubspaceChains A).comm i j)

theorem modTwoSmallSubspaceChains_inclusion (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (modTwoSmallSubspaceChains U A ) ( modTwoSmallChainInclusion U)) =
      (CategoryStruct.comp (modTwoSmallChainInclusion (fun i => (Subtype.val : A → X) ⁻¹' U i) ) (
        modTwoSubspaceChains A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem modTwoSmallSubspaceChains_mono (U : I → Set X) (A : Set X) :
    Mono (modTwoSmallSubspaceChains U A) := by
  let : Mono (modTwoSubspaceChains A) := modTwoSubspaceChains_mono A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((modTwoSubspaceChains A).f n)).mp inferInstance
  exact congrArg Subtype.val h

/-- The actual cokernel complex of small chains of the subspace. -/
abbrev modTwoSmallRelativeChains (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} F2) Nat :=
  cokernel (modTwoSmallSubspaceChains U A)

abbrev modTwoSmallRelativeProjection (U : I → Set X) (A : Set X) :
    modTwoSmallChainComplex U ⟶ modTwoSmallRelativeChains U A :=
  cokernel.π (modTwoSmallSubspaceChains U A)

/-- The canonical relative comparison induced by the two small-chain inclusions. -/
def modTwoSmallRelativeComparison (U : I → Set X) (A : Set X) :
    modTwoSmallRelativeChains U A ⟶ modTwoRelativeChains A :=
  cokernel.map (modTwoSmallSubspaceChains U A) (modTwoSubspaceChains A)
    (modTwoSmallChainInclusion (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (modTwoSmallChainInclusion U) (modTwoSmallSubspaceChains_inclusion U A)

theorem modTwoSmallRelativeComparison_projection (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (modTwoSmallRelativeProjection U A ) ( modTwoSmallRelativeComparison U A)) =
      (CategoryStruct.comp (modTwoSmallChainInclusion U ) ( modTwoRelativeProjection A)) :=
  cokernel.π_desc _ _ _

/-- Small relative chains compute relative mod-two homology for every open cover. -/
theorem modTwoSmallRelativeComparison_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (modTwoSmallRelativeComparison U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcoverV : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (modTwoSmallSubspaceChains U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := modTwoSmallSubspaceChains_mono U A }
  let φ : S ⟶ modTwoPairSequence A :=
    { τ₁ := modTwoSmallChainInclusion V
      τ₂ := modTwoSmallChainInclusion U
      τ₃ := modTwoSmallRelativeComparison U A
      comm₁₂ := modTwoSmallSubspaceChains_inclusion U A
      comm₂₃ := (modTwoSmallRelativeComparison_projection U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (modTwoPairSequence_shortExact A)
    (modTwoSmallChainInclusion_quasiIso V hV hcoverV)
    (modTwoSmallChainInclusion_quasiIso U hU hcover)

theorem modTwoSmallRelativeComparison_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (modTwoSmallRelativeComparison U A) n) := by
  let := modTwoSmallRelativeComparison_quasiIso U hU hcover A
  infer_instance

end Poincare.Topology

end ModTwoSmallRelativeChains

noncomputable section ModTwoExcision

/-!
mod-two singular excision for an open cover

The map of pairs `(B, A intersect B) -> (X, A)` induces an isomorphism when
the two open subspaces cover `X`. The proof identifies its small-chain factor
as a degreewise cokernel isomorphism using singular-simplex support.
-/


open CategoryTheory Limits

universe u

namespace Poincare.Topology

private theorem modTwoCokernelMap_isIso
    {K₁ K₂ L₁ L₂ : ChainComplex (ModuleCat.{u} F2) Nat}
    (f : K₁ ⟶ K₂) (g : L₁ ⟶ L₂) (p : K₁ ⟶ L₁) (q : K₂ ⟶ L₂)
    (w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)))
    (hspan : ∀ (n : Nat) (d : L₂.X n),
      ∃ (b : K₂.X n) (c : L₁.X n), q.f n b + g.f n c = d)
    (hinter : ∀ (n : Nat) (b : K₂.X n),
      q.f n b ∈ LinearMap.range (g.f n).hom → b ∈ LinearMap.range (f.f n).hom) :
    IsIso (cokernel.map f g p q w) := by
  let r := cokernel.map f g p q w
  let πf := cokernel.π f
  let πg := cokernel.π g
  have hπ (n : Nat) : (CategoryStruct.comp (πf.f n ) ( r.f n)) = (CategoryStruct.comp (q.f n ) ( πg.f n)) :=
    congrArg (fun k => k.f n) (cokernel.π_desc f ((CategoryStruct.comp (q ) ( cokernel.π g))) _)
  have hker {C D : ChainComplex (ModuleCat.{u} F2) Nat} (k : C ⟶ D)
      (n : Nat) (d : D.X n) :
      (cokernel.π k).f n d = 0 ↔ d ∈ LinearMap.range (k.f n).hom := by
    constructor
    · intro hd
      exact (ShortComplex.moduleCat_exact_iff _).mp
        ((ShortComplex.cokernelSequence_exact k).map
          (HomologicalComplex.eval (ModuleCat.{u} F2) (ComplexShape.down Nat) n)) d hd
    · rintro ⟨c, rfl⟩
      exact congrArg (fun h => h.f n c) (cokernel.condition k)
  have hdeg (n : Nat) : IsIso (r.f n) := by
    have hinj : Function.Injective (r.f n) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro y hy
      obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective (πf.f n)).mp inferInstance y
      have hqb : πg.f n (q.f n b) = 0 := by
        have he := congrArg (fun k => k b) (hπ n)
        change r.f n (πf.f n b) = πg.f n (q.f n b) at he
        exact he.symm.trans (by rw [hb]; exact hy)
      exact hb.symm.trans ((hker f n b).mpr (hinter n b ((hker g n _).mp hqb)))
    have hsurj : Function.Surjective (r.f n) := by
      intro y
      obtain ⟨d, hd⟩ := (ModuleCat.epi_iff_surjective (πg.f n)).mp inferInstance y
      obtain ⟨b, c, hbc⟩ := hspan n d
      refine ⟨πf.f n b, ?_⟩
      calc
        r.f n (πf.f n b) = πg.f n (q.f n b) :=
          congrArg (fun k => k b) (hπ n)
        _ = πg.f n (q.f n b + g.f n c) := by
          rw [map_add, (hker g n _).mpr ⟨c, rfl⟩, add_zero]
        _ = y := by rw [hbc, hd]
    let : Mono (r.f n) := (ModuleCat.mono_iff_injective _).mpr hinj
    let : Epi (r.f n) := (ModuleCat.epi_iff_surjective _).mpr hsurj
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

variable {X : Type u} [TopologicalSpace X]

/-- The canonical excision map for a two-member open cover is an integral
homology isomorphism, including degree zero. -/
theorem integral_open_cover_excision
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      (modTwoRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
        (A := (Subtype.val : B → X) ⁻¹' A) (B := A) (fun _ hb => hb)) n) := by
  let U : Bool → Set X := fun b => if b then A else B
  let UA : Bool → Set A := fun b => (Subtype.val : A → X) ⁻¹' U b
  let UB : Bool → Set B := fun b => (Subtype.val : B → X) ⁻¹' U b
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  have hUA : UA true = Set.univ := by
    ext a
    exact ⟨fun _ => Set.mem_univ _, fun _ => a.property⟩
  have hUB : UB false = Set.univ := by
    ext b
    exact ⟨fun _ => Set.mem_univ _, fun _ => b.property⟩
  let jA := modTwoSmallChainInclusion UA
  let jB := modTwoSmallChainInclusion UB
  let j := modTwoSmallChainInclusion U
  let : IsIso jA := modTwoSmallChainInclusion_isIso_of_univ UA true hUA
  let : IsIso jB := modTwoSmallChainInclusion_isIso_of_univ UB false hUB
  let f := modTwoSubspaceChains AB
  let g := modTwoSmallSubspaceChains U A
  let q := (CategoryStruct.comp (inv jB ) ( modTwoSmallSubspaceChains U B))
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := modTwoChainsFunctor.map (TopCat.ofHom a)
  let p := (CategoryStruct.comp (t ) ( inv jA))
  have hg : (CategoryStruct.comp (g ) ( j)) = (CategoryStruct.comp (jA ) ( modTwoSubspaceChains A)) :=
    modTwoSmallSubspaceChains_inclusion U A
  have hq : (CategoryStruct.comp (q ) ( j)) = modTwoSubspaceChains B := by
    dsimp only [q]
    rw [Category.assoc, modTwoSmallSubspaceChains_inclusion U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : (CategoryStruct.comp (f ) ( modTwoSubspaceChains B)) = (CategoryStruct.comp (t ) ( modTwoSubspaceChains A)) := by
    change (CategoryStruct.comp (modTwoChainsFunctor.map _ ) ( modTwoChainsFunctor.map _)) =
      (CategoryStruct.comp (modTwoChainsFunctor.map _ ) ( modTwoChainsFunctor.map _))
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)) := by
    let : Mono j := modTwoSmallChainInclusion_mono U
    apply (cancel_mono j).mp
    rw [Category.assoc, hq, Category.assoc, hg]
    dsimp only [p]
    rw [Category.assoc, ← Category.assoc (inv jA), IsIso.inv_hom_id,
      Category.id_comp, ht]
  let r := cokernel.map f g p q w
  have hqval (m : Nat) (b : (ic B).X m) :
      j.f m (q.f m b) = (modTwoSubspaceChains B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (modTwoSmallChainComplex UA).X m) :
      j.f m (g.f m a') = (modTwoSubspaceChains A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (modTwoSmallChainComplex U).X m) :
      ∃ (b : (ic B).X m) (c : (modTwoSmallChainComplex UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((modTwoSubspaceChains A).f m).hom ⊔
        LinearMap.range ((modTwoSubspaceChains B).f m).hom := by
      rw [← modTwoSmallChains_two_eq_sup A B m]
      exact d.property
    obtain ⟨x, ⟨a', rfl⟩, y, ⟨b, rfl⟩, hab⟩ := Submodule.mem_sup.mp hd
    refine ⟨b, (inv jA).f m a', ?_⟩
    apply Subtype.ext
    change j.f m (q.f m b) + j.f m (g.f m ((inv jA).f m a')) = d.val
    rw [hqval, hgval]
    have hja : jA.f m ((inv jA).f m a') = a' :=
      congrArg (fun k => k.f m a') (IsIso.inv_hom_id jA)
    rw [hja]
    exact (add_comm _ _).trans hab
  have hinter (m : Nat) (b : (ic B).X m)
      (hb : q.f m b ∈ LinearMap.range (g.f m).hom) :
      b ∈ LinearMap.range (f.f m).hom := by
    apply (modTwoSubspaceChains_range_preimage A B m b).mp
    obtain ⟨a', ha'⟩ := hb
    refine ⟨jA.f m a', ?_⟩
    have he := congrArg (j.f m) ha'
    rw [hgval, hqval] at he
    exact he
  let : IsIso r := modTwoCokernelMap_isIso f g p q w hspan hinter
  have hU : ∀ b, IsOpen (U b) := by
    intro b
    cases b
    · exact hB
    · exact hA
  have hcoverU : (⋃ b, U b) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx : x ∈ A ∪ B := by rw [hcover]; exact Set.mem_univ _
    rcases hx with hx | hx
    · exact Set.mem_iUnion.mpr ⟨true, hx⟩
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
  let c := modTwoSmallRelativeComparison U A
  have hr : (CategoryStruct.comp (modTwoRelativeProjection AB ) ( r)) = (CategoryStruct.comp (q ) ( modTwoSmallRelativeProjection U A)) :=
    cokernel.π_desc _ _ _
  have hfactor : (CategoryStruct.comp (r ) ( c)) = modTwoRelativeMap
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (modTwoRelativeProjection AB)).mp
    rw [← Category.assoc, hr, Category.assoc,
      modTwoSmallRelativeComparison_projection, ← Category.assoc, hq]
    exact (modTwoRelativeMap_projection
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb)).symm
  let : IsIso (HomologicalComplex.homologyMap c n) :=
    modTwoSmallRelativeComparison_homology_isIso U hU hcoverU A n
  rw [← hfactor, HomologicalComplex.homologyMap_comp]
  infer_instance

end Poincare.Topology

end ModTwoExcision

noncomputable section ModTwoCoverHomology

/-!
mod-two homology of a cover by two contractible subspaces

Excision and the homology sequence give the positive-degree suspension
isomorphism. In degree one the result is the actual kernel of the inclusion
on degree-zero homology, so disconnected overlaps remain visible.
-/


open CategoryTheory Limits

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

theorem modTwoSubspaceChains_homology_mono_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    Mono (HomologicalComplex.homologyMap (modTwoSubspaceChains A) n) := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic A
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q : TopCat.of X ⟶ TopCat.of A := TopCat.ofHom (ContinuousMap.const X a)
  let HT : TopCat.Homotopy (𝟙 (TopCat.of A)) ((CategoryStruct.comp (i ) ( q))) := H
  have he := HT.congr_homologyMap_singularChainComplexFunctor modTwoCoefficient n
  change HomologicalComplex.homologyMap (modTwoChainsFunctor.map (𝟙 _)) n =
    HomologicalComplex.homologyMap (modTwoChainsFunctor.map ((CategoryStruct.comp (i ) ( q)))) n at he
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp] at he
  exact mono_of_mono_fac he.symm

/-- Collapsing a contractible subspace preserves all positive mod-two homology. -/
theorem modTwoToRelativeHomology_isIso_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    IsIso (modTwoToRelativeHomology A (n + 1)) := by
  let S := modTwoPairSequence_shortExact A
  have hA := integral_contractible_homology_isZero A (n + 1) (by omega)
  let : Mono (modTwoToRelativeHomology A (n + 1)) :=
    (S.homology_exact₂ (n + 1)).mono_g (hA.eq_of_src _ _)
  let : Mono (HomologicalComplex.homologyMap (modTwoSubspaceChains A) n) :=
    modTwoSubspaceChains_homology_mono_of_contractible A n
  have hδ : S.δ (n + 1) n rfl = 0 := by
    apply (cancel_mono (HomologicalComplex.homologyMap (modTwoSubspaceChains A) n)).mp
    exact (S.δ_comp (n + 1) n rfl).trans zero_comp.symm
  let : Epi (modTwoToRelativeHomology A (n + 1)) :=
    (S.homology_exact₃ (n + 1) n rfl).epi_f hδ
  exact isIso_of_mono_of_epi _

/-- The degree shift associated to an open cover by two contractible subspaces. -/
def modTwoContractibleCoverHomologyIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    modTwoHomology X (n + 2) ≅
      modTwoHomology ((Subtype.val : B → X) ⁻¹' A) (n + 1) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := modTwoRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (modTwoToRelativeHomology A (n + 2)) :=
    modTwoToRelativeHomology_isIso_of_contractible A (n + 1)
  let : IsIso (HomologicalComplex.homologyMap e (n + 2)) :=
    integral_open_cover_excision A B hA hB hcover (n + 2)
  exact asIso (modTwoToRelativeHomology A (n + 2)) ≪≫
    (asIso (HomologicalComplex.homologyMap e (n + 2))).symm ≪≫
    (modTwoPairSequence_shortExact AB).δIso (n + 2) (n + 1) rfl
      (integral_contractible_homology_isZero B (n + 2) (by omega))
      (integral_contractible_homology_isZero B (n + 1) (by omega))

/-- The degree-one group of a contractible cover is the kernel of the
overlap inclusion on degree-zero mod-two homology. -/
def modTwoContractibleCoverHomologyOneIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) :
    modTwoHomology X 1 ≅ kernel (HomologicalComplex.homologyMap
      (modTwoSubspaceChains ((Subtype.val : B → X) ⁻¹' A)) 0) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := modTwoRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (modTwoToRelativeHomology A 1) :=
    modTwoToRelativeHomology_isIso_of_contractible A 0
  let : IsIso (HomologicalComplex.homologyMap e 1) :=
    integral_open_cover_excision A B hA hB hcover 1
  let S := modTwoPairSequence_shortExact AB
  let : Mono (S.δ 1 0 rfl) :=
    S.mono_δ 1 0 rfl (integral_contractible_homology_isZero B 1 (by omega))
  exact asIso (modTwoToRelativeHomology A 1) ≪≫
    (asIso (HomologicalComplex.homologyMap e 1)).symm ≪≫
    (S.homology_exact₁ 1 0 rfl).fIsKernel.conePointUniqueUpToIso (limit.isLimit _)

end Poincare.Topology

end ModTwoCoverHomology

noncomputable section ModTwoHomologyEquiv

/-!
mod-two homology of homotopy equivalent spaces

The isomorphism consists of the actual maps on homology induced by the
two continuous maps of the equivalence.
-/


open CategoryTheory
open scoped ContinuousMap

universe u

namespace Poincare.Topology

def modTwoHomologyIsoOfHomotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) (n : Nat) : modTwoHomology X n ≅ modTwoHomology Y n where
  hom := HomologicalComplex.homologyMap
    (modTwoChainsFunctor.map (TopCat.ofHom h.toFun)) n
  inv := HomologicalComplex.homologyMap
    (modTwoChainsFunctor.map (TopCat.ofHom h.invFun)) n
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.toFun ) ( TopCat.ofHom h.invFun)))
        (𝟙 (TopCat.of X)) := Classical.choice h.left_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor modTwoCoefficient n
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.invFun ) ( TopCat.ofHom h.toFun)))
        (𝟙 (TopCat.of Y)) := Classical.choice h.right_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor modTwoCoefficient n

end Poincare.Topology

end ModTwoHomologyEquiv

noncomputable section FzSphereOpenCover

/-!
Contractible open covers of spheres

The two complements of antipodal points are Euclidean charts. Their
intersection retracts radially onto the sphere of one lower dimension.
-/


open Set Metric
open scoped Topology ContinuousMap unitInterval

universe u

namespace Poincare.Topology

/-- Radial normalization gives an equivalence with punctured space. -/
def puncturedSpaceSphereHomotopyEquiv
    (E : Type u) [NormedAddCommGroup E] [NormedSpace Real E] :
    {x : E | x ≠ 0} ≃ₕ sphere (0 : E) 1 := by
  let P := {x : E | x ≠ 0}
  have hn (x : P) : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  have hq (x : P) : ‖x.val‖⁻¹ • x.val ∈ sphere (0 : E) 1 := by
    simp [norm_smul, hn x]
  let q : C(P, sphere (0 : E) 1) :=
    ⟨fun x => ⟨‖x.val‖⁻¹ • x.val, hq x⟩,
      ((continuous_subtype_val.norm.inv₀ hn).smul continuous_subtype_val).subtype_mk hq⟩
  let j : C(sphere (0 : E) 1, P) :=
    ⟨fun x => ⟨x.val, ne_zero_of_mem_sphere one_ne_zero x⟩,
      continuous_subtype_val.subtype_mk _⟩
  let c (z : unitInterval × P) : Real :=
    (1 - (z.1 : Real)) * ‖z.2.val‖⁻¹ + (z.1 : Real)
  have hcpos (z : unitInterval × P) : 0 < c z := by
    have hnorm : 0 < ‖z.2.val‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr z.2.property)
    by_cases ht : (z.1 : Real) = 1
    · simp [c, ht]
    · have hdiff : 0 < 1 - (z.1 : Real) :=
        sub_pos.mpr (lt_of_le_of_ne z.1.property.2 ht)
      exact add_pos_of_pos_of_nonneg (mul_pos hdiff hnorm) z.1.property.1
  have hc : Continuous c :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_snd).norm.inv₀ (fun z => hn z.2))).add
      (continuous_subtype_val.comp continuous_fst)
  let H : ContinuousMap.Homotopy (j.comp q) (ContinuousMap.id P) :=
    { toFun := fun z => ⟨c z • z.2.val, smul_ne_zero (hcpos z).ne' z.2.property⟩
      continuous_toFun := (hc.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left x := by
        apply Subtype.ext
        change c (0, x) • x.val = ‖x.val‖⁻¹ • x.val
        simp [c]
      map_one_left x := by
        apply Subtype.ext
        change c (1, x) • x.val = x.val
        simp [c] }
  refine ⟨q, j, ⟨H⟩, ?_⟩
  have hqj : q.comp j = ContinuousMap.id (sphere (0 : E) 1) := by
    ext x
    change ‖x.val‖⁻¹ • x.val = x.val
    simp [mem_sphere_zero_iff_norm.mp x.property]
  rw [hqj]

/-- A punctured sphere chart sends the antipodal point to zero. -/
theorem exists_sphere_puncture_homeomorph
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace Real E]
    [FiniteDimensional Real E] (n : Nat) [Fact (Module.finrank Real E = n + 1)]
    (v : sphere (0 : E) 1) :
    ∃ h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace Real (Fin n),
      h ⟨-v, by simpa using (ne_neg_of_mem_unit_sphere Real v).symm⟩ = 0 := by
  let e := stereographic' n v
  let h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace Real (Fin n) :=
    (Homeomorph.setCongr (stereographic'_source v).symm).trans
      (e.toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target v)).trans (Homeomorph.Set.univ _)))
  refine ⟨h, ?_⟩
  change stereographic' n v (-v) = 0
  simp [stereographic']

/-- The two punctured charts cover a sphere and intersect in a smaller sphere up to homotopy. -/
theorem exists_sphere_contractible_open_cover (n : Nat) :
    ∃ A B : Set (sphere (0 : EuclideanSpace Real (Fin (n + 2))) 1),
      IsOpen A ∧ IsOpen B ∧ A ∪ B = Set.univ ∧
      ContractibleSpace A ∧ ContractibleSpace B ∧
      Nonempty (↥(A ∩ B) ≃ₕ sphere (0 : EuclideanSpace Real (Fin (n + 1))) 1) := by
  let E := EuclideanSpace Real (Fin (n + 2))
  let S := sphere (0 : E) 1
  let : Fact (Module.finrank Real E = (n + 1) + 1) := ⟨by simp [E]⟩
  have hSne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨v, hv⟩ := hSne
  let p : S := ⟨v, hv⟩
  have hne : p ≠ -p := ne_neg_of_mem_unit_sphere Real p
  let A : Set S := {p}ᶜ
  let B : Set S := {-p}ᶜ
  obtain ⟨hA, hz⟩ := exists_sphere_puncture_homeomorph (n + 1) p
  obtain ⟨hB, _⟩ := exists_sphere_puncture_homeomorph (n + 1) (-p)
  have hcover : A ∪ B = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x = p
    · right
      simpa only [B, Set.mem_compl_iff, Set.mem_singleton_iff, hx] using hne
    · exact Or.inl hx
  let H : ↥(A ∩ B) ≃ₜ {x : A | x.val ≠ -p} :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hzero (x : A) : x.val ≠ -p ↔ hA x ≠ 0 := by
    rw [← hz, hA.injective.ne_iff]
    constructor
    · intro hx h
      exact hx (congrArg Subtype.val h)
    · intro hx h
      exact hx (Subtype.ext h)
  let G := hA.subtype (p := fun x : A => x.val ≠ -p)
    (q := fun x : EuclideanSpace Real (Fin (n + 1)) => x ≠ 0) hzero
  refine ⟨A, B, isOpen_compl_singleton, isOpen_compl_singleton, hcover,
    hA.contractibleSpace, hB.contractibleSpace, ?_⟩
  exact ⟨((H.trans G).toHomotopyEquiv).trans
    (puncturedSpaceSphereHomotopyEquiv (EuclideanSpace Real (Fin (n + 1))))⟩

end Poincare.Topology

end FzSphereOpenCover

noncomputable section ModTwoSphereHomology

/-!
Mod-two sphere homology by contractible open covers

The cover and intersection equivalence are constructed from stereographic
charts, and the homology isomorphism comes from canonical excision.
-/


open CategoryTheory Metric
open scoped ContinuousMap Topology

universe u

namespace Poincare.Topology

def intersectionPreimageHomeomorph
    {X : Type u} [TopologicalSpace X] (A B : Set X) :
    ↥(A ∩ B) ≃ₜ ((Subtype.val : B → X) ⁻¹' A) where
  toFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  invFun x := ⟨x.val.val, x.property, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The actual top-degree recurrence for spheres of dimension at least two. -/
def modTwoSphereHomologySuccIso (n : Nat) :
    modTwoHomology (sphere (0 : EuclideanSpace Real (Fin (n + 3))) 1) (n + 2) ≅
      modTwoHomology (sphere (0 : EuclideanSpace Real (Fin (n + 2))) 1) (n + 1) := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover (n + 1)
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  exact ⟨modTwoContractibleCoverHomologyIso A B hA hB hcover n ≪≫
    modTwoHomologyIsoOfHomotopyEquiv
      (((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB) (n + 1)⟩

end Poincare.Topology

end ModTwoSphereHomology

noncomputable section ModTwoSphereBase

/-!
The first mod-two sphere homology groups

The contractible two-chart cover of the circle reduces its degree-one group
to the reduced degree-zero group of the zero-sphere. The higher displayed
groups then follow by the closed sphere recurrence.
-/


open CategoryTheory Limits Metric
open scoped ContinuousMap Topology

universe u

namespace Poincare.Topology

def modTwoSphereH1Iso :
    modTwoHomology (sphere (0 : EuclideanSpace Real (Fin 2)) 1) 1 ≅
      modTwoCoefficient := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover 0
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  let AB : Set B := (Subtype.val : B → sphere (0 : EuclideanSpace Real (Fin 2)) 1) ⁻¹' A
  let eCover := modTwoContractibleCoverHomologyOneIso A B hA hB hcover
  let eInter : AB ≃ₕ sphere (0 : EuclideanSpace Real (Fin 1)) 1 :=
    ((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB
  let eH0 := modTwoHomologyIsoOfHomotopyEquiv eInter 0
  let iAB : C(AB, B) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let eKernelB := modTwoHomologyZeroMapKernelIso iAB
  let eKernelS :
      kernel (modTwoHomologyZeroAugmentation AB) ≅
        kernel (modTwoHomologyZeroAugmentation
          (sphere (0 : EuclideanSpace Real (Fin 1)) 1)) := by
    apply kernel.mapIso (modTwoHomologyZeroAugmentation AB)
      (modTwoHomologyZeroAugmentation
      (sphere (0 : EuclideanSpace Real (Fin 1)) 1)) eH0 (Iso.refl _)
    change (CategoryStruct.comp (modTwoHomologyZeroAugmentation AB ) ( 𝟙 _)) = _
    rw [Category.comp_id]
    exact (modTwoHomologyZeroAugmentation_natural eInter.toFun).symm
  exact ⟨eCover ≪≫ eKernelB ≪≫ eKernelS ≪≫
    modTwoZeroSphereAugmentationKernelIso⟩

def modTwoSphereH2Iso :
    modTwoHomology (sphere (0 : EuclideanSpace Real (Fin 3)) 1) 2 ≅
      modTwoCoefficient :=
  modTwoSphereHomologySuccIso 0 ≪≫ modTwoSphereH1Iso

def modTwoSphereH3Iso :
    modTwoHomology (sphere (0 : EuclideanSpace Real (Fin 4)) 1) 3 ≅
      modTwoCoefficient :=
  modTwoSphereHomologySuccIso 1 ≪≫ modTwoSphereH2Iso

end Poincare.Topology

end ModTwoSphereBase

end ModTwoSphere


open Set Filter
open scoped Topology

namespace OpenCollapse

variable {X Y : Type*} (e : X → Y)

noncomputable def collapse (y : OnePoint Y) : OnePoint X := by
  classical
  exact y.elim OnePoint.infty fun z =>
    if hz : ∃ x, e x = z then (↑(Classical.choose hz) : OnePoint X) else OnePoint.infty

@[simp] theorem collapse_infty : collapse e OnePoint.infty = OnePoint.infty := rfl

theorem collapse_coe (hi : Function.Injective e) (x : X) :
    collapse e (e x : OnePoint Y) = (x : OnePoint X) := by
  classical
  let hx : ∃ z, e z = e x := ⟨x, rfl⟩
  change (if h : ∃ z, e z = e x then (↑(Classical.choose h) : OnePoint X)
    else OnePoint.infty) = (x : OnePoint X)
  rw [dif_pos hx, OnePoint.coe_eq_coe]
  exact hi (Classical.choose_spec hx)

theorem collapse_coe_of_notMem {y : Y} (hy : y ∉ range e) :
    collapse e (y : OnePoint Y) = OnePoint.infty := by
  classical
  simpa [collapse, OnePoint.elim_some] using hy

theorem collapse_preimage_of_notMem_infty (hi : Function.Injective e) {V : Set (OnePoint X)}
    (hV : OnePoint.infty ∉ V) :
    collapse e ⁻¹' V = ((↑) : Y → OnePoint Y) '' (e '' (((↑) : X → OnePoint X) ⁻¹' V)) := by
  ext y
  constructor
  · intro hy
    induction y using OnePoint.rec with
    | infty => exact (hV hy).elim
    | coe y =>
      by_cases h : y ∈ range e
      · obtain ⟨x, rfl⟩ := h
        have hx : (x : OnePoint X) ∈ V := by simpa only [mem_preimage, collapse_coe e hi] using hy
        exact ⟨e x, ⟨x, hx, rfl⟩, rfl⟩
      · exact (hV (by simpa only [mem_preimage, collapse_coe_of_notMem e h] using hy)).elim
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    change collapse e (e x : OnePoint Y) ∈ V
    rw [collapse_coe e hi]
    exact hx

theorem continuous_collapse [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (he : Topology.IsOpenEmbedding e) : Continuous (collapse e) := by
  refine continuous_def.mpr fun V hV => ?_
  by_cases hin : OnePoint.infty ∈ V
  · have hcompact := ((OnePoint.isOpen_iff_of_mem hin).mp hV).2
    rw [← isClosed_compl_iff, ← preimage_compl,
      collapse_preimage_of_notMem_infty e he.injective (not_not_intro hin), OnePoint.isClosed_image_coe]
    have hcompact' := hcompact.image he.continuous
    rw [preimage_compl]
    exact ⟨hcompact'.isClosed, hcompact'⟩
  · rw [collapse_preimage_of_notMem_infty e he.injective hin, OnePoint.isOpen_image_coe]
    exact he.isOpenMap _ (hV.preimage OnePoint.continuous_coe)

end OpenCollapse


open Set Filter Metric
open scoped Topology

namespace EndpointRadial

abbrev E := EuclideanSpace ℝ (Fin 3)

private noncomputable def denominator (p : unitInterval × E) : ℝ := 1 - p.1.val * ‖p.2‖

private noncomputable def expand (p : unitInterval × E) : E :=
  (denominator p)⁻¹ • p.2

noncomputable def radial (p : unitInterval × OnePoint E) : OnePoint E :=
  p.2.elim OnePoint.infty (fun x =>
    if 0 < denominator (p.1, x) then (expand (p.1,x) : OnePoint E) else OnePoint.infty)

private theorem cont_denominator : Continuous denominator := by
  exact continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul continuous_snd.norm)

private theorem cont_expand {s : Set (unitInterval × E)}
    (hs : ∀ p ∈ s, 0 < denominator p) : ContinuousOn expand s :=
  (cont_denominator.continuousOn.inv₀ (fun p hp => (hs p hp).ne')).smul
    continuous_snd.continuousOn

private theorem norm_expand {p : unitInterval × E} (hp : 0 < denominator p) :
    ‖expand p‖ = ‖p.2‖ / denominator p := by
  rw [expand, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), div_eq_inv_mul]

private def insertFinite (p : unitInterval × E) : unitInterval × OnePoint E :=
  (p.1, p.2)

private theorem insertFinite_openEmbedding : Topology.IsOpenEmbedding insertFinite :=
  Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe

private theorem radial_preimage_finite {K : Set E} :
    radial ⁻¹' (((↑) : E → OnePoint E) '' K) =
      insertFinite '' ({p | 0 < denominator p} ∩ expand ⁻¹' K) := by
  ext p
  rcases p with ⟨t,p⟩
  induction p using OnePoint.rec with
  | infty =>
    simp [radial, insertFinite]
  | coe x =>
    by_cases hx : 0 < denominator (t,x)
    · constructor
      · rintro ⟨y, hy, heq⟩
        have hxy : y = expand (t,x) := by
          apply OnePoint.coe_injective
          simpa [radial, OnePoint.elim_some, hx] using heq
        have hmem : expand (t,x) ∈ K := hxy ▸ hy
        exact ⟨(t,x), ⟨hx, hmem⟩, rfl⟩
      · rintro ⟨⟨u,y⟩, ⟨_, hy⟩, heq⟩
        have htu : u = t := congrArg Prod.fst heq
        have hxy : y = x := OnePoint.coe_injective (congrArg Prod.snd heq)
        subst u
        subst y
        exact ⟨expand (t,x), hy, by simp [radial, OnePoint.elim_some, hx]⟩
    · constructor
      · intro h
        simp [radial, OnePoint.elim_some, hx] at h
      · rintro ⟨⟨u,y⟩, ⟨hu, _⟩, heq⟩
        have htu : u = t := congrArg Prod.fst heq
        have hxy : y = x := OnePoint.coe_injective (congrArg Prod.snd heq)
        subst u
        subst y
        exact (hx hu).elim

private theorem compact_finite_preimage {K : Set E} (hK : IsCompact K) :
    IsCompact (radial ⁻¹' (((↑) : E → OnePoint E) '' K)) := by
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  let R := max B 0
  have hR : 0 ≤ R := le_max_right _ _
  let ε := (1 + R)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  let C := ((univ : Set unitInterval) ×ˢ closedBall (0 : E) R) ∩ {p | ε ≤ denominator p}
  have hCc : IsCompact C := (isCompact_univ.prod (isCompact_closedBall ..)).inter_right
    (isClosed_le continuous_const cont_denominator)
  have hCpos (p) (hp : p ∈ C) : 0 < denominator p := hε.trans_le hp.2
  have hpre : {p | 0 < denominator p} ∩ expand ⁻¹' K = C ∩ expand ⁻¹' K := by
    ext p
    constructor
    · rintro ⟨hp, hpK⟩
      have hnor := hB (expand p) hpK
      rw [norm_expand hp] at hnor
      have hprod : ‖p.2‖ ≤ R * denominator p :=
        (div_le_iff₀ hp).mp (hnor.trans (le_max_left B 0))
      have hden : denominator p ≤ 1 := by
        dsimp [denominator]
        linarith [mul_nonneg p.1.property.1 (norm_nonneg p.2)]
      have hnorm : ‖p.2‖ ≤ R := hprod.trans (mul_le_of_le_one_right hR hden)
      have ht : p.1.val * ‖p.2‖ ≤ ‖p.2‖ :=
        mul_le_of_le_one_left (norm_nonneg _) p.1.property.2
      have hkey : 1 ≤ (1 + R) * denominator p := by
        dsimp [denominator] at hprod ⊢
        linarith
      have hbound : ε ≤ denominator p := by
        rw [show ε = 1 / (1+R) by simp [ε]]
        exact (div_le_iff₀ (by positivity)).2 (by rwa [mul_comm])
      exact ⟨⟨⟨mem_univ _, by simpa [mem_closedBall, dist_zero_right] using hnorm⟩, hbound⟩, hpK⟩
    · rintro ⟨hp, hpK⟩
      exact ⟨hCpos _ hp, hpK⟩
  rw [radial_preimage_finite, hpre]
  let : CompactSpace C := isCompact_iff_compactSpace.mp hCc
  have hc' : Continuous (fun p : C => expand p.val) :=
    continuousOn_iff_continuous_domRestrict.mp (cont_expand hCpos)
  have hcp := (hK.isClosed.preimage hc').isCompact.image continuous_subtype_val
  have he : Subtype.val '' ((fun p : C => expand p.val) ⁻¹' K) = C ∩ expand ⁻¹' K := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.property, hq⟩
    · rintro ⟨hp, hpK⟩
      exact ⟨⟨p, hp⟩, hpK, rfl⟩
  rw [he] at hcp
  exact hcp.image insertFinite_openEmbedding.continuous

theorem continuous_radial : Continuous radial := by
  refine continuous_def.mpr fun V hV => ?_
  by_cases h : OnePoint.infty ∈ V
  · rw [← isClosed_compl_iff, ← preimage_compl]
    let K : Set E := ((↑) : E → OnePoint E) ⁻¹' Vᶜ
    have hK : IsCompact K := by
      have hk := ((OnePoint.isOpen_iff_of_mem h).mp hV).2
      simpa only [K, preimage_compl] using hk
    have hVk : Vᶜ = ((↑) : E → OnePoint E) '' K := by
      ext x
      induction x using OnePoint.rec with
      | infty => simp [h]
      | coe x => simp [K, OnePoint.coe_injective.mem_set_image]
    rw [hVk]
    exact (compact_finite_preimage hK).isClosed
  · let K : Set E := ((↑) : E → OnePoint E) ⁻¹' V
    have ho : IsOpen K := hV.preimage OnePoint.continuous_coe
    have hVk : V = ((↑) : E → OnePoint E) '' K := by
      ext x
      induction x using OnePoint.rec with
      | infty => simp [h]
      | coe x => simp [K, OnePoint.coe_injective.mem_set_image]
    rw [hVk, radial_preimage_finite]
    refine insertFinite_openEmbedding.isOpenMap _ ?_
    have hpos : IsOpen {p | 0 < denominator p} := isOpen_lt continuous_const cont_denominator
    exact (cont_expand (fun _ hp => hp)).isOpen_inter_preimage hpos ho

end EndpointRadial


open Set Metric
open scoped Topology

namespace EndpointBall

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev B := ball (0 : E) 1

private noncomputable def expandBall (x : B) : E :=
  (1 - ‖x.val‖)⁻¹ • x.val

private theorem expandBall_continuous : Continuous expandBall := by
  unfold expandBall
  refine (continuous_const.sub continuous_subtype_val.norm).inv₀ ?_ |>.smul continuous_subtype_val
  intro x
  exact (sub_pos.mpr (mem_ball_zero_iff.mp x.property)).ne'

private noncomputable def contractBall (x : E) : B :=
  ⟨(1 + ‖x‖)⁻¹ • x, by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      ← div_eq_inv_mul]
    exact (div_lt_one (by positivity)).2 (by linarith)⟩

private theorem norm_expandBall (x : B) :
    ‖expandBall x‖ = ‖x.val‖ / (1 - ‖x.val‖) := by
  rw [expandBall, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (sub_pos.mpr (mem_ball_zero_iff.mp x.property))), div_eq_inv_mul]

private theorem norm_contractBall (x : E) :
    ‖(contractBall x).val‖ = ‖x‖ / (1 + ‖x‖) := by
  rw [contractBall, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_inv_mul]

noncomputable def expansion : B ≃ₜ E where
  toFun := expandBall
  invFun := contractBall
  left_inv x := by
    have hd : 0 < 1 - ‖x.val‖ := sub_pos.mpr (mem_ball_zero_iff.mp x.property)
    have hs : 1 + ‖expandBall x‖ = (1 - ‖x.val‖)⁻¹ := by
      rw [norm_expandBall]
      field_simp; ring
    apply Subtype.ext
    change (1 + ‖expandBall x‖)⁻¹ • ((1 - ‖x.val‖)⁻¹ • x.val) = x.val
    rw [hs, inv_inv, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  right_inv x := by
    have hd : 0 < 1 + ‖x‖ := by positivity
    have hs : 1 - ‖(contractBall x).val‖ = (1 + ‖x‖)⁻¹ := by
      rw [norm_contractBall]
      field_simp; ring
    change (1 - ‖(contractBall x).val‖)⁻¹ • ((1 + ‖x‖)⁻¹ • x) = x
    rw [hs, inv_inv, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  continuous_toFun := expandBall_continuous
  continuous_invFun := by
    unfold contractBall
    refine Continuous.subtype_mk ?_ _
    have hn (x : E) : 1 + ‖x‖ ≠ 0 := (by positivity : 0 < 1 + ‖x‖).ne'
    exact ((continuous_const.add continuous_norm).inv₀ hn).smul continuous_id

theorem expansion_apply (x : B) : expansion x = (1 - ‖x.val‖)⁻¹ • x.val := rfl

def includeBall {U : Set E} (h : B ⊆ U) (x : B) : U := ⟨x.val, h x.property⟩

theorem includeBall_isOpenEmbedding {U : Set E} (h : B ⊆ U) :
    Topology.IsOpenEmbedding (includeBall h) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_subtype_val.subtype_mk _) ?_ ?_
  · intro x y he
    have hv := congrArg (Subtype.val : U → E) he
    exact Subtype.ext hv
  ·
    intro V hV
    have he : includeBall h '' V = Subtype.val ⁻¹' (Subtype.val '' V : Set E) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, he⟩
        exact ⟨z, hz, Subtype.ext he⟩
    rw [he]
    exact (isOpen_ball.isOpenMap_subtype_val _ hV).preimage continuous_subtype_val

end EndpointBall

open Set Metric CategoryTheory AlgebraicTopology
open scoped Topology

namespace EndpointRadial

private theorem radial_zero (p : OnePoint E) : radial (0,p) = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe x => simp [radial, OnePoint.elim_some, denominator, expand]

variable {U : Set E}

private noncomputable def down (hU : IsOpen U) : C(OnePoint E, OnePoint U) :=
  ⟨OpenCollapse.collapse ((↑) : U → E),
    OpenCollapse.continuous_collapse _ hU.isOpenEmbedding_subtypeVal⟩

private noncomputable def up (hB : EndpointBall.B ⊆ U) : C(OnePoint U, OnePoint E) :=
  ⟨EndpointBall.expansion.onePointCongr ∘ OpenCollapse.collapse (EndpointBall.includeBall hB),
    EndpointBall.expansion.onePointCongr.continuous.comp
      (OpenCollapse.continuous_collapse _ (EndpointBall.includeBall_isOpenEmbedding hB))⟩

private theorem radial_one (hU : IsOpen U) (hB : EndpointBall.B ⊆ U) (p : OnePoint E) :
    radial (1,p) = up hB (down hU p) := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe x =>
    by_cases hx : x ∈ EndpointBall.B
    · let b : EndpointBall.B := ⟨x,hx⟩
      have hxb : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
      have hdown : down hU (x : OnePoint E) =
          (EndpointBall.includeBall hB b : OnePoint U) :=
        OpenCollapse.collapse_coe _ Subtype.val_injective (EndpointBall.includeBall hB b)
      have hup : up hB (EndpointBall.includeBall hB b : OnePoint U) =
          (EndpointBall.expansion b : OnePoint E) := by
        change EndpointBall.expansion.onePointCongr
          (OpenCollapse.collapse (EndpointBall.includeBall hB) _) = _
        rw [OpenCollapse.collapse_coe _ (EndpointBall.includeBall_isOpenEmbedding hB).injective]
        rfl
      rw [hdown, hup, EndpointBall.expansion_apply]
      simp [radial, OnePoint.elim_some, hxb, expand, denominator, b]
    · have hd : ¬ 0 < denominator (1,x) := by
        simpa [denominator, sub_pos, mem_ball_zero_iff] using hx
      by_cases hu : x ∈ U
      · let y : U := ⟨x, hu⟩
        have hy : y ∉ range (EndpointBall.includeBall hB) := by
          rintro ⟨z, hz⟩
          have he : z.val = x := congrArg (Subtype.val : U → E) hz
          exact hx (he ▸ z.property)
        have hdown : down hU (x : OnePoint E) = (y : OnePoint U) :=
          OpenCollapse.collapse_coe _ Subtype.val_injective y
        have hup : up hB (y : OnePoint U) = OnePoint.infty := by
          change EndpointBall.expansion.onePointCongr
            (OpenCollapse.collapse (EndpointBall.includeBall hB) _) = _
          rw [OpenCollapse.collapse_coe_of_notMem _ hy]
          rfl
        rw [hdown, hup]
        simp [radial, OnePoint.elim_some, hd]
      · have hdown : down hU (x : OnePoint E) = OnePoint.infty :=
          OpenCollapse.collapse_coe_of_notMem _ (by
            rintro ⟨y, rfl⟩
            exact hu y.property)
        rw [hdown]
        simpa [radial, OnePoint.elim_some, hd] using
          (show OnePoint.infty = up hB OnePoint.infty from rfl)

noncomputable def radialHomotopy (hU : IsOpen U) (hB : EndpointBall.B ⊆ U) :
    ContinuousMap.Homotopy (ContinuousMap.id (OnePoint E)) ((up hB).comp (down hU)) where
  toFun := radial
  continuous_toFun := continuous_radial
  map_zero_left := radial_zero
  map_one_left := radial_one hU hB

noncomputable def functor (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} (ZMod 2) :=
  (singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
    (ModuleCat.of (ZMod 2) (ZMod 2))

theorem top_nonzero_of_ball (hU : IsOpen U) (hB : EndpointBall.B ⊆ U)
    (h3 : ¬ Limits.IsZero ((functor 3).obj (TopCat.of (OnePoint E)))) :
    ¬ Limits.IsZero ((functor 3).obj (TopCat.of (OnePoint U))) := by
  intro hU3
  let d := TopCat.ofHom (down hU)
  let u := TopCat.ofHom (up hB)
  let H : TopCat.Homotopy (𝟙 (TopCat.of (OnePoint E))) (d ≫ u) := radialHomotopy hU hB
  have hH := H.congr_homologyMap_singularChainComplexFunctor
    (ModuleCat.of (ZMod 2) (ZMod 2)) 3
  change (functor 3).map (𝟙 (TopCat.of (OnePoint E))) = (functor 3).map (d ≫ u) at hH
  rw [(functor 3).map_id _, (functor 3).map_comp d u,
    hU3.eq_of_tgt ((functor 3).map d) 0, Limits.zero_comp] at hH
  exact h3 ((Limits.IsZero.iff_id_eq_zero _).mpr hH)

theorem top_nonzero {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (h3 : ¬ Limits.IsZero ((functor 3).obj (TopCat.of (OnePoint E)))) :
    ¬ Limits.IsZero ((functor 3).obj (TopCat.of (OnePoint U))) := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU a ha
  let e : E ≃ₜ E := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addRight a)
  let V : Set E := e ⁻¹' U
  have ho : IsOpen V := hU.preimage e.continuous
  have hb : EndpointBall.B ⊆ V := by
    intro x hx
    apply hrU
    have hn := mem_ball_zero_iff.mp hx
    change dist (r • x + a) a < r
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr hn
  let eV : V ≃ₜ U := e.sets rfl
  let iso := (functor 3).mapIso (TopCat.isoOfHomeo (X := TopCat.of (OnePoint V))
    (Y := TopCat.of (OnePoint U)) eV.onePointCongr)
  intro hz
  exact top_nonzero_of_ball ho hb h3 (hz.of_iso iso)

end EndpointRadial


open CategoryTheory AlgebraicTopology Metric

namespace SphereBridge

abbrev F2 := ZMod 2
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev coeff : ModuleCat.{0} F2 := ModuleCat.of F2 F2
abbrev coeffLift : ModuleCat.{0} F2 := ModuleCat.of F2 (ULift.{0} F2)

noncomputable abbrev homologyAt (R : ModuleCat.{0} F2) (X : TopCat.{0}) :=
  ((singularHomologyFunctor (ModuleCat.{0} F2) 3).obj R).obj X

theorem onePoint_homology_nonzero
    (sphereIso : homologyAt coeffLift (TopCat.of (sphere (0 : E4) 1)) ≅ coeffLift) :
    ¬ Limits.IsZero (homologyAt coeff (TopCat.of (OnePoint E3))) := by
  let h : OnePoint E3 ≃ₜ sphere (0 : E4) 1 :=
    onePointEquivSphereOfFinrankEq (by rw [finrank_euclideanSpace_fin]; decide)
  let e : coeffLift ≅ coeff := (ULift.moduleEquiv : ULift.{0} F2 ≃ₗ[F2] F2).toModuleIso
  let F := singularHomologyFunctor (ModuleCat.{0} F2) 3
  let i : homologyAt coeff (TopCat.of (OnePoint E3)) ≅ coeff :=
    (F.mapIso e.symm).app _ ≪≫
    (F.obj coeffLift).mapIso (TopCat.isoOfHomeo (X := TopCat.of (OnePoint E3))
      (Y := TopCat.of (sphere (0 : E4) 1)) h) ≪≫ sphereIso ≪≫ e
  intro hz
  have hsub := ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso i.symm)
  exact one_ne_zero (hsub.elim (1 : F2) 0)

end SphereBridge

end OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4

open OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro U hU hne
  exact EndpointRadial.top_nonzero hU hne
    (SphereBridge.onePoint_homology_nonzero ModTwoSphere.Poincare.Topology.modTwoSphereH3Iso)
