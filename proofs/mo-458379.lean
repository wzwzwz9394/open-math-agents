import OMAStatements.S_mo_458379

/-
下文的奇异链、重心细分和 Lefschetz 不动点定理改编自 Topology by Example
https://github.com/DRMacIver/topology-by-example/tree/f5e71b49762054d3de966afda410cd434c82475e/lean/TopologyByExample/Theorems
使用了 SingularHomologyBase、SingularHomologyHurewicz、SingularHomologySubdivision、
SingularHomologyMayerVietoris、Consolidated/Lefschetz 和 Consolidated/LefschetzPart02。
本文件删去了无关结论，合并命名空间，调整覆盖条件和估计，以便同时控制恒等映射和邻近映射。
Copyright (c) 2026 David R. MacIver. All rights reserved.
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under the Apache License, Version 2.0.
-/

/-!
# Basic singular homology helpers and concrete chain complex

Shared singular homology functoriality, homotopy invariance, and concrete `Finsupp` chain complex.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

namespace TopologyByExample

universe u v

abbrev SingularHomology (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ModuleCat.{u} R :=
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)


/-! ### Basic singular homology helpers and homotopy invariance -/

section BasicHelpers

/-- The singular chain complex of `X` with coefficients in `R : Type`, living in
`ChainComplex (ModuleCat.{u} R) ℕ`. -/
abbrev singularChainComplex (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{u} R)).obj
    (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)

/-- The morphism on singular homology induced by a continuous map `f : C(X, Y)`. -/
def singularHomologyMap (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    SingularHomology R X n ⟶ SingularHomology R Y n :=
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f)

/-- Functoriality on identity: the identity map induces the identity on singular homology. -/
@[simp]
theorem singularHomologyMap_id (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X] (n : ℕ) :
    singularHomologyMap R (ContinuousMap.id X) n = 𝟙 (SingularHomology R X n) :=
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R (ULift.{u} R))).map_id (TopCat.of X)

/-- Functoriality on composition of continuous maps. -/
theorem singularHomologyMap_comp (R : Type) [CommRing R] {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) :
    singularHomologyMap R (g.comp f) n =
      singularHomologyMap R f n ≫ singularHomologyMap R g n :=
  ((singularHomologyFunctor (ModuleCat.{u} R) n).obj
    (ModuleCat.of R (ULift.{u} R))).map_comp (TopCat.ofHom f) (TopCat.ofHom g)

/-- Homotopic continuous maps induce equal morphisms on `SingularHomology`. -/
theorem singularHomologyMap_congr_homotopic (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : f.Homotopic g) (n : ℕ) :
    singularHomologyMap R f n = singularHomologyMap R g n := by
  obtain ⟨H⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H (ModuleCat.of R (ULift.{u} R)) n

/-- A homotopy equivalence induces a linear equivalence on singular homology in every degree. -/
def homotopyEquivSingularHomologyEquiv (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    SingularHomology R X n ≃ₗ[R] SingularHomology R Y n := by
  let iso : SingularHomology R X n ≅ SingularHomology R Y n :=
    { hom := singularHomologyMap R e.toFun n
      inv := singularHomologyMap R e.invFun n
      hom_inv_id := by
        rw [← singularHomologyMap_comp,
          singularHomologyMap_congr_homotopic R e.left_inv n, singularHomologyMap_id]
      inv_hom_id := by
        rw [← singularHomologyMap_comp,
          singularHomologyMap_congr_homotopic R e.right_inv n, singularHomologyMap_id] }
  exact iso.toLinearEquiv

/-- A totally disconnected space has trivial singular homology in every positive degree. -/
theorem totallyDisconnected_singularHomology_subsingleton (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] [TotallyDisconnectedSpace X] {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton (SingularHomology R X n) := by
  have h0 : IsZero (SingularHomology R X n) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} R) n
      (ModuleCat.of R (ULift.{u} R)) (TopCat.of X) (by omega)
  exact ⟨fun a b ↦ by
    have ha : a = 0 := by
      have hid := h0.eq_of_src (𝟙 (SingularHomology R X n)) 0
      simpa using congrArg (fun f : SingularHomology R X n ⟶ _ ↦ f a) hid
    have hb : b = 0 := by
      have hid := h0.eq_of_src (𝟙 (SingularHomology R X n)) 0
      simpa using congrArg (fun f : SingularHomology R X n ⟶ _ ↦ f b) hid
    rw [ha, hb]⟩

/-- A contractible space has trivial singular homology in every positive degree. -/
theorem contractible_singularHomology_subsingleton (R : Type) [CommRing R]
    {X : Type u} [TopologicalSpace X] [ContractibleSpace X] {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton (SingularHomology R X n) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv X (PUnit.{u + 1})
  have : Subsingleton (SingularHomology R (PUnit.{u + 1}) n) :=
    totallyDisconnected_singularHomology_subsingleton R hn
  exact (homotopyEquivSingularHomologyEquiv R e n).toEquiv.subsingleton

end BasicHelpers

/-! ### Concrete `Finsupp` singular chain complex -/

section ConcreteChainComplex

/-- The `i`-th face map `Δ^n → Δ^(n+1)` on standard topological simplices. -/
def stdFaceMap {n : ℕ} (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

/-- The concrete module of singular `n`-chains on `X` with coefficients in `R`, represented as
finitely supported functions from continuous `n`-simplices to `R`. -/
abbrev ConcreteChain (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u :=
  C(stdSimplex ℝ (Fin (n + 1)), X) →₀ R

/-- The boundary linear map `C_{n+1}(X; R) →ₗ[R] C_n(X; R)` on concrete singular chains. -/
def concreteBoundary (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ConcreteChain R X (n + 1) →ₗ[R] ConcreteChain R X n :=
  Finsupp.lsum R fun s ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (s.comp (stdFaceMap i)) (1 : R))

/-- Action of `concreteBoundary` on a single generator `Finsupp.single s r`. -/
@[simp]
theorem concreteBoundary_single (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X]
    (n : ℕ) (s : C(stdSimplex ℝ (Fin (n + 2)), X)) (r : R) :
    concreteBoundary R X n (Finsupp.single s r) =
      ∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (s.comp (stdFaceMap i)) r := by
  simp only [concreteBoundary, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Pushforward of concrete singular chains along a continuous map `f : C(X, Y)`. -/
def concreteMapChain (R : Type) [CommRing R] {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    ConcreteChain R X n →ₗ[R] ConcreteChain R Y n :=
  Finsupp.lmapDomain R R (fun s : C(stdSimplex ℝ (Fin (n + 1)), X) ↦ f.comp s)

/-- Action of `concreteMapChain` on a single generator `Finsupp.single s r`. -/
@[simp]
theorem concreteMapChain_single (R : Type) [CommRing R] {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) (r : R) :
    concreteMapChain R f n (Finsupp.single s r) = Finsupp.single (f.comp s) r :=
  Finsupp.mapDomain_single

/-- Pushforward of concrete singular chains along the identity map is the identity. -/
theorem concreteMapChain_id (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X] (n : ℕ) :
    concreteMapChain R (ContinuousMap.id X) n = LinearMap.id := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp

/-- Functoriality of `concreteMapChain` on composition of continuous maps. -/
theorem concreteMapChain_comp (R : Type) [CommRing R] {X : Type u} {Y : Type v} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) :
    concreteMapChain R (g.comp f) n =
      (concreteMapChain R g n).comp (concreteMapChain R f n) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp [ContinuousMap.comp_assoc]

/-- `concreteMapChain` commutes with the concrete singular boundary operator. -/
theorem concreteBoundary_comp_mapChain (R : Type) [CommRing R] {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    (concreteBoundary R Y n).comp (concreteMapChain R f (n + 1)) =
      (concreteMapChain R f n).comp (concreteBoundary R X n) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, concreteMapChain_single,
    concreteBoundary_single, map_sum, map_smul, ContinuousMap.comp_assoc]

-- Pair the two orders of deleting the same vertices. The remaining face is unchanged,
-- while the sum of the deletion indices changes by one.
/-- Alternating sum of double face compositions vanishes. -/
theorem alternating_faces_cancel (R : Type) [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] (n : ℕ) (f : Fin (n + 3) → Fin (n + 2) → M)
    (h : ∀ i j, f (i.succAbove j) (j.predAbove i) = f i j) :
    ∑ i, (-1 : R) ^ i.val • ∑ j, (-1 : R) ^ j.val • f i j = 0 := by
  simp_rw [Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution (fun p ↦ (p.1.succAbove p.2, p.2.predAbove p.1))
    ?_ (fun p _ he ↦ Fin.succAbove_ne p.1 p.2 (congrArg Prod.fst he))
    (fun _ ↦ Finset.mem_univ _) ?_
  · rintro ⟨i, j⟩
    dsimp only
    rw [h]
    rcases lt_or_ge j.castSucc i with hij | hij
    · rw [Fin.succAbove_of_castSucc_lt _ _ hij, Fin.predAbove_of_castSucc_lt _ _ hij,
        Fin.val_castSucc, Fin.val_pred, show i.val + j.val = j.val + (i.val - 1) + 1 by omega,
        pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
    · rw [Fin.succAbove_of_le_castSucc _ _ hij, Fin.predAbove_of_le_castSucc _ _ hij,
        Fin.val_succ, Fin.coe_castPred, show j.val + 1 + i.val = i.val + j.val + 1 by omega,
        pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
  · exact fun p ↦ Prod.ext (Fin.succAbove_succAbove_predAbove p.1 p.2)
      (Fin.predAbove_predAbove_succAbove p.1 p.2)

/-- The simplicial identity `∂_n ∘ ∂_{n+1} = 0` on concrete singular chains. -/
theorem concreteBoundary_comp_concreteBoundary (R : Type) [CommRing R]
    (X : Type u) [TopologicalSpace X] (n : ℕ) :
    (concreteBoundary R X n).comp (concreteBoundary R X (n + 1)) = 0 := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
    concreteBoundary_single, map_sum, map_smul]
  have hpair : ∀ (i : Fin (n + 3)) (j : Fin (n + 2)),
      (s.comp (stdFaceMap i)).comp (stdFaceMap j) =
        s.comp ⟨stdSimplex.map (i.succAbove ∘ j.succAbove), stdSimplex.continuous_map _⟩ := by
    intro i j
    ext t
    simp [stdFaceMap, stdSimplex.map_comp_apply]
  refine alternating_faces_cancel R n
    (fun i j ↦ Finsupp.single ((s.comp (stdFaceMap i)).comp (stdFaceMap j)) r) ?_
  intro i j
  rw [hpair, hpair]
  have he : (i.succAbove j).succAbove ∘ (j.predAbove i).succAbove =
      i.succAbove ∘ j.succAbove := funext (Fin.succAbove_succAbove_succAbove_predAbove i j)
  simp only [he]

/-- The concrete `Finsupp`-based singular chain complex of `X` with coefficients in `R`. -/
abbrev concreteSingularChainComplex (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} R) ℕ where
  X n := ModuleCat.of R (ConcreteChain R X n)
  d i j :=
    if h : j + 1 = i then
      eqToHom (by rw [h]) ≫ ModuleCat.ofHom (concreteBoundary R X j)
    else 0
  shape i j hij := by
    have hne : ¬ (j + 1 = i) := fun h ↦ hij h
    simp [hne]
  d_comp_d' i j k hij hjk := by
    change j + 1 = i at hij
    change k + 1 = j at hjk
    subst hij
    subst hjk
    simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]
    apply ModuleCat.hom_ext
    exact concreteBoundary_comp_concreteBoundary R X k

/-- The differential `d (n + 1) n` of `concreteSingularChainComplex` is `concreteBoundary`. -/
theorem concreteSingularChainComplex_d_succ (R : Type) [CommRing R]
    (X : Type u) [TopologicalSpace X] (j : ℕ) :
    (concreteSingularChainComplex R X).d (j + 1) j =
      ModuleCat.ofHom (concreteBoundary R X j) := by
  simp [concreteSingularChainComplex]

/-- The morphism of concrete singular chain complexes induced by a continuous map `f : C(X, Y)`. -/
def concreteSingularChainMap (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    concreteSingularChainComplex R X ⟶ concreteSingularChainComplex R Y where
  f n := ModuleCat.ofHom (concreteMapChain R f n)
  comm' i j hij := by
    change j + 1 = i at hij
    subst hij
    rw [concreteSingularChainComplex_d_succ, concreteSingularChainComplex_d_succ]
    apply ModuleCat.hom_ext
    exact concreteBoundary_comp_mapChain R f j


theorem concreteSingularChainMap_f (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    (concreteSingularChainMap R f).f n = ModuleCat.ofHom (concreteMapChain R f n) := rfl

/-- Cofan exhibiting `J →₀ R` as the coproduct of copies of `ULift R` indexed by `J`. -/
abbrev finsuppCofan (R : Type) [CommRing R] (J : Type u) :
    Cofan (fun (_ : J) ↦ ModuleCat.of R (ULift.{u} R)) :=
  Cofan.mk (ModuleCat.of R (J →₀ R)) fun i ↦
    ModuleCat.ofHom ((Finsupp.lsingle i).comp ULift.moduleEquiv.toLinearMap)

/-- The cofan `finsuppCofan R J` is a colimit cofan. -/
def isColimitFinsuppCofan (R : Type) [CommRing R] (J : Type u) :
    IsColimit (finsuppCofan R J) :=
  Cofan.IsColimit.mk (finsuppCofan R J)
    (fun s ↦ ModuleCat.ofHom (Finsupp.lsum R fun i ↦
      (s.inj i).hom.comp ULift.moduleEquiv.symm.toLinearMap))
    (fun s i ↦ by
      apply ModuleCat.hom_ext
      ext ⟨r⟩
      change (Finsupp.lsum R fun j ↦
          (s.inj j).hom.comp ULift.moduleEquiv.symm.toLinearMap) (Finsupp.single i r) =
        (s.inj i).hom (ULift.up r)
      rw [Finsupp.lsum_single]
      rfl)
    (fun s m hm ↦ by
      apply ModuleCat.hom_ext
      refine Finsupp.lhom_ext' fun i ↦ LinearMap.ext fun r ↦ ?_
      have hi := congrArg
        (fun φ : ModuleCat.of R (ULift.{u} R) ⟶ s.pt ↦ φ.hom (ULift.up r)) (hm i)
      rw [ModuleCat.hom_comp] at hi
      change m.hom (Finsupp.single i r) =
        (Finsupp.lsum R fun j ↦
          (s.inj j).hom.comp ULift.moduleEquiv.symm.toLinearMap) (Finsupp.single i r)
      rw [Finsupp.lsum_single]
      exact hi)

/-- Degreewise isomorphism between the Mathlib coproduct of `ULift R` indexed by `J` and
`J →₀ R` in `ModuleCat.{u} R`. -/
def sigmaULiftIsoFinsupp (R : Type) [CommRing R] (J : Type u) :
    (∐ fun (_ : J) ↦ ModuleCat.of R (ULift.{u} R)) ≅ ModuleCat.of R (J →₀ R) :=
  IsColimit.coconePointUniqueUpToIso (coproductIsCoproduct _) (isColimitFinsuppCofan R J)

/-- Evaluation of `sigmaULiftIsoFinsupp.hom` on a coproduct summand generator. -/
@[simp]
theorem sigmaULiftIsoFinsupp_hom_apply (R : Type) [CommRing R] (J : Type u) (i : J) (r : R) :
    (sigmaULiftIsoFinsupp R J).hom
      (Sigma.ι (fun (_ : J) ↦ ModuleCat.of R (ULift.{u} R)) i (ULift.up r)) =
      Finsupp.single i r := by
  have h := congrArg (fun φ : ModuleCat.of R (ULift.{u} R) ⟶ ModuleCat.of R (J →₀ R) ↦
    φ (ULift.up r))
    (IsColimit.comp_coconePointUniqueUpToIso_hom
      (coproductIsCoproduct (fun (_ : J) ↦ ModuleCat.of R (ULift.{u} R)))
      (isColimitFinsuppCofan R J) ⟨i⟩)
  simpa [sigmaULiftIsoFinsupp] using h

/-- Evaluation of `sigmaULiftIsoFinsupp.inv` on a `Finsupp.single` generator. -/
@[simp]
theorem sigmaULiftIsoFinsupp_inv_single (R : Type) [CommRing R] (J : Type u) (i : J) (r : R) :
    (sigmaULiftIsoFinsupp R J).inv (Finsupp.single i r) =
      Sigma.ι (fun (_ : J) ↦ ModuleCat.of R (ULift.{u} R)) i (ULift.up r) := by
  have h := congrArg (sigmaULiftIsoFinsupp R J).inv (sigmaULiftIsoFinsupp_hom_apply R J i r)
  simpa using h.symm

/-- Canonical isomorphism between Mathlib's `singularChainComplex R X` and
`concreteSingularChainComplex R X`. -/
def singularChainComplexIsoConcrete (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    singularChainComplex R X ≅ concreteSingularChainComplex R X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      (sigmaULiftIsoFinsupp R ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)) ≪≫
        LinearEquiv.toModuleIso
          (Finsupp.domLCongr (R := R) (M := R) (TopCat.toSSetObjEquiv (TopCat.of X) _)))
    (fun i j hij ↦ by
      change j + 1 = i at hij
      subst hij
      apply SSet.chainComplex_hom_ext
      intro x
      change (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex x ≫
          ((sigmaULiftIsoFinsupp R _ ≪≫
            LinearEquiv.toModuleIso (Finsupp.domLCongr (R := R) (M := R)
              (TopCat.toSSetObjEquiv (TopCat.of X) _))).hom ≫
            (concreteSingularChainComplex R X).d (j + 1) j) =
        ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex x ≫
          ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of R (ULift.{u} R))).d
            (j + 1) j) ≫
          (sigmaULiftIsoFinsupp R _ ≪≫
            LinearEquiv.toModuleIso (Finsupp.domLCongr (R := R) (M := R)
              (TopCat.toSSetObjEquiv (TopCat.of X) _))).hom
      erw [SSet.ιChainComplex_d, Preadditive.sum_comp, concreteSingularChainComplex_d_succ]
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun ⟨r⟩ ↦ ?_
      simp only [ModuleCat.hom_sum, Iso.trans_hom, LinearEquiv.toModuleIso_hom,
        SSet.ιChainComplex, LinearMap.sum_apply]
      erw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_comp]
      simp only [ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have h1 : ∀ (k : ℕ) (y : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌),
          (sigmaULiftIsoFinsupp R _).hom.hom
            ((Sigma.ι (fun _ ↦ ModuleCat.of R (ULift.{u} R)) y).hom (ULift.up r)) =
            Finsupp.single y r :=
        fun _ y ↦ sigmaULiftIsoFinsupp_hom_apply R _ y r
      erw [h1 (j + 1) x, Finsupp.domLCongr_single, concreteBoundary_single]
      refine Finset.sum_congr (M := ConcreteChain R X j) rfl fun k _ ↦ ?_
      erw [Preadditive.zsmul_comp, ModuleCat.hom_zsmul, ModuleCat.hom_comp, ModuleCat.hom_comp]
      simp only [ModuleCat.hom_ofHom, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      erw [h1 j ((TopCat.toSSet.obj (TopCat.of X)).δ k x), Finsupp.domLCongr_single]
      have hδ : TopCat.toSSetObjEquiv (TopCat.of X) _
          ((TopCat.toSSet.obj (TopCat.of X)).δ k x) =
          (TopCat.toSSetObjEquiv (TopCat.of X) _ x).comp (stdFaceMap k) := by
        ext t
        exact TopCat.toSSetObjEquiv_δ_apply x k t
      rw [hδ, ← Int.cast_smul_eq_zsmul R]
      simp)

/-- Action of `singularChainComplexIsoConcrete` on a single simplex generator. -/
theorem singularChainComplexIsoConcrete_hom_f_ι_apply (R : Type) [CommRing R]
    (X : Type u) [TopologicalSpace X] (n : ℕ)
    (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (r : R) :
    ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex x ≫
      (singularChainComplexIsoConcrete R X).hom.f n).hom (ULift.up r) =
      Finsupp.single (TopCat.toSSetObjEquiv (TopCat.of X) _ x) r := by
  have h1 : (sigmaULiftIsoFinsupp R _).hom.hom
      ((Sigma.ι (fun _ ↦ ModuleCat.of R (ULift.{u} R)) x).hom (ULift.up r)) =
      Finsupp.single x r :=
    sigmaULiftIsoFinsupp_hom_apply R _ x r
  change (Finsupp.domLCongr (R := R) (M := R) (TopCat.toSSetObjEquiv (TopCat.of X) _))
      ((sigmaULiftIsoFinsupp R _).hom.hom
        ((Sigma.ι (fun _ ↦ ModuleCat.of R (ULift.{u} R)) x).hom (ULift.up r))) = _
  rw [h1, Finsupp.domLCongr_single]

/-- Naturality of `singularChainComplexIsoConcrete` with respect to continuous maps. -/
theorem singularChainComplexIsoConcrete_naturality (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    ((singularChainComplexFunctor (ModuleCat.{u} R)).obj
        (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom f) ≫
      (singularChainComplexIsoConcrete R Y).hom =
    (singularChainComplexIsoConcrete R X).hom ≫ concreteSingularChainMap R f := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply SSet.chainComplex_hom_ext
  intro x
  change ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex x ≫
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
        (ModuleCat.of R (ULift.{u} R))).f n) ≫
      ((singularChainComplexIsoConcrete R Y).hom).f n =
    ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex x ≫
      ((singularChainComplexIsoConcrete R X).hom).f n) ≫ (concreteSingularChainMap R f).f n
  rw [SSet.ι_chainComplexMap_f]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun ⟨r⟩ ↦ ?_
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, singularChainComplexIsoConcrete_hom_f_ι_apply,
    singularChainComplexIsoConcrete_hom_f_ι_apply]
  simp only [concreteSingularChainMap_f, ModuleCat.hom_ofHom, concreteMapChain_single]
  rfl

/-- Linear equivalence between `SingularHomology R X n` and the `n`-th homology of
`concreteSingularChainComplex R X`. -/
def singularHomologyIsoConcrete (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X]
    (n : ℕ) :
    SingularHomology R X n ≅ (concreteSingularChainComplex R X).homology n :=
  HomologicalComplex.homologyMapIso (singularChainComplexIsoConcrete R X) n

end ConcreteChainComplex

/-- Weights of a standard face map on the standard simplex. -/
theorem weights_stdFaceMap_apply {n : ℕ} (k : Fin (n + 2))
    (t : stdSimplex ℝ (Fin (n + 1))) (j : Fin (n + 2)) :
    (stdFaceMap k t) j =
      ∑ i : Fin (n + 1), if k.succAbove i = j then t i else 0 := by
  change (stdSimplex.map k.succAbove t) j = _
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

/-- Each barycentric weight coordinate on the standard simplex is continuous. -/
theorem continuous_stdSimplex_weights_apply {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun u : stdSimplex ℝ (Fin (n + 1)) ↦ u i) :=
  (continuous_apply i).comp continuous_subtype_val

/-- Convert a path `γ : Path x y` into a singular `1`-simplex `Δ¹ → X`. -/
def pathToSimplex {X : Type u} [TopologicalSpace X] {x y : X} (γ : Path x y) :
    C(stdSimplex ℝ (Fin 2), X) :=
  γ.toContinuousMap.comp ⟨_, stdSimplexHomeomorphUnitInterval.continuous⟩

/-- The constant singular `n`-simplex at a point `x : X`. -/
def constSimplex {X : Type u} [TopologicalSpace X] (n : ℕ) (x : X) :
    C(stdSimplex ℝ (Fin (n + 1)), X) :=
  ContinuousMap.const _ x

/-- Inclusion `U → X` as a continuous map. -/
def mvInclUToX {X : Type u} [TopologicalSpace X] (U : Set X) : C((U : Set X), X) :=
  ⟨Subtype.val, continuous_subtype_val⟩


end TopologyByExample
end
/-!
# Barycentric subdivision and small singular chains

Barycentric subdivision, chain homotopy, and the `{U, V}`-small chains quasi-isomorphism.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Function CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

namespace TopologyByExample

universe u v

/-! ### Barycentric subdivision and the small-chains theorem -/

section BarycentricSubdivision

/-- The underlying function of an affine `n`-simplex in `Δ^m` determined by vertices `w`. -/
def affineSimplexFun {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (t : stdSimplex ℝ (Fin (n + 1))) : stdSimplex ℝ (Fin (m + 1)) :=
  ⟨fun j ↦ ∑ i, t i * w i j, fun j ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (stdSimplex.zero_le t i) (stdSimplex.zero_le (w i) j), by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, stdSimplex.sum_eq_one, mul_one]
      exact stdSimplex.sum_eq_one t⟩

/-- The affine `n`-simplex `Δ^n → Δ^m` sending vertex `i` to `w i`. -/
def affineSimplex {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (m + 1))) where
  toFun := affineSimplexFun w
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun j ↦ continuous_finsetSum _ fun i _ ↦
      (continuous_stdSimplex_weights_apply i).mul continuous_const

/-- Coordinate weights of an affine simplex `affineSimplex w t`. -/
@[simp]
theorem affineSimplex_weights_apply {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (t : stdSimplex ℝ (Fin (n + 1))) (j : Fin (m + 1)) :
    (affineSimplex w t) j = ∑ i : Fin (n + 1), t i * (w i) j := by
  rfl

/-- Evaluating `affineSimplex w` at the `i`-th vertex gives `w i`. -/
@[simp]
theorem affineSimplex_single {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (k : Fin (n + 1)) :
    affineSimplex w (stdSimplex.vertex k) = w k := by
  ext j
  rw [affineSimplex_weights_apply]
  simp only [stdSimplex.vertex_coe, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The affine simplex spanned by the standard vertices of `Δ^n` is the identity map. -/
@[simp]
theorem affineSimplex_stdVertex (n : ℕ) :
    affineSimplex (stdSimplex.vertex : Fin (n + 1) → stdSimplex ℝ (Fin (n + 1))) =
      ContinuousMap.id _ := by
  ext t j
  rw [affineSimplex_weights_apply]
  simp only [stdSimplex.vertex_coe, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ContinuousMap.id_apply]

/-- Precomposing an affine simplex with `stdFaceMap i` restricts its vertices via `i.succAbove`. -/
theorem affineSimplex_comp_stdFaceMap {m n : ℕ} (w : Fin (n + 2) → stdSimplex ℝ (Fin (m + 1)))
    (k : Fin (n + 2)) :
    (affineSimplex w).comp (stdFaceMap k) = affineSimplex (w ∘ k.succAbove) := by
  ext t j
  simp only [ContinuousMap.comp_apply, affineSimplex_weights_apply, Function.comp_apply]
  simp_rw [weights_stdFaceMap_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Composition of two affine simplices is the affine simplex on the image vertices. -/
theorem affineSimplex_comp_affineSimplex {m n p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1)))
    (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) :
    (affineSimplex u).comp (affineSimplex w) = affineSimplex (fun i ↦ affineSimplex u (w i)) := by
  ext t j
  simp only [ContinuousMap.comp_apply, affineSimplex_weights_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The barycenter of an affine `n`-simplex with vertices `w : Fin (n + 1) → Δ^m`. -/
def barycenterOf {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) :
    stdSimplex ℝ (Fin (m + 1)) :=
  affineSimplex w stdSimplex.barycenter

/-- Coordinate weights of the barycenter `barycenterOf w`. -/
theorem barycenterOf_weights_apply {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (j : Fin (m + 1)) :
    (barycenterOf w) j = ((n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1), (w i) j := by
  rw [barycenterOf, affineSimplex_weights_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (↑(Fintype.card (Fin (n + 1))) : ℝ)⁻¹ * _ = _
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]

/-- Affine maps commute with taking barycenters. -/
theorem affineSimplex_barycenterOf {m n p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1)))
    (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) :
    affineSimplex u (barycenterOf w) = barycenterOf (fun i ↦ affineSimplex u (w i)) := by
  have h := ContinuousMap.congr_fun (affineSimplex_comp_affineSimplex u w) stdSimplex.barycenter
  exact h

/-- Formal affine `n`-chains inside `Δ^m` with coefficients in `R`. -/
abbrev AffineChain (R : Type) [CommRing R] (m n : ℕ) : Type :=
  (Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) →₀ R

/-- Boundary map on formal affine chains in `Δ^m`. -/
def affineBoundary (R : Type) [CommRing R] (m n : ℕ) :
    AffineChain R m (n + 1) →ₗ[R] AffineChain R m n :=
  Finsupp.lsum R fun w ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (w ∘ i.succAbove) (1 : R))

/-- Action of `affineBoundary` on a single formal affine simplex. -/
@[simp]
theorem affineBoundary_single (R : Type) [CommRing R] (m n : ℕ)
    (w : Fin (n + 2) → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    affineBoundary R m n (Finsupp.single w r) =
      ∑ i : Fin (n + 2), (-1 : R) ^ i.val • Finsupp.single (w ∘ i.succAbove) r := by
  simp only [affineBoundary, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Simplicial identity `∂_L ∘ ∂_L = 0` on formal affine chains. -/
theorem affineBoundary_comp_affineBoundary (R : Type) [CommRing R] (m n : ℕ) :
    (affineBoundary R m n).comp (affineBoundary R m (n + 1)) = 0 := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
    affineBoundary_single, map_sum, map_smul]
  refine alternating_faces_cancel R n
    (fun i j ↦ Finsupp.single ((w ∘ i.succAbove) ∘ j.succAbove) r) ?_
  intro i j
  exact congrArg (fun g ↦ Finsupp.single (w ∘ g) r)
    (funext (Fin.succAbove_succAbove_succAbove_predAbove i j))

/-- Realize formal affine chains in `Δ^m` as concrete singular chains in `Δ^m`. -/
def evalAffine (R : Type) [CommRing R] (m n : ℕ) :
    AffineChain R m n →ₗ[R] ConcreteChain R (stdSimplex ℝ (Fin (m + 1))) n :=
  Finsupp.lmapDomain R R (affineSimplex (m := m) (n := n))

/-- Action of `evalAffine` on a single formal affine simplex. -/
@[simp]
theorem evalAffine_single (R : Type) [CommRing R] (m n : ℕ)
    (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    evalAffine R m n (Finsupp.single w r) = Finsupp.single (affineSimplex w) r :=
  Finsupp.mapDomain_single

/-- `evalAffine` is a chain map from formal affine chains to concrete singular chains. -/
theorem concreteBoundary_comp_evalAffine (R : Type) [CommRing R] (m n : ℕ) :
    (concreteBoundary R (stdSimplex ℝ (Fin (m + 1))) n).comp (evalAffine R m (n + 1)) =
      (evalAffine R m n).comp (affineBoundary R m n) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, evalAffine_single,
    concreteBoundary_single, affineBoundary_single, map_sum, map_smul,
    affineSimplex_comp_stdFaceMap]

/-- Pushforward of formal affine chains along an affine map `affineSimplex u : Δ^m → Δ^p`. -/
def pushAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1))) (n : ℕ) :
    AffineChain R m n →ₗ[R] AffineChain R p n :=
  Finsupp.lmapDomain R R (fun w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)) ↦
    fun i ↦ affineSimplex u (w i))

/-- Action of `pushAff` on a single formal affine simplex. -/
@[simp]
theorem pushAff_single (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1))) (n : ℕ)
    (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    pushAff R u n (Finsupp.single w r) =
      Finsupp.single (fun i ↦ affineSimplex u (w i)) r :=
  Finsupp.mapDomain_single

/-- `evalAffine` intertwines `pushAff u` with `concreteMapChain (affineSimplex u)`. -/
theorem evalAffine_comp_pushAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1))) (n : ℕ) :
    (evalAffine R p n).comp (pushAff R u n) =
      (concreteMapChain R (affineSimplex u) n).comp (evalAffine R m n) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, pushAff_single, evalAffine_single,
    concreteMapChain_single, affineSimplex_comp_affineSimplex]

/-- `pushAff` commutes with `affineBoundary`. -/
theorem affineBoundary_comp_pushAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1))) (n : ℕ) :
    (affineBoundary R p n).comp (pushAff R u (n + 1)) =
      (pushAff R u n).comp (affineBoundary R m n) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, pushAff_single, affineBoundary_single,
    map_sum, map_smul]
  rfl

/-- Cone operator on formal affine chains in `Δ^m`, prepending vertex `b : Δ^m`. -/
def coneAff (R : Type) [CommRing R] (m : ℕ) (b : stdSimplex ℝ (Fin (m + 1))) (n : ℕ) :
    AffineChain R m n →ₗ[R] AffineChain R m (n + 1) :=
  Finsupp.lmapDomain R R (fun w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)) ↦ Fin.cons b w)

/-- Action of `coneAff` on a single formal affine simplex. -/
@[simp]
theorem coneAff_single (R : Type) [CommRing R] (m : ℕ)
    (b : stdSimplex ℝ (Fin (m + 1))) (n : ℕ)
    (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    coneAff R m b n (Finsupp.single w r) = Finsupp.single (Fin.cons b w) r :=
  Finsupp.mapDomain_single

/-- `pushAff` commutes with the affine cone operator `coneAff`. -/
theorem pushAff_comp_coneAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1)))
    (b : stdSimplex ℝ (Fin (m + 1))) (n : ℕ) :
    (pushAff R u (n + 1)).comp (coneAff R m b n) =
      (coneAff R p (affineSimplex u b) n).comp (pushAff R u n) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, coneAff_single, pushAff_single]
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

/-- Augmentation on formal affine `0`-chains. -/
def affineAug (R : Type) [CommRing R] (m : ℕ) : AffineChain R m 0 →ₗ[R] R :=
  Finsupp.lsum R fun _ ↦ LinearMap.id

/-- Action of `affineAug` on a single `0`-simplex. -/
@[simp]
theorem affineAug_single (R : Type) [CommRing R] (m : ℕ)
    (w : Fin 1 → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    affineAug R m (Finsupp.single w r) = r := by
  simp only [affineAug, Nat.reduceAdd, Finsupp.coe_lsum, LinearMap.id_coe, id_eq,
      Finsupp.sum_single_index]

/-- The augmentation `affineAug` vanishes on `1`-boundaries. -/
theorem affineAug_comp_affineBoundary (R : Type) [CommRing R] (m : ℕ) :
    (affineAug R m).comp (affineBoundary R m 0) = 0 := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
  simp only [Nat.reduceAdd, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      affineBoundary_single, Finsupp.smul_single, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
      Fin.succAbove_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul, Nat.mod_succ,
      pow_one, neg_mul, Finsupp.single_neg, map_add, affineAug_single, map_neg, add_neg_cancel,
      LinearMap.zero_comp, LinearMap.zero_apply]

/-- Boundary of a cone over an affine `0`-chain. -/
theorem affineBoundary_zero_coneAff (R : Type) [CommRing R] (m : ℕ)
    (b : stdSimplex ℝ (Fin (m + 1))) (c : AffineChain R m 0) :
    affineBoundary R m 0 (coneAff R m b 0 c) =
      c - affineAug R m c • Finsupp.single (fun _ : Fin 1 ↦ b) (1 : R) := by
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy ↦ by
    simp only [map_add, hx, hy, add_smul]
    abel) fun w r ↦ ?_
  rw [coneAff_single, affineBoundary_single, Fin.sum_univ_two, affineAug_single]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, ← sub_eq_add_neg,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  have h0 : Fin.cons b w ∘ (0 : Fin 2).succAbove = w := by
    funext i; fin_cases i; rfl
  have h1 : Fin.cons b w ∘ (1 : Fin 2).succAbove = fun _ ↦ b := by
    funext i; fin_cases i; rfl
  rw [h0, h1]

/-- Boundary of a cone over an affine `(n + 1)`-chain. -/
theorem affineBoundary_succ_coneAff (R : Type) [CommRing R] (m : ℕ)
    (b : stdSimplex ℝ (Fin (m + 1))) (n : ℕ) (c : AffineChain R m (n + 1)) :
    affineBoundary R m (n + 1) (coneAff R m b (n + 1) c) =
      c - coneAff R m b n (affineBoundary R m n c) := by
  refine Finsupp.induction_linear c (by simp only [map_zero, sub_self]) (fun x y hx hy ↦ by
    simp only [map_add, hx, hy]
    abel) fun w r ↦ ?_
  rw [coneAff_single, affineBoundary_single, Fin.sum_univ_succ, affineBoundary_single, map_sum]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, map_smul, coneAff_single, ← sub_eq_add_neg]
  have h0 : Fin.cons b w ∘ (0 : Fin (n + 3)).succAbove = w := by
    funext i; simp only [Fin.succAbove_zero, Function.comp_apply, Fin.cons_succ]
  have hs : ∀ j : Fin (n + 2),
      Fin.cons b w ∘ j.succ.succAbove = Fin.cons b (w ∘ j.succAbove) := by
    intro j
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [Function.comp_apply, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
        Fin.succAbove_ne_zero_zero, Fin.cons_zero]
    · intro k
      simp only [Function.comp_apply, Fin.cons_succ]
      have hsub : j.succ.succAbove k.succ = (j.succAbove k).succ := by
        simp only [Fin.succAbove]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 (Fin.castSucc_lt_iff_succ_le.mpr (by
            have := Fin.lt_def.mp h1; simp [Fin.le_def] at *; omega))
        · exfalso; exact h1 (by
            have := Fin.lt_def.mp h2; simp [Fin.lt_def] at *; omega)
        · rfl
      rw [hsub, Fin.cons_succ]
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hs j]

/-- Helper: support of a finite sum of `Finsupp`s is contained in the union of their supports. -/
private theorem mem_support_finset_sum {α ι M : Type*} [AddCommMonoid M]
    {S : Finset ι} {f : ι → α →₀ M} {x : α} (hx : x ∈ (∑ i ∈ S, f i).support) :
    ∃ i ∈ S, x ∈ (f i).support := by
  by_contra h
  push Not at h
  have h0 : (∑ i ∈ S, f i) x = 0 := by
    rw [Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_zero]
    intro i hi
    exact Finsupp.notMem_support_iff.mp (h i hi)
  exact Finsupp.mem_support_iff.mp hx h0

/-- Barycentric subdivision on formal affine chains in `Δ^m`, defined recursively on degree. -/
def sdAff (R : Type) [CommRing R] (m : ℕ) :
    ∀ n : ℕ, AffineChain R m n →ₗ[R] AffineChain R m n :=
  fun n ↦ match n with
  | 0 => LinearMap.id
  | n + 1 =>
      Finsupp.lsum R fun w ↦
        LinearMap.smulRight (LinearMap.id (R := R) (M := R))
          (coneAff R m (barycenterOf w) n (sdAff R m n (affineBoundary R m n (Finsupp.single w 1))))

/-- In degree `0`, formal barycentric subdivision is the identity. -/
@[simp]
theorem sdAff_zero (R : Type) [CommRing R] (m : ℕ) :
    sdAff R m 0 = LinearMap.id := rfl

/-- Recursive formula for `sdAff` on a single `(n + 1)`-simplex. -/
theorem sdAff_succ_single (R : Type) [CommRing R] (m n : ℕ)
    (w : Fin (n + 2) → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    sdAff R m (n + 1) (Finsupp.single w r) =
      r • coneAff R m (barycenterOf w) n
        (sdAff R m n (affineBoundary R m n (Finsupp.single w 1))) := by
  simp only [sdAff, affineBoundary_single, Finsupp.smul_single, smul_eq_mul, mul_one, map_sum,
      Finsupp.coe_lsum, LinearMap.coe_smulRight, LinearMap.id_coe, id_eq, zero_smul,
      Finsupp.sum_single_index]

/-- Barycentric subdivision on affine chains is a chain map. -/
theorem affineBoundary_comp_sdAff (R : Type) [CommRing R] (m : ℕ) (n : ℕ) :
    (affineBoundary R m n).comp (sdAff R m (n + 1)) =
      (sdAff R m n).comp (affineBoundary R m n) := by
  induction n with
  | zero =>
      refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdAff_succ_single, sdAff_zero,
        LinearMap.id_apply, map_smul, affineBoundary_zero_coneAff]
      have haug : affineAug R m (affineBoundary R m 0 (Finsupp.single w 1)) = 0 :=
        LinearMap.congr_fun (affineAug_comp_affineBoundary R m) (Finsupp.single w 1)
      rw [haug, zero_smul, sub_zero, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  | succ n ih =>
      refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdAff_succ_single, map_smul,
        affineBoundary_succ_coneAff]
      have hdd : affineBoundary R m n (sdAff R m (n + 1)
          (affineBoundary R m (n + 1) (Finsupp.single w 1))) = 0 := by
        have h1 := LinearMap.congr_fun ih (affineBoundary R m (n + 1) (Finsupp.single w 1))
        have h2 := LinearMap.congr_fun
          (affineBoundary_comp_affineBoundary R m n) (Finsupp.single w 1)
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2
        rw [h1, h2, map_zero]
      rw [hdd, map_zero, sub_zero, ← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul,
        mul_one]

/-- Barycentric subdivision on affine chains is natural with respect to affine maps. -/
theorem pushAff_comp_sdAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1))) (n : ℕ) :
    (pushAff R u n).comp (sdAff R m n) = (sdAff R p n).comp (pushAff R u n) := by
  induction n with
  | zero =>
      simp only [Nat.reduceAdd, sdAff, LinearMap.comp_id, LinearMap.id_comp]
  | succ n ih =>
      refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdAff_succ_single, pushAff_single,
        map_smul]
      congr 1
      have h1 := LinearMap.congr_fun (pushAff_comp_coneAff R u (barycenterOf w) n)
        (sdAff R m n (affineBoundary R m n (Finsupp.single w 1)))
      have h2 := LinearMap.congr_fun ih (affineBoundary R m n (Finsupp.single w 1))
      have h3 := LinearMap.congr_fun (affineBoundary_comp_pushAff R u n) (Finsupp.single w 1)
      simp only [LinearMap.comp_apply, pushAff_single] at h1 h2 h3
      rw [h1, h2, ← h3, affineSimplex_barycenterOf]

/-- Chain homotopy operator `T_aff : LC_n(Δ^m) → LC_{n+1}(Δ^m)` satisfying
`∂_L T_aff + T_aff ∂_L = id - sdAff`. -/
def homotopyAff (R : Type) [CommRing R] (m : ℕ) :
    ∀ n : ℕ, AffineChain R m n →ₗ[R] AffineChain R m (n + 1) :=
  fun n ↦ match n with
  | 0 => 0
  | n + 1 =>
      Finsupp.lsum R fun w ↦
        LinearMap.smulRight (LinearMap.id (R := R) (M := R))
          (coneAff R m (barycenterOf w) (n + 1)
            (Finsupp.single w 1 - sdAff R m (n + 1) (Finsupp.single w 1) -
              homotopyAff R m n (affineBoundary R m n (Finsupp.single w 1))))

/-- Recursive formula for `homotopyAff` on a single `(n + 1)`-simplex. -/
theorem homotopyAff_succ_single (R : Type) [CommRing R] (m n : ℕ)
    (w : Fin (n + 2) → stdSimplex ℝ (Fin (m + 1))) (r : R) :
    homotopyAff R m (n + 1) (Finsupp.single w r) =
      r • coneAff R m (barycenterOf w) (n + 1)
        (Finsupp.single w 1 - sdAff R m (n + 1) (Finsupp.single w 1) -
          homotopyAff R m n (affineBoundary R m n (Finsupp.single w 1))) := by
  simp only [homotopyAff, affineBoundary_single, Finsupp.smul_single, smul_eq_mul, mul_one,
      map_sum, map_sub, coneAff_single, Finsupp.coe_lsum, LinearMap.coe_smulRight,
      LinearMap.id_coe, id_eq, zero_smul, Finsupp.sum_single_index]

/-- Chain homotopy identity `∂_L T_aff + T_aff ∂_L = id - sdAff` on affine chains. -/
theorem homotopyAff_identity (R : Type) [CommRing R] (m : ℕ) (n : ℕ) :
    (affineBoundary R m (n + 1)).comp (homotopyAff R m (n + 1)) +
      (homotopyAff R m n).comp (affineBoundary R m n) =
    LinearMap.id - sdAff R m (n + 1) := by
  induction n with
  | zero =>
      refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, Finsupp.lsingle_apply]
      rw [homotopyAff_succ_single]
      have h0_zero : homotopyAff R m 0 = 0 := rfl
      rw [h0_zero, LinearMap.zero_apply, LinearMap.zero_apply, add_zero, sub_zero, map_smul,
        affineBoundary_succ_coneAff]
      have h0 :
          affineBoundary R m 0 (Finsupp.single w 1 - sdAff R m 1 (Finsupp.single w 1)) = 0 := by
        rw [map_sub]
        have hsd := LinearMap.congr_fun (affineBoundary_comp_sdAff R m 0) (Finsupp.single w 1)
        simp only [LinearMap.comp_apply, sdAff_zero, LinearMap.id_apply] at hsd
        rw [hsd, sub_self]
      rw [h0, map_zero, sub_zero, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one,
        ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  | succ n ih =>
      refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, Finsupp.lsingle_apply, homotopyAff_succ_single, map_smul,
        affineBoundary_succ_coneAff]
      have hinner : affineBoundary R m (n + 1)
          (Finsupp.single w 1 - sdAff R m (n + 2) (Finsupp.single w 1) -
            homotopyAff R m (n + 1) (affineBoundary R m (n + 1) (Finsupp.single w 1))) = 0 := by
        rw [map_sub, map_sub]
        have hsd := LinearMap.congr_fun (affineBoundary_comp_sdAff R m (n + 1)) (Finsupp.single w 1)
        have hih := LinearMap.congr_fun ih (affineBoundary R m (n + 1) (Finsupp.single w 1))
        have hdd := LinearMap.congr_fun (affineBoundary_comp_affineBoundary R m n)
          (Finsupp.single w 1)
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.id_apply, LinearMap.zero_apply] at hsd hih hdd
        rw [hdd, map_zero, add_zero] at hih
        rw [hsd, hih, sub_self]
      rw [hinner, map_zero, sub_zero, smul_sub, smul_sub]
      have hr1 : r • Finsupp.single w (1 : R) = Finsupp.single w r := by simp only [
          Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [← map_smul, ← map_smul, ← map_smul, hr1]
      abel

/-- Naturality of `homotopyAff` under affine maps. -/
theorem pushAff_comp_homotopyAff (R : Type) [CommRing R] {m p : ℕ}
    (u : Fin (m + 1) → stdSimplex ℝ (Fin (p + 1))) (n : ℕ) :
    (pushAff R u (n + 1)).comp (homotopyAff R m n) =
      (homotopyAff R p n).comp (pushAff R u n) := by
  induction n with
  | zero =>
      simp only [Nat.reduceAdd, homotopyAff, LinearMap.comp_zero, LinearMap.zero_comp]
  | succ n ih =>
      refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext fun r ↦ ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, homotopyAff_succ_single,
        pushAff_single, map_smul]
      congr 1
      have h1 := LinearMap.congr_fun (pushAff_comp_coneAff R u (barycenterOf w) (n + 1))
        (Finsupp.single w 1 - sdAff R m (n + 1) (Finsupp.single w 1) -
          homotopyAff R m n (affineBoundary R m n (Finsupp.single w 1)))
      have hsd := LinearMap.congr_fun (pushAff_comp_sdAff R u (n + 1)) (Finsupp.single w 1)
      have hih := LinearMap.congr_fun ih (affineBoundary R m n (Finsupp.single w 1))
      have hbd := LinearMap.congr_fun (affineBoundary_comp_pushAff R u n) (Finsupp.single w 1)
      simp only [LinearMap.comp_apply, pushAff_single] at h1 hsd hih hbd
      rw [h1, map_sub (pushAff R u (n + 1)), map_sub (pushAff R u (n + 1)), pushAff_single, hsd,
        hih, ← hbd, affineSimplex_barycenterOf]

/-! #### Mesh shrinking under barycentric subdivision -/

/-- Sup-norm distance between two points of `Δ^m` via their weight vectors in
`Fin (m + 1) → ℝ`. -/
def simplexDist {m : ℕ} (x y : stdSimplex ℝ (Fin (m + 1))) : ℝ :=
  dist (fun j ↦ x j) (fun j ↦ y j)

/-- Characterization of `simplexDist x y ≤ d` by coordinatewise weight differences. -/
theorem simplexDist_le_iff {m : ℕ} {x y : stdSimplex ℝ (Fin (m + 1))} {d : ℝ} (hd : 0 ≤ d) :
    simplexDist x y ≤ d ↔ ∀ j : Fin (m + 1), |x j - y j| ≤ d := by
  simp only [simplexDist, dist_pi_le_iff hd, Real.dist_eq]

/-- An affine `n`-simplex with vertices `w` has mesh at most `d` if all pairwise vertex distances
are at most `d`. -/
def HasMesh {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))) (d : ℝ) : Prop :=
  ∀ i j : Fin (n + 1), simplexDist (w i) (w j) ≤ d

/-- `p` lies in the convex hull of the vertices `w`. -/
def InSimplexHull {m n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1)))
    (p : stdSimplex ℝ (Fin (m + 1))) : Prop :=
  ∃ t : stdSimplex ℝ (Fin (n + 1)), affineSimplex w t = p

/-- Any point of an affine simplex of mesh `d` lies within distance `d` of every vertex. -/
theorem simplexDist_affineSimplex_le {m n : ℕ} {w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))}
    {d : ℝ} (hd : 0 ≤ d) (hw : HasMesh w d) (t₁ t₂ : stdSimplex ℝ (Fin (n + 1))) :
    simplexDist (affineSimplex w t₁) (affineSimplex w t₂) ≤ d := by
  rw [simplexDist_le_iff hd]
  intro k
  rw [affineSimplex_weights_apply, affineSimplex_weights_apply]
  have hdiff :
      (∑ i : Fin (n + 1), t₁ i * (w i) k) -
        (∑ j : Fin (n + 1), t₂ j * (w j) k) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (t₁ i * t₂ j) * ((w i) k - (w j) k) := by
    have h1 : ∑ i : Fin (n + 1), t₁ i * (w i) k =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (t₁ i * t₂ j) * (w i) k := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have htot := stdSimplex.sum_eq_one t₂
      calc t₁ i * (w i) k
          = (t₁ i * (∑ j, t₂ j)) * (w i) k := by rw [htot, mul_one]
        _ = ∑ j, (t₁ i * t₂ j) * (w i) k := by
            rw [Finset.mul_sum, Finset.sum_mul]
    have h2 : ∑ j : Fin (n + 1), t₂ j * (w j) k =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (t₁ i * t₂ j) * (w j) k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have htot := stdSimplex.sum_eq_one t₁
      calc t₂ j * (w j) k
          = ((∑ i, t₁ i) * t₂ j) * (w j) k := by rw [htot, one_mul]
        _ = ∑ i, (t₁ i * t₂ j) * (w j) k := by
            rw [Finset.sum_mul, Finset.sum_mul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdiff]
  calc |∑ i, ∑ j, (t₁ i * t₂ j) * ((w i) k - (w j) k)|
      ≤ ∑ i, |∑ j, (t₁ i * t₂ j) * ((w i) k - (w j) k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |(t₁ i * t₂ j) * ((w i) k - (w j) k)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, (t₁ i * t₂ j) * d := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (stdSimplex.zero_le t₁ i) (stdSimplex.zero_le t₂ j))]
        exact mul_le_mul_of_nonneg_left ((simplexDist_le_iff hd).mp (hw i j) k)
          (mul_nonneg (stdSimplex.zero_le t₁ i) (stdSimplex.zero_le t₂ j))
    _ = d := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, stdSimplex.sum_eq_one t₂, mul_one,
          stdSimplex.sum_eq_one t₁, one_mul]

/-- Distance from the barycenter of an `n`-simplex of mesh `d` to any vertex is at most
`(n / (n + 1)) * d`. -/
theorem simplexDist_barycenterOf_le {m n : ℕ} {w : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))}
    {d : ℝ} (hd : 0 ≤ d) (hw : HasMesh w d) {p : stdSimplex ℝ (Fin (m + 1))}
    (hp : InSimplexHull w p) :
    simplexDist (barycenterOf w) p ≤ ((n : ℝ) / (n + 1 : ℝ)) * d := by
  have hfrac_nonneg : 0 ≤ ((n : ℝ) / (n + 1 : ℝ)) * d :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg n) (by positivity)) hd
  -- First prove the bound for every vertex `w i`.
  have hvertex : ∀ i : Fin (n + 1),
      simplexDist (barycenterOf w) (w i) ≤ ((n : ℝ) / (n + 1 : ℝ)) * d := by
    intro i
    rw [simplexDist_le_iff hfrac_nonneg]
    intro k
    rw [barycenterOf_weights_apply]
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hdiff :
        (n + 1 : ℝ)⁻¹ * (∑ j : Fin (n + 1), (w j) k) - (w i) k =
        (n + 1 : ℝ)⁻¹ *
          ∑ j ∈ Finset.univ.erase i, ((w j) k - (w i) k) := by
      have hcard : (∑ _ : Fin (n + 1), (w i) k) = (n + 1 : ℝ) * (w i) k := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
      have hsum_sub :
          (∑ j : Fin (n + 1), (w j) k) - (n + 1 : ℝ) * (w i) k =
          ∑ j ∈ Finset.univ.erase i, ((w j) k - (w i) k) := by
        rw [← hcard, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          sub_self, zero_add]
      rw [← hsum_sub, mul_sub, inv_mul_cancel_left₀ (ne_of_gt hpos)]
    rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))]
    calc (n + 1 : ℝ)⁻¹ * |∑ j ∈ Finset.univ.erase i, ((w j) k - (w i) k)|
        ≤ (n + 1 : ℝ)⁻¹ *
            ∑ j ∈ Finset.univ.erase i, |(w j) k - (w i) k| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (n + 1 : ℝ)⁻¹ * ∑ _ ∈ Finset.univ.erase i, d := by
          gcongr with j _
          exact (simplexDist_le_iff hd).mp (hw j i) k
      _ = ((n : ℝ) / (n + 1 : ℝ)) * d := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, div_eq_inv_mul]
          ring
  rcases hp with ⟨t, rfl⟩
  rw [simplexDist_le_iff hfrac_nonneg]
  intro k
  rw [affineSimplex_weights_apply]
  have hdiff :
      (barycenterOf w) k - (∑ i : Fin (n + 1), t i * (w i) k) =
      ∑ i : Fin (n + 1), t i * ((barycenterOf w) k - (w i) k) := by
    have h1 : (barycenterOf w) k =
        ∑ i : Fin (n + 1), t i * (barycenterOf w) k := by
      rw [← Finset.sum_mul, stdSimplex.sum_eq_one t, one_mul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hdiff]
  calc |∑ i, t i * ((barycenterOf w) k - (w i) k)|
      ≤ ∑ i, |t i * ((barycenterOf w) k - (w i) k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, t i * (((n : ℝ) / (n + 1 : ℝ)) * d) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (stdSimplex.zero_le t i)]
        exact mul_le_mul_of_nonneg_left ((simplexDist_le_iff hfrac_nonneg).mp (hvertex i) k)
          (stdSimplex.zero_le t i)
    _ = ((n : ℝ) / (n + 1 : ℝ)) * d := by
        rw [← Finset.sum_mul, stdSimplex.sum_eq_one t, one_mul]

/-- Every simplex in the support of `sdAff R m n (single w 1)` has all vertices in the convex hull
of `w` and mesh shrunk by `n / (n + 1)`. -/
theorem sdAff_support_props (R : Type) [CommRing R] (m : ℕ) (n : ℕ) :
    ∀ (w u : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))),
      u ∈ (sdAff R m n (Finsupp.single w 1)).support →
      (∀ a : Fin (n + 1), InSimplexHull w (u a)) ∧
      (∀ d : ℝ, 0 ≤ d → HasMesh w d → HasMesh u (((n : ℝ) / (n + 1 : ℝ)) * d)) := by
  induction n with
  | zero =>
      intro w u hu
      simp only [sdAff_zero, LinearMap.id_apply] at hu
      have hwu : w = u := by
        by_contra hne
        have : (Finsupp.single w (1 : R)) u = 0 := Finsupp.single_eq_of_ne (Ne.symm hne)
        exact Finsupp.mem_support_iff.mp hu this
      subst hwu
      refine ⟨fun a ↦ ⟨stdSimplex.vertex a, affineSimplex_single w a⟩, fun d _ _ i j ↦ ?_⟩
      fin_cases i; fin_cases j
      simp only [simplexDist, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, dist_self,
          CharP.cast_eq_zero, zero_add, div_one, zero_mul, Std.le_refl]
  | succ n ih =>
      intro w u hu
      classical
      rw [sdAff_succ_single, one_smul, affineBoundary_single, map_sum, map_sum] at hu
      obtain ⟨k, _, hk⟩ := mem_support_finset_sum hu
      rw [map_smul, map_smul] at hk
      have hk' := Finsupp.support_smul hk
      change u ∈ (Finsupp.mapDomain (Fin.cons (barycenterOf w))
        (sdAff R m n (Finsupp.single (w ∘ k.succAbove) 1))).support at hk'
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hk')
      have ih' := ih (w ∘ k.succAbove) u' hu'
      have hface_hull : ∀ p, InSimplexHull (w ∘ k.succAbove) p → InSimplexHull w p := by
        rintro p ⟨t, rfl⟩
        refine ⟨stdFaceMap k t, ?_⟩
        exact ContinuousMap.congr_fun (affineSimplex_comp_stdFaceMap w k) t
      refine ⟨fun a ↦ ?_, fun d hd hw i j ↦ ?_⟩
      · refine Fin.cases ?_ ?_ a
        · exact ⟨stdSimplex.barycenter, rfl⟩
        · intro a'
          exact hface_hull (u' a') (ih'.1 a')
      · have hface_mesh : HasMesh (w ∘ k.succAbove) d :=
          fun a b ↦ hw (k.succAbove a) (k.succAbove b)
        have hfrac :
            (n : ℝ) / (n + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1 : ℝ) := by
          push_cast
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
        · simp only [Fin.cons_zero, simplexDist, dist_self]
          positivity
        · intro j'
          simpa only [Fin.cons_zero, Fin.cons_succ, Nat.cast_add, Nat.cast_one,
              ge_iff_le] using simplexDist_barycenterOf_le hd hw (hface_hull (u' j') (ih'.1 j'))
        · intro i'
          have hsymm : simplexDist (u' i') (barycenterOf w) =
              simplexDist (barycenterOf w) (u' i') := dist_comm _ _
          simpa only [Fin.cons_succ, Fin.cons_zero, hsymm, Nat.cast_add, Nat.cast_one,
              ge_iff_le] using simplexDist_barycenterOf_le hd hw (hface_hull (u' i') (ih'.1 i'))
        · intro i' j'
          simpa using (ih'.2 d hd hface_mesh _ _).trans
            (mul_le_mul_of_nonneg_right hfrac hd)

/-- Support mesh bound after `k` iterations of `sdAff R m n`. -/
theorem sdAff_pow_support_mesh (R : Type) [CommRing R] (m n : ℕ) (k : ℕ) :
    ∀ (w u : Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))),
      u ∈ (((sdAff R m n) ^ k) (Finsupp.single w 1)).support →
      ∀ d : ℝ, 0 ≤ d → HasMesh w d → HasMesh u (((n : ℝ) / (n + 1 : ℝ)) ^ k * d) := by
  induction k with
  | zero =>
      intro w u hu d _ hw
      simp only [pow_zero] at hu
      have hwu : w = u := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hu (Finsupp.single_eq_of_ne (Ne.symm hne))
      subst hwu
      simpa only [pow_zero, one_mul] using hw
  | succ k ih =>
      intro w u hu d hd hw
      rw [pow_succ', Module.End.mul_apply] at hu
      have hexp : ((sdAff R m n) ^ k) (Finsupp.single w 1) =
          ∑ v ∈ (((sdAff R m n) ^ k) (Finsupp.single w 1)).support,
            (((sdAff R m n) ^ k) (Finsupp.single w 1) v) • Finsupp.single v (1 : R) := by
        conv_lhs => rw [← Finsupp.sum_single (((sdAff R m n) ^ k) (Finsupp.single w 1))]
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hexp, map_sum] at hu
      obtain ⟨v, hv, hvu⟩ := mem_support_finset_sum hu
      rw [map_smul] at hvu
      have hvu' := Finsupp.support_smul hvu
      have hv_mesh := ih w v hv d hd hw
      have hd' : 0 ≤ ((n : ℝ) / (n + 1 : ℝ)) ^ k * d :=
        mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg n) (by positivity)) k) hd
      have hu_mesh := (sdAff_support_props R m n v u hvu').2 _ hd' hv_mesh
      intro i j
      calc simplexDist (u i) (u j)
          ≤ ((n : ℝ) / (n + 1 : ℝ)) * (((n : ℝ) / (n + 1 : ℝ)) ^ k * d) := hu_mesh i j
        _ = ((n : ℝ) / (n + 1 : ℝ)) ^ (k + 1) * d := by rw [pow_succ']; ring

/-! #### Barycentric subdivision and chain homotopy on arbitrary topological spaces -/

/-- Barycentric subdivision on concrete singular `n`-chains of any topological space `X`. -/
def sdSingular (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ConcreteChain R X n →ₗ[R] ConcreteChain R X n :=
  Finsupp.lsum R fun s ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (concreteMapChain R s n
        (evalAffine R n n (sdAff R n n (Finsupp.single stdSimplex.vertex 1))))

/-- Action of `sdSingular` on a single generator `Finsupp.single s r`. -/
theorem sdSingular_single (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) (r : R) :
    sdSingular R X n (Finsupp.single s r) =
      r • concreteMapChain R s n
        (evalAffine R n n (sdAff R n n (Finsupp.single stdSimplex.vertex 1))) := by
  simp only [sdSingular, Finsupp.coe_lsum, LinearMap.coe_smulRight, LinearMap.id_coe, id_eq,
      zero_smul, Finsupp.sum_single_index]

/-- In degree `0`, `sdSingular` is the identity map. -/
theorem sdSingular_zero (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    sdSingular R X 0 = LinearMap.id := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [Nat.reduceAdd, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      sdSingular_single, sdAff_zero, LinearMap.id_coe, id_eq, evalAffine_single,
      affineSimplex_stdVertex, concreteMapChain_single, ContinuousMap.comp_id, Finsupp.smul_single,
      smul_eq_mul, mul_one, LinearMap.id_comp]

/-- Naturality of `sdSingular` with respect to continuous maps. -/
theorem concreteMapChain_comp_sdSingular (R : Type) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    (concreteMapChain R f n).comp (sdSingular R X n) =
      (sdSingular R Y n).comp (concreteMapChain R f n) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdSingular_single,
    concreteMapChain_single, map_smul]
  rw [← LinearMap.comp_apply, ← concreteMapChain_comp]

/-- `sdSingular` is a chain map on concrete singular chains. -/
theorem concreteBoundary_comp_sdSingular (R : Type) [CommRing R] (X : Type u)
    [TopologicalSpace X] (n : ℕ) :
    (concreteBoundary R X n).comp (sdSingular R X (n + 1)) =
      (sdSingular R X n).comp (concreteBoundary R X n) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, sdSingular_single,
    concreteBoundary_single, map_smul, map_sum]
  rw [← LinearMap.comp_apply, concreteBoundary_comp_mapChain, LinearMap.comp_apply,
    ← LinearMap.comp_apply (concreteBoundary _ _ _), concreteBoundary_comp_evalAffine,
    LinearMap.comp_apply, ← LinearMap.comp_apply (affineBoundary _ _ _),
    affineBoundary_comp_sdAff,
    LinearMap.comp_apply, affineBoundary_single, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul]
  have hface : (stdSimplex.vertex : Fin (n + 2) → _) ∘ i.succAbove =
      fun j ↦
        affineSimplex (fun k ↦ stdSimplex.vertex (i.succAbove k)) (stdSimplex.vertex j) := by
    funext j; simp only [Function.comp_apply, affineSimplex_single]
  have haff_face :
      affineSimplex (fun k : Fin (n + 1) ↦ stdSimplex.vertex (S := ℝ) (i.succAbove k)) =
      stdFaceMap i := by
    have h := affineSimplex_comp_stdFaceMap (stdSimplex.vertex : Fin (n + 2) → _) i
    rw [affineSimplex_stdVertex, ContinuousMap.id_comp] at h
    exact h.symm
  have hpush : sdAff R (n + 1) n (Finsupp.single (stdSimplex.vertex ∘ i.succAbove) (1 : R)) =
      pushAff R (fun k ↦ stdSimplex.vertex (i.succAbove k)) n
        (sdAff R n n (Finsupp.single stdSimplex.vertex 1)) := by
    have h := LinearMap.congr_fun
      (pushAff_comp_sdAff R
        (fun k : Fin (n + 1) ↦ stdSimplex.vertex (S := ℝ) (i.succAbove k)) n)
      (Finsupp.single stdSimplex.vertex 1)
    simp only [LinearMap.comp_apply, pushAff_single] at h
    rw [hface]
    exact h.symm
  rw [hpush]
  have hev := LinearMap.congr_fun
    (evalAffine_comp_pushAff R
      (fun k : Fin (n + 1) ↦ stdSimplex.vertex (S := ℝ) (i.succAbove k)) n)
    (sdAff R n n (Finsupp.single stdSimplex.vertex 1))
  simp only [LinearMap.comp_apply] at hev
  rw [hev, haff_face, concreteMapChain_comp, LinearMap.comp_apply, smul_comm]

/-- Chain homotopy operator on concrete singular chains of `X`. -/
def homotopySingular (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ConcreteChain R X n →ₗ[R] ConcreteChain R X (n + 1) :=
  Finsupp.lsum R fun s ↦
    LinearMap.smulRight (LinearMap.id (R := R) (M := R))
      (concreteMapChain R s (n + 1)
        (evalAffine R n (n + 1) (homotopyAff R n n (Finsupp.single stdSimplex.vertex 1))))

/-- Action of `homotopySingular` on a single generator `Finsupp.single s r`. -/
theorem homotopySingular_single (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) (r : R) :
    homotopySingular R X n (Finsupp.single s r) =
      r • concreteMapChain R s (n + 1)
        (evalAffine R n (n + 1) (homotopyAff R n n (Finsupp.single stdSimplex.vertex 1))) := by
  simp only [homotopySingular, Finsupp.coe_lsum, LinearMap.coe_smulRight, LinearMap.id_coe, id_eq,
      zero_smul, Finsupp.sum_single_index]

/-- In degree `0`, `homotopySingular` is the zero map. -/
theorem homotopySingular_zero (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] :
    homotopySingular R X 0 = 0 := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [Nat.reduceAdd, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      homotopySingular_single, homotopyAff, LinearMap.zero_apply, map_zero, smul_zero,
      LinearMap.zero_comp]

/-- Chain homotopy identity `∂ T + T ∂ = id - sd` on concrete singular chains. -/
theorem homotopySingular_identity (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X]
    (n : ℕ) :
    (concreteBoundary R X (n + 1)).comp (homotopySingular R X (n + 1)) +
      (homotopySingular R X n).comp (concreteBoundary R X n) =
    LinearMap.id - sdSingular R X (n + 1) := by
  refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    Finsupp.lsingle_apply, homotopySingular_single, concreteBoundary_single, sdSingular_single,
    map_smul, map_sum]
  rw [← LinearMap.comp_apply, concreteBoundary_comp_mapChain, LinearMap.comp_apply,
    ← LinearMap.comp_apply (concreteBoundary _ _ _), concreteBoundary_comp_evalAffine,
    LinearMap.comp_apply]
  -- Rewrite the second sum via `pushAff` naturality of `homotopyAff`.
  have hsecond :
      ∑ i : Fin (n + 2), (-1 : R) ^ i.val •
        (r • concreteMapChain R (s.comp (stdFaceMap i)) (n + 1)
          (evalAffine R n (n + 1) (homotopyAff R n n (Finsupp.single stdSimplex.vertex 1)))) =
      r • concreteMapChain R s (n + 1)
        (evalAffine R (n + 1) (n + 1)
          (homotopyAff R (n + 1) n (affineBoundary R (n + 1) n
            (Finsupp.single stdSimplex.vertex 1)))) := by
    rw [affineBoundary_single, map_sum, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_smul]
    have hface : (stdSimplex.vertex : Fin (n + 2) → _) ∘ i.succAbove =
        fun j ↦
          affineSimplex (fun k ↦ stdSimplex.vertex (i.succAbove k)) (stdSimplex.vertex j) := by
      funext j; simp only [Function.comp_apply, affineSimplex_single]
    have haff_face :
        affineSimplex (fun k : Fin (n + 1) ↦ stdSimplex.vertex (S := ℝ) (i.succAbove k)) =
        stdFaceMap i := by
      have h := affineSimplex_comp_stdFaceMap (stdSimplex.vertex : Fin (n + 2) → _) i
      rw [affineSimplex_stdVertex, ContinuousMap.id_comp] at h
      exact h.symm
    have hpush : homotopyAff R (n + 1) n
          (Finsupp.single (stdSimplex.vertex ∘ i.succAbove) (1 : R)) =
        pushAff R (fun k ↦ stdSimplex.vertex (i.succAbove k)) (n + 1)
          (homotopyAff R n n (Finsupp.single stdSimplex.vertex 1)) := by
      have h := LinearMap.congr_fun
        (pushAff_comp_homotopyAff R
          (fun k : Fin (n + 1) ↦ stdSimplex.vertex (S := ℝ) (i.succAbove k)) n)
        (Finsupp.single stdSimplex.vertex 1)
      simp only [LinearMap.comp_apply, pushAff_single] at h
      rw [hface]
      exact h.symm
    rw [hpush]
    have hev := LinearMap.congr_fun
      (evalAffine_comp_pushAff R
        (fun k : Fin (n + 1) ↦ stdSimplex.vertex (S := ℝ) (i.succAbove k))
        (n + 1))
      (homotopyAff R n n (Finsupp.single stdSimplex.vertex 1))
    simp only [LinearMap.comp_apply] at hev
    rw [hev, haff_face, concreteMapChain_comp, LinearMap.comp_apply, smul_comm]
  rw [hsecond, ← smul_add, ← map_add, ← map_add]
  have hid := LinearMap.congr_fun (homotopyAff_identity R (n + 1) n)
    (Finsupp.single stdSimplex.vertex 1)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply] at hid
  rw [hid, map_sub, map_sub, evalAffine_single, affineSimplex_stdVertex, concreteMapChain_single,
    ContinuousMap.comp_id, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Iterated chain homotopy `D_k = ∑_{j < k} T ∘ sd^j` satisfying
`∂ D_k + D_k ∂ = id - sd^k`. -/
def homotopySingularIter (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X] (n k : ℕ) :
    ConcreteChain R X n →ₗ[R] ConcreteChain R X (n + 1) :=
  ∑ j ∈ Finset.range k, (homotopySingular R X n).comp ((sdSingular R X n) ^ j)

/-- Iterated barycentric subdivision `sdSingular ^ k` commutes with `concreteBoundary`. -/
theorem concreteBoundary_comp_sdSingular_pow (R : Type) [CommRing R] (X : Type u)
    [TopologicalSpace X] (n k : ℕ) :
    (concreteBoundary R X n).comp ((sdSingular R X (n + 1)) ^ k) =
      ((sdSingular R X n) ^ k).comp (concreteBoundary R X n) := by
  induction k with
  | zero =>
      rw [pow_zero, pow_zero, Module.End.one_eq_id, Module.End.one_eq_id, LinearMap.comp_id,
        LinearMap.id_comp]
  | succ k ih =>
      calc (concreteBoundary R X n).comp ((sdSingular R X (n + 1)) ^ (k + 1))
          = ((concreteBoundary R X n).comp (sdSingular R X (n + 1))).comp
              ((sdSingular R X (n + 1)) ^ k) := by
            rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc]
        _ = (sdSingular R X n).comp
              ((concreteBoundary R X n).comp ((sdSingular R X (n + 1)) ^ k)) := by
            rw [concreteBoundary_comp_sdSingular, LinearMap.comp_assoc]
        _ = (sdSingular R X n).comp
              (((sdSingular R X n) ^ k).comp (concreteBoundary R X n)) := by
            rw [ih]
        _ = ((sdSingular R X n) ^ (k + 1)).comp (concreteBoundary R X n) := by
            rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc]

/-- Chain homotopy identity `∂ D_k + D_k ∂ = id - sd^k` for `homotopySingularIter`. -/
theorem homotopySingularIter_identity (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X]
    (n k : ℕ) :
    (concreteBoundary R X (n + 1)).comp (homotopySingularIter R X (n + 1) k) +
      (homotopySingularIter R X n k).comp (concreteBoundary R X n) =
    LinearMap.id - (sdSingular R X (n + 1)) ^ k := by
  induction k with
  | zero =>
      simp only [homotopySingularIter, Finset.range_zero, Finset.sum_empty, LinearMap.comp_zero,
        LinearMap.zero_comp, add_zero, pow_zero, Module.End.one_eq_id]
      exact (sub_self
        (LinearMap.id : ConcreteChain R X (n + 1) →ₗ[R] ConcreteChain R X (n + 1))).symm
  | succ k ih =>
      simp only [homotopySingularIter, Finset.sum_range_succ, LinearMap.comp_add,
        LinearMap.add_comp]
      have hterm :
          (concreteBoundary R X (n + 1)).comp
              ((homotopySingular R X (n + 1)).comp ((sdSingular R X (n + 1)) ^ k)) +
            ((homotopySingular R X n).comp ((sdSingular R X n) ^ k)).comp
              (concreteBoundary R X n) =
          (sdSingular R X (n + 1)) ^ k - (sdSingular R X (n + 1)) ^ (k + 1) := by
        calc (concreteBoundary R X (n + 1)).comp
                ((homotopySingular R X (n + 1)).comp ((sdSingular R X (n + 1)) ^ k)) +
              ((homotopySingular R X n).comp ((sdSingular R X n) ^ k)).comp
                (concreteBoundary R X n)
            = ((concreteBoundary R X (n + 1)).comp (homotopySingular R X (n + 1))).comp
                ((sdSingular R X (n + 1)) ^ k) +
              (homotopySingular R X n).comp
                (((sdSingular R X n) ^ k).comp (concreteBoundary R X n)) := by
              simp only [LinearMap.comp_assoc]
          _ = ((concreteBoundary R X (n + 1)).comp (homotopySingular R X (n + 1))).comp
                ((sdSingular R X (n + 1)) ^ k) +
              ((homotopySingular R X n).comp (concreteBoundary R X n)).comp
                ((sdSingular R X (n + 1)) ^ k) := by
              rw [← concreteBoundary_comp_sdSingular_pow, ← LinearMap.comp_assoc]
          _ = ((concreteBoundary R X (n + 1)).comp (homotopySingular R X (n + 1)) +
                (homotopySingular R X n).comp (concreteBoundary R X n)).comp
                ((sdSingular R X (n + 1)) ^ k) := by
              rw [LinearMap.add_comp]
          _ = (LinearMap.id - sdSingular R X (n + 1)).comp ((sdSingular R X (n + 1)) ^ k) := by
              rw [homotopySingular_identity]
          _ = (sdSingular R X (n + 1)) ^ k - (sdSingular R X (n + 1)) ^ (k + 1) := by
              rw [LinearMap.sub_comp, LinearMap.id_comp, pow_succ', Module.End.mul_eq_comp]
      change (concreteBoundary R X (n + 1)).comp (homotopySingularIter R X (n + 1) k) +
          (concreteBoundary R X (n + 1)).comp
            ((homotopySingular R X (n + 1)).comp ((sdSingular R X (n + 1)) ^ k)) +
          ((homotopySingularIter R X n k).comp (concreteBoundary R X n) +
            ((homotopySingular R X n).comp ((sdSingular R X n) ^ k)).comp
              (concreteBoundary R X n)) = _
      calc (concreteBoundary R X (n + 1)).comp (homotopySingularIter R X (n + 1) k) +
            (concreteBoundary R X (n + 1)).comp
              ((homotopySingular R X (n + 1)).comp ((sdSingular R X (n + 1)) ^ k)) +
            ((homotopySingularIter R X n k).comp (concreteBoundary R X n) +
              ((homotopySingular R X n).comp ((sdSingular R X n) ^ k)).comp
                (concreteBoundary R X n))
          = ((concreteBoundary R X (n + 1)).comp (homotopySingularIter R X (n + 1) k) +
              (homotopySingularIter R X n k).comp (concreteBoundary R X n)) +
            ((concreteBoundary R X (n + 1)).comp
                ((homotopySingular R X (n + 1)).comp ((sdSingular R X (n + 1)) ^ k)) +
              ((homotopySingular R X n).comp ((sdSingular R X n) ^ k)).comp
                (concreteBoundary R X n)) := by abel
        _ = (LinearMap.id - (sdSingular R X (n + 1)) ^ k) +
            ((sdSingular R X (n + 1)) ^ k - (sdSingular R X (n + 1)) ^ (k + 1)) := by
            rw [ih, hterm]
        _ = LinearMap.id - (sdSingular R X (n + 1)) ^ (k + 1) := by abel

/-- Formula for `k`-fold barycentric subdivision of a single singular `n`-simplex `s`. -/
theorem sdSingular_pow_single (R : Type) [CommRing R] (X : Type u) [TopologicalSpace X]
    (n k : ℕ) (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ((sdSingular R X n) ^ k) (Finsupp.single s 1) =
      concreteMapChain R s n
        (evalAffine R n n (((sdAff R n n) ^ k) (Finsupp.single stdSimplex.vertex 1))) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
      generalize ((sdAff R n n) ^ k) (Finsupp.single stdSimplex.vertex (1 : R)) = c
      refine Finsupp.induction_linear c (by simp only [map_zero]) (fun a b ha hb ↦ by
        simp only [map_add, ha, hb]) fun w r ↦ ?_
      rw [evalAffine_single, concreteMapChain_single, sdSingular_single]
      have hpush := LinearMap.congr_fun (pushAff_comp_sdAff R w n)
        (Finsupp.single stdSimplex.vertex 1)
      simp only [LinearMap.comp_apply, pushAff_single] at hpush
      have hw : (fun i ↦ affineSimplex w (stdSimplex.vertex i)) = w := by
        funext i; simp only [affineSimplex_single]
      rw [hw] at hpush
      rw [show Finsupp.single w r = r • Finsupp.single w (1 : R) by simp, map_smul, map_smul,
        map_smul, ← hpush]
      have hev := LinearMap.congr_fun (evalAffine_comp_pushAff R w n)
        (sdAff R n n (Finsupp.single stdSimplex.vertex 1))
      simp only [LinearMap.comp_apply] at hev
      rw [hev, concreteMapChain_comp, LinearMap.comp_apply]

/-! #### `{U, V}`-small singular chains and quasi-isomorphism -/

/-- A singular simplex is `{U, V}`-small if its image lies in `U` or in `V`. -/
def IsSmallSimplex {X : Type u} [TopologicalSpace X] (U V : Set X) {n : ℕ}
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) : Prop :=
  Set.range s ⊆ U ∨ Set.range s ⊆ V

/-- Precomposing a `{U, V}`-small simplex with any continuous map preserves smallness. -/
theorem isSmallSimplex_comp {X : Type u} [TopologicalSpace X] {U V : Set X} {m n : ℕ}
    {s : C(stdSimplex ℝ (Fin (n + 1)), X)} (hs : IsSmallSimplex U V s)
    (g : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1)))) :
    IsSmallSimplex U V (s.comp g) := by
  have hsub : Set.range (s.comp g) ⊆ Set.range s := by
    rintro _ ⟨t, rfl⟩
    exact ⟨g t, rfl⟩
  rcases hs with hU | hV
  · exact Or.inl (hsub.trans hU)
  · exact Or.inr (hsub.trans hV)

/-- Every simplex in the support of `sdSingular R X n c` factors through some simplex in `c`,
hence `sdSingular` preserves `{U, V}`-smallness. -/
theorem sdSingular_preserves_small (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} {n : ℕ} {c : ConcreteChain R X n}
    (hc : ∀ s ∈ c.support, IsSmallSimplex U V s) :
    ∀ t ∈ (sdSingular R X n c).support, IsSmallSimplex U V t := by
  classical
  intro t ht
  have hexp : c = ∑ s ∈ c.support, Finsupp.single s (c s) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rfl
  rw [hexp, map_sum] at ht
  obtain ⟨s, hs, hts⟩ := mem_support_finset_sum ht
  rw [sdSingular_single] at hts
  have hts' := Finsupp.support_smul hts
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hts')
  exact isSmallSimplex_comp (hc s hs) g

/-- `homotopySingular` preserves `{U, V}`-smallness. -/
theorem homotopySingular_preserves_small (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} {n : ℕ} {c : ConcreteChain R X n}
    (hc : ∀ s ∈ c.support, IsSmallSimplex U V s) :
    ∀ t ∈ (homotopySingular R X n c).support, IsSmallSimplex U V t := by
  classical
  intro t ht
  have hexp : c = ∑ s ∈ c.support, Finsupp.single s (c s) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rfl
  rw [hexp, map_sum] at ht
  obtain ⟨s, hs, hts⟩ := mem_support_finset_sum ht
  rw [homotopySingular_single] at hts
  have hts' := Finsupp.support_smul hts
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hts')
  exact isSmallSimplex_comp (hc s hs) g

/-- Iterated barycentric subdivision preserves `{U, V}`-smallness of singular chains. -/
theorem sdSingular_pow_preserves_small (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} {n : ℕ} (k : ℕ) {c : ConcreteChain R X n}
    (hc : ∀ s ∈ c.support, IsSmallSimplex U V s) :
    ∀ t ∈ (((sdSingular R X n) ^ k) c).support, IsSmallSimplex U V t := by
  induction k with
  | zero => exact hc
  | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact sdSingular_preserves_small R ih

/-- The iterated chain homotopy `homotopySingularIter` preserves `{U, V}`-smallness. -/
theorem homotopySingularIter_preserves_small (R : Type) [CommRing R] {X : Type u}
    [TopologicalSpace X] {U V : Set X} {n k : ℕ} {c : ConcreteChain R X n}
    (hc : ∀ s ∈ c.support, IsSmallSimplex U V s) :
    ∀ t ∈ (homotopySingularIter R X n k c).support, IsSmallSimplex U V t := by
  intro t ht
  simp only [homotopySingularIter, LinearMap.sum_apply, LinearMap.comp_apply] at ht
  obtain ⟨j, _, htj⟩ := mem_support_finset_sum ht
  exact homotopySingular_preserves_small R (sdSingular_pow_preserves_small R j hc) t htj

/-- Lebesgue number lemma for barycentric subdivision: for any open cover `{U, V}` of `X` and any
singular `n`-simplex `s : Δⁿ → X`, sufficiently many subdivisions of `s` produce only
`{U, V}`-small simplices. -/
theorem exists_sdSingular_pow_small_single (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {n : ℕ} (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ∃ k : ℕ, ∀ t ∈ (((sdSingular R X n) ^ k) (Finsupp.single s 1)).support,
      IsSmallSimplex U V t := by
  classical
  let emb : stdSimplex ℝ (Fin (n + 1)) → (Fin (n + 1) → ℝ) := fun x j ↦ x j
  have hemb : Topology.IsEmbedding emb :=
    IsEmbedding.subtypeVal
  have hS_compact : IsCompact (Set.range emb) := isCompact_range hemb.continuous
  obtain ⟨AU, hAU_open, hAU_eq⟩ := hemb.isOpen_iff.mp (hU.preimage s.continuous)
  obtain ⟨AV, hAV_open, hAV_eq⟩ := hemb.isOpen_iff.mp (hV.preimage s.continuous)
  have hcover : Set.range emb ⊆ ⋃ b : Bool, if b then AU else AV := by
    rintro _ ⟨x, rfl⟩
    have hx : s x ∈ U ∪ V := by rw [hUV]; exact Set.mem_univ _
    simp only [Set.mem_iUnion]
    rcases hx with hxU | hxV
    · refine ⟨true, ?_⟩
      have : x ∈ emb ⁻¹' AU := by rw [hAU_eq]; exact hxU
      simpa only [↓reduceIte, mem_preimage] using this
    · refine ⟨false, ?_⟩
      have : x ∈ emb ⁻¹' AV := by rw [hAV_eq]; exact hxV
      simpa only [Bool.false_eq_true, ↓reduceIte, mem_preimage] using this
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric hS_compact
    (fun b : Bool ↦ by cases b <;> assumption) hcover
  -- Choose `k` such that `(n / (n + 1))^k < δ`.
  have hratio_lt : ((n : ℝ) / (n + 1 : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hratio_nonneg : 0 ≤ ((n : ℝ) / (n + 1 : ℝ)) :=
    div_nonneg (Nat.cast_nonneg n) (by positivity)
  have htend : Filter.Tendsto (fun k : ℕ ↦ ((n : ℝ) / (n + 1 : ℝ)) ^ k)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
  refine ⟨k, fun t ht ↦ ?_⟩
  rw [sdSingular_pow_single] at ht
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hg)
  have hstd_mesh :
      HasMesh (stdSimplex.vertex : Fin (n + 1) → stdSimplex ℝ (Fin (n + 1))) 1 := by
    intro i j
    rw [simplexDist_le_iff zero_le_one]
    intro l
    simp only [stdSimplex.vertex_coe, Pi.single_apply]
    split_ifs <;> norm_num
  have hu_mesh : HasMesh u (((n : ℝ) / (n + 1 : ℝ)) ^ k * 1) :=
    sdAff_pow_support_mesh R n n k stdSimplex.vertex u hu 1 zero_le_one hstd_mesh
  have hball : Set.range (emb ∘ affineSimplex u) ⊆ Metric.ball (emb (u 0)) δ := by
    rintro _ ⟨x, rfl⟩
    rw [Metric.mem_ball]
    have hdist : simplexDist (affineSimplex u x) (affineSimplex u (stdSimplex.vertex 0)) ≤
        ((n : ℝ) / (n + 1 : ℝ)) ^ k * 1 :=
      simplexDist_affineSimplex_le
        (mul_nonneg (pow_nonneg hratio_nonneg k) zero_le_one) hu_mesh x (stdSimplex.vertex 0)
    rw [affineSimplex_single] at hdist
    calc dist (emb (affineSimplex u x)) (emb (u 0))
        = simplexDist (affineSimplex u x) (u 0) := rfl
      _ ≤ ((n : ℝ) / (n + 1 : ℝ)) ^ k * 1 := hdist
      _ < δ := by linarith
  obtain ⟨b, hb⟩ := hleb (emb (u 0)) ⟨u 0, rfl⟩
  cases b with
  | true =>
      refine Or.inl ?_
      rintro _ ⟨x, rfl⟩
      have hx : emb (affineSimplex u x) ∈ AU := hb (hball ⟨x, rfl⟩)
      have hx' : affineSimplex u x ∈ emb ⁻¹' AU := hx
      rw [hAU_eq] at hx'
      exact hx'
  | false =>
      refine Or.inr ?_
      rintro _ ⟨x, rfl⟩
      have hx : emb (affineSimplex u x) ∈ AV := hb (hball ⟨x, rfl⟩)
      have hx' : affineSimplex u x ∈ emb ⁻¹' AV := hx
      rw [hAV_eq] at hx'
      exact hx'


end BarycentricSubdivision
end TopologyByExample
end
/-!
# Consolidated module `TopologyByExample.Theorems.Consolidated.Lefschetz`

Consolidated from 17 open-problem solution module(s).

This file was consolidated by Antigravity (Google's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

-- Source: Lefschetz/Basic.lean
section _Consolidated_001

/-!
# Rational chains and support conditions

We use the concrete singular complex augmented by summing coefficients.
A chain supported in a subset uses only simplices lying entirely in it.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace TopologyByExample.Lefschetz

/-- A singular simplex. -/
abbrev Simplex (X : Type*) [TopologicalSpace X] (n : ℕ) :=
  C(stdSimplex ℝ (Fin (n + 1)), X)

/-- A rational singular chain. -/
abbrev Ch (X : Type*) [TopologicalSpace X] (n : ℕ) := ConcreteChain ℚ X n

/-- The rational boundary operator. -/
abbrev bd (X : Type*) [TopologicalSpace X] (n : ℕ) := concreteBoundary ℚ X n

/-- The augmentation of degree-zero chains. -/
def aug (X : Type*) [TopologicalSpace X] : Ch X 0 →ₗ[ℚ] ℚ :=
  Finsupp.lsum ℚ fun _ ↦ LinearMap.id

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

@[simp] theorem aug_single (s : Simplex X 0) (q : ℚ) :
    aug X (Finsupp.single s q) = q := by simp only [aug, Nat.reduceAdd, Finsupp.coe_lsum,
        LinearMap.id_coe, id_eq, Finsupp.sum_single_index]

/-- A cycle in the augmented complex. -/
def Cycle : ∀ {j : ℕ}, Ch X j → Prop
  | 0, c => aug X c = 0
  | j + 1, c => bd X j c = 0

/-- All simplices occurring with nonzero coefficient have image in the given set. -/
def Supported (U : Set X) (c : Ch X n) : Prop :=
  ∀ s ∈ c.support, range s ⊆ U

end TopologyByExample.Lefschetz

end
end _Consolidated_001

-- Source: Lefschetz/LocalLabels.lean
section _Consolidated_003

/-!
# Local labels of bounded multiplicity

Pull back a cover by small balls under a self-map. A refinement of bounded
multiplicity and a Lebesgue number provide labels which take few values
near any given point. Each of these labels specifies a nearby image point.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

open Set Topology Metric

namespace TopologyByExample.Lefschetz


def CoveringDimLe (X : Type*) [MetricSpace X] (D : ℕ) : Prop :=
  ∀ (f : C(X, X)) (ρ : ℝ), 0 < ρ →
    ∃ (m : ℕ) (c : Fin m → X) (a : X → Fin m) (δ : ℝ), 0 < δ ∧
      ∀ x : X, (a '' ball x δ).ncard ≤ D + 1 ∧ ∀ z ∈ ball x δ, dist (c (a z)) (f x) < ρ

/-- At most `D + 1` labels occur on any sufficiently small ball, and their
representatives lie close to the image of the centre. -/
theorem label_cover {X : Type*} [MetricSpace X] [CompactSpace X] (f : C(X, X))
    {D : ℕ} (hD : CoveringDimLe X D) {ρ : ℝ} (hr : 0 < ρ) :
    ∃ (m : ℕ) (c : Fin m → X) (a : X → Fin m) (δ : ℝ), 0 < δ ∧
      ∀ x : X, (a '' ball x δ).ncard ≤ D + 1 ∧ ∀ z ∈ ball x δ, dist (c (a z)) (f x) < ρ := by
  exact hD f ρ hr

end TopologyByExample.Lefschetz
end _Consolidated_003

-- Source: Lefschetz/Number.lean
section _Consolidated_004

/-!
# The rational Lefschetz number

Take the alternating trace of the induced maps on rational singular homology.
The finite sum formula applies when the homology vanishes above a given bound.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace TopologyByExample.Lefschetz

variable {X : Type*} [TopologicalSpace X]

/-- The rational Lefschetz number, intended for spaces with finite-dimensional
rational homology vanishing in high degrees. -/
def number (f : C(X, X)) : ℚ :=
  ∑ᶠ n : ℕ, (-1 : ℚ) ^ n * LinearMap.trace ℚ (SingularHomology ℚ X n)
    (singularHomologyMap ℚ f n).hom

/-- Compute the number using any upper bound for the nonzero homology degrees. -/
theorem number_eq_sum (f : C(X, X)) (d : ℕ)
    (hv : ∀ n, d < n → Subsingleton (SingularHomology ℚ X n)) :
    number f = ∑ n ∈ Finset.range (d + 1), (-1 : ℚ) ^ n *
      LinearMap.trace ℚ (SingularHomology ℚ X n) (singularHomologyMap ℚ f n).hom := by
  apply finsum_eq_sum_of_support_subset
  intro n hn
  apply Finset.mem_range.mpr
  by_contra! h
  have := hv n h
  have hz : (singularHomologyMap ℚ f n).hom = 0 :=
    LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  exact hn (by simp [hz])

end TopologyByExample.Lefschetz

end
end _Consolidated_004

-- Source: Lefschetz/Trace.lean
section _Consolidated_005

/-!
# Cancellation of the homological supertrace

For finite-dimensional spaces in each degree, the trace of an endomorphism factoring
through a free chain module equals a sum of finitely many chain diagonal entries.
Diagonal identities with a finitely supported degree-raising operator then force
the alternating sum of these traces to vanish.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

section

open scoped BigOperators

namespace TopologyByExample.Lefschetz

universe u v

private theorem linearMap_apply_eq_sum {α β : Type*} (f : (α →₀ ℚ) →ₗ[ℚ] (β →₀ ℚ))
    {x : α →₀ ℚ} {s : Finset α} (hx : x.support ⊆ s) (j : β) :
    f x j = ∑ i ∈ s, x i * f (Finsupp.single i 1) j := by
  have hsum : x = ∑ i ∈ s, x i • Finsupp.single i (1 : ℚ) := by
    calc
      x = ∑ i ∈ x.support, Finsupp.single i (x i) := (Finsupp.sum_single x).symm
      _ = ∑ i ∈ s, Finsupp.single i (x i) :=
        Finset.sum_subset hx fun i _ hi => by simp only [Finsupp.notMem_support_iff.mp hi,
            Finsupp.single_zero]
      _ = ∑ i ∈ s, x i • Finsupp.single i (1 : ℚ) := by
        simp only [Finsupp.smul_single_one]
  nth_rw 1 [hsum]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

private theorem sum_diagonal_comm {α β : Type*}
    (d : (β →₀ ℚ) →ₗ[ℚ] (α →₀ ℚ)) (R : (α →₀ ℚ) →ₗ[ℚ] (β →₀ ℚ))
    {s : Finset α} {t v : Finset β} (hR : ∀ x, (R x).support ⊆ t)
    (hd : ∀ j ∈ t, (d (Finsupp.single j 1)).support ⊆ s) (htv : t ⊆ v) :
    ∑ i ∈ s, d (R (Finsupp.single i 1)) i = ∑ j ∈ v, R (d (Finsupp.single j 1)) j := by
  calc
    ∑ i ∈ s, d (R (Finsupp.single i 1)) i =
        ∑ i ∈ s, ∑ j ∈ t, R (Finsupp.single i 1) j * d (Finsupp.single j 1) i :=
      Finset.sum_congr rfl fun i _ => linearMap_apply_eq_sum d (hR _) i
    _ = ∑ j ∈ t, ∑ i ∈ s, d (Finsupp.single j 1) i * R (Finsupp.single i 1) j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = ∑ j ∈ t, R (d (Finsupp.single j 1)) j :=
      Finset.sum_congr rfl fun j hj => (linearMap_apply_eq_sum R (hd j hj) j).symm
    _ = ∑ j ∈ v, R (d (Finsupp.single j 1)) j :=
      Finset.sum_subset htv fun j _ hj =>
        Finsupp.notMem_support_iff.mp fun h => hj (hR _ h)

private noncomputable def traceSupport {A V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (j : V →ₗ[ℚ] (A →₀ ℚ)) : Finset A := by
  classical
  exact Finset.univ.biUnion (fun k => (j (Module.finBasis ℚ V k)).support)

private theorem trace_eq_sum_diagonal {A V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (p : (A →₀ ℚ) →ₗ[ℚ] V) (j : V →ₗ[ℚ] (A →₀ ℚ))
    {s : Finset A} (hs : traceSupport j ⊆ s) :
    LinearMap.trace ℚ V (p.comp j) = ∑ i ∈ s, j (p (Finsupp.single i 1)) i := by
  classical
  let b := Module.finBasis ℚ V
  let j' := j.comp b.repr.symm.toLinearMap
  let p' := b.repr.toLinearMap.comp p
  have hcolumn k : (j' (Finsupp.single k 1)).support ⊆ s := by
    simp only [j', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, b.repr_symm_single, one_smul]
    intro i hi
    exact hs (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hi⟩)
  have hcomm := (sum_diagonal_comm j' p' (s := s) (t := Finset.univ)
    (fun x => Finset.subset_univ (p' x).support) (fun k _ => hcolumn k) Finset.Subset.rfl).symm
  rw [LinearMap.trace_eq_matrix_trace ℚ b]
  simpa only [j', p', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, b.repr_symm_single,
    one_smul, Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearEquiv.symm_apply_apply]
    using hcomm

/-- A degreewise diagonal identity with a finitely supported chain homotopy forces the
alternating sum of homological traces to vanish up to any cutoff containing the homotopy. -/
theorem supertrace (α : ℕ → Type u)
    (d : ∀ n, (α (n + 1) →₀ ℚ) →ₗ[ℚ] (α n →₀ ℚ))
    (R : ∀ n, (α n →₀ ℚ) →ₗ[ℚ] (α (n + 1) →₀ ℚ))
    (hr : ∀ n, ∃ t : Finset (α (n + 1)), ∀ x, (R n x).support ⊆ t)
    (H : ℕ → Type v) [∀ n, AddCommGroup (H n)] [∀ n, Module ℚ (H n)]
    [∀ n, Module.Finite ℚ (H n)]
    (p : ∀ n, (α n →₀ ℚ) →ₗ[ℚ] H n) (j : ∀ n, H n →ₗ[ℚ] (α n →₀ ℚ))
    (h0 : ∀ i : α 0, (d 0 (R 0 (Finsupp.single i 1)) + j 0 (p 0 (Finsupp.single i 1))) i = 0)
    (hs : ∀ n (i : α (n + 1)),
      (d (n + 1) (R (n + 1) (Finsupp.single i 1)) + R n (d n (Finsupp.single i 1)) +
        j (n + 1) (p (n + 1) (Finsupp.single i 1))) i = 0)
    (N : ℕ) (hN : ∀ n, N ≤ n + 1 → R n = 0) :
    ∑ n ∈ Finset.range N, (-1 : ℚ) ^ n * LinearMap.trace ℚ (H n) ((p n).comp (j n)) = 0 := by
  classical
  choose t ht using hr
  let boundarySupport (n : ℕ) : Finset (α n) :=
    (t n).biUnion (fun k => (d n (Finsupp.single k 1)).support)
  let requiredSupport (n : ℕ) := traceSupport (j n) ∪ boundarySupport n
  let s : ∀ n, Finset (α n)
    | 0 => requiredSupport 0
    | n + 1 => t n ∪ requiredSupport (n + 1)
  have hrequired (n : ℕ) : requiredSupport n ⊆ s n := by
    cases n with
    | zero => exact Finset.Subset.rfl
    | succ n => exact Finset.subset_union_right
  let tr (n : ℕ) : ℚ := ∑ i ∈ s n, d n (R n (Finsupp.single i 1)) i
  let homTrace (n : ℕ) : ℚ := LinearMap.trace ℚ (H n) ((p n).comp (j n))
  have hhom (n : ℕ) : homTrace n = ∑ i ∈ s n, j n (p n (Finsupp.single i 1)) i :=
    trace_eq_sum_diagonal (p n) (j n) (Finset.subset_union_left.trans (hrequired n))
  have hcomm (n : ℕ) : tr n = ∑ k ∈ s (n + 1), R n (d n (Finsupp.single k 1)) k :=
    sum_diagonal_comm (d n) (R n) (ht n)
      (fun k hk i hi => hrequired n (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨k, hk, hi⟩))) Finset.subset_union_left
  have htrace_zero : tr 0 + homTrace 0 = 0 := by
    rw [hhom 0]
    simp only [tr, ← Finset.sum_add_distrib, ← Finsupp.add_apply, h0, Finset.sum_const_zero]
  have htrace_succ (n : ℕ) : tr (n + 1) + tr n + homTrace (n + 1) = 0 := by
    rw [hcomm n, hhom (n + 1)]
    simp only [tr, ← Finset.sum_add_distrib, ← Finsupp.add_apply, hs, Finset.sum_const_zero]
  have hsum (m : ℕ) :
      (∑ n ∈ Finset.range (m + 1), (-1 : ℚ) ^ n * homTrace n) =
        -((-1 : ℚ) ^ m * tr m) := by
    induction m with
    | zero =>
      simpa only [zero_add, Finset.sum_range_one, pow_zero, one_mul] using
        eq_neg_of_add_eq_zero_right htrace_zero
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, eq_neg_of_add_eq_zero_right (htrace_succ m), pow_succ]
      ring
  cases N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]
  | succ m =>
    change (∑ n ∈ Finset.range (m + 1), (-1 : ℚ) ^ n * homTrace n) = 0
    rw [hsum m]
    simp only [hN m (Nat.le_refl _), LinearMap.zero_apply, map_zero, Finsupp.coe_zero,
        Pi.zero_apply, Finset.sum_const_zero, mul_zero, neg_zero, tr]

end TopologyByExample.Lefschetz

end
end _Consolidated_005

-- Source: Lefschetz/Fill.lean
section _Consolidated_006

/-!
# Local fillings of rational cycles

For an inclusion homotopic to a constant map, augmented cycles of
the smaller space bound in the larger one. Over a field we can choose
the fillings linearly.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

noncomputable section

open CategoryTheory Set

namespace TopologyByExample.Lefschetz

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private theorem lift_range {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (F : A →ₗ[ℚ] B) :
    ∃ L : B →ₗ[ℚ] A, ∀ b ∈ LinearMap.range F, F (L b) = b := by
  obtain ⟨S, hS⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  refine ⟨S.comp F.range.subtype.leftInverse, fun b hb ↦ ?_⟩
  let v : F.range := ⟨b, hb⟩
  change F (S (F.range.subtype.leftInverse (F.range.subtype v))) = v.val
  rw [LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr F.range.subtype_injective)]
  exact congrArg Subtype.val (LinearMap.congr_fun hS v)

/-- Paths from one base point to the images of all points fill augmented zero cycles. -/
private theorem fill_zero (f : C(X, Y)) (y : Y) (γ : ∀ x, Path y (f x))
    (c : Ch X 0) (hc : aug X c = 0) : concreteMapChain ℚ f 0 c ∈ (bd Y 0).range := by
  let p (s : Simplex X 0) := pathToSimplex (γ (s (stdSimplex.vertex 0)))
  let T : Ch X 0 →ₗ[ℚ] Ch Y 1 := Finsupp.lsum ℚ fun s ↦ Finsupp.lsingle (p s)
  have he : (bd Y 0).comp T = concreteMapChain ℚ f 0 -
      (Finsupp.lsingle (constSimplex 0 y)).comp (aug X) := by
    refine Finsupp.lhom_ext fun s r ↦ ?_
    have h₁ : (p s).comp (stdFaceMap (0 : Fin 2)) = f.comp s := by
      ext t
      have ht : t = stdSimplex.vertex 0 := Subsingleton.elim t _
      rw [ht]
      simp only [Nat.reduceAdd, pathToSimplex, Fin.isValue, stdFaceMap, Fin.succAbove_zero,
          ContinuousMap.comp_assoc, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          stdSimplex.map_vertex, Fin.succ_zero_eq_one, 
          show stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1) = 1 from rfl, Path.coe_toContinuousMap, Path.target, p]
    have h₀ : (p s).comp (stdFaceMap (1 : Fin 2)) = constSimplex 0 y := by
      ext t
      have ht : t = stdSimplex.vertex 0 := Subsingleton.elim t _
      rw [ht]
      simp only [Nat.reduceAdd, pathToSimplex, Fin.isValue, stdFaceMap, ContinuousMap.comp_assoc,
          ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex.map_vertex, ne_eq,
          one_ne_zero, not_false_eq_true, Fin.succAbove_ne_zero_zero,
          show stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0) = 0 from rfl,
          Path.coe_toContinuousMap, Path.source, constSimplex, ContinuousMap.const_apply, p]
    simp only [Nat.reduceAdd, bd, LinearMap.coe_comp, Finsupp.coe_lsum, Function.comp_apply,
        Finsupp.lsingle_apply, Finsupp.single_zero, Finsupp.sum_single_index,
        concreteBoundary_single, Finsupp.smul_single, smul_eq_mul, one_mul,
        Fin.sum_univ_two, Fin.isValue, h₁, Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, h₀,
        Nat.mod_succ, pow_one, Finsupp.single_neg, neg_mul, sub_eq_add_neg, LinearMap.add_apply,
        concreteMapChain_single, LinearMap.neg_apply, aug_single, T]
  refine ⟨T c, ?_⟩
  simpa only [Nat.reduceAdd, LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply, hc,
      Finsupp.lsingle_apply, Finsupp.single_zero, sub_zero] using LinearMap.congr_fun he c

private abbrev Fill_K (X : Type u) [TopologicalSpace X] := concreteSingularChainComplex ℚ X

private theorem Fill_d_succ (n : ℕ) (c : Ch X (n + 1)) :
    (Fill_K X).d (n + 1) n c = bd X n c :=
  congrArg (fun g : (Fill_K X).X (n + 1) ⟶ (Fill_K X).X n ↦ g c)
    (concreteSingularChainComplex_d_succ ℚ X n)

private theorem concrete_zero (f : C(X, Y)) (n : ℕ)
    (hf : singularHomologyMap ℚ f n = 0) :
    HomologicalComplex.homologyMap (concreteSingularChainMap ℚ f) n = 0 := by
  have he := congrArg (fun φ ↦ HomologicalComplex.homologyMap φ n)
    (singularChainComplexIsoConcrete_naturality ℚ f)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at he
  have hh : singularHomologyMap ℚ f n ≫ (singularHomologyIsoConcrete ℚ Y n).hom =
      (singularHomologyIsoConcrete ℚ X n).hom ≫
        HomologicalComplex.homologyMap (concreteSingularChainMap ℚ f) n := he
  apply (cancel_epi (singularHomologyIsoConcrete ℚ X n).hom).mp
  rw [← hh, hf, Limits.zero_comp, Limits.comp_zero]

private theorem fill_pos (f : C(X, Y)) (n : ℕ)
    (hf : singularHomologyMap ℚ f (n + 1) = 0)
    (c : Ch X (n + 1)) (hc : bd X n c = 0) :
    concreteMapChain ℚ f (n + 1) c ∈ (bd Y (n + 1)).range := by
  let m := n + 1
  let S := ShortComplex.mk ((Fill_K X).iCycles m) ((Fill_K X).d m n) ((Fill_K X).iCycles_d m n)
  have hs := S.exact_of_f_is_kernel ((Fill_K X).cyclesIsKernel m n (ChainComplex.next_nat_succ n))
  have hmem : c ∈ LinearMap.range S.f.hom := by
    rw [(ShortComplex.moduleCat_exact_iff_range_eq_ker S).mp hs]
    exact (Fill_d_succ n c).trans hc
  obtain ⟨z, hz⟩ := hmem
  change (Fill_K X).iCycles m z = c at hz
  let g := concreteSingularChainMap ℚ f
  let z' := HomologicalComplex.cyclesMap g m z
  have hz' : (Fill_K Y).homologyπ m z' = 0 := by
    have he := HomologicalComplex.homologyπ_naturality g m
    rw [show HomologicalComplex.homologyMap g m = 0 from concrete_zero f m hf,
      Limits.comp_zero] at he
    exact congrArg (fun a : (Fill_K X).cycles m ⟶ (Fill_K Y).homology m ↦ a z) he.symm
  let T := ShortComplex.mk ((Fill_K Y).toCycles (m + 1) m) ((Fill_K Y).homologyπ m)
    ((Fill_K Y).toCycles_comp_homologyπ (m + 1) m)
  have ht := T.exact_of_g_is_cokernel ((Fill_K Y).homologyIsCokernel (m + 1) m (ChainComplex.prev ℕ m))
  have hmem' : z' ∈ LinearMap.range T.f.hom := by
    rw [(ShortComplex.moduleCat_exact_iff_range_eq_ker T).mp ht]
    exact hz'
  obtain ⟨w, hw⟩ := hmem'
  change (Fill_K Y).toCycles (m + 1) m w = z' at hw
  refine ⟨w, ?_⟩
  calc
    bd Y m w = (Fill_K Y).d (m + 1) m w := (Fill_d_succ m w).symm
    _ = (Fill_K Y).iCycles m ((Fill_K Y).toCycles (m + 1) m w) :=
      congrArg (fun a : (Fill_K Y).X (m + 1) ⟶ (Fill_K Y).X m ↦ a w) ((Fill_K Y).toCycles_i (m + 1) m).symm
    _ = (Fill_K Y).iCycles m z' := by rw [hw]
    _ = concreteMapChain ℚ f m ((Fill_K X).iCycles m z) :=
      congrArg (fun a : (Fill_K X).cycles m ⟶ (Fill_K Y).X m ↦ a z)
        (HomologicalComplex.cyclesMap_i g m)
    _ = _ := by rw [hz]

private theorem null_fill (f : C(X, Y)) (hh : f.Nullhomotopic) {n : ℕ}
    (c : Ch X n) (hc : Cycle c) : concreteMapChain ℚ f n c ∈ (bd Y n).range := by
  obtain ⟨y, h⟩ := hh
  cases n with
  | zero => exact fill_zero f y (fun x ↦ (h.some.evalAt x).symm) c hc
  | succ n =>
    refine fill_pos f n ?_ c hc
    rw [singularHomologyMap_congr_homotopic ℚ h]
    let a : C(X, PUnit.{u + 1}) := .const _ PUnit.unit
    let b : C(PUnit.{u + 1}, Y) := .const _ y
    rw [show ContinuousMap.const X y = b.comp a from rfl, singularHomologyMap_comp]
    have : Subsingleton (SingularHomology ℚ (PUnit.{u + 1}) (n + 1)) :=
      contractible_singularHomology_subsingleton ℚ (Nat.succ_pos n)
    have hz : singularHomologyMap ℚ a (n + 1) = 0 :=
      ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
    rw [hz, Limits.zero_comp]

private theorem inc_injective (U : Set X) (n : ℕ) :
    Function.Injective (fun s : Simplex U n ↦ (mvInclUToX U).comp s) := by
  intro s t h
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (congrArg (fun g : Simplex X n ↦ g x) h)

private theorem supported_iff {U : Set X} {n : ℕ} (c : Ch X n) :
    Supported U c ↔ c ∈ (concreteMapChain ℚ (mvInclUToX U) n).range := by
  change Supported U c ↔ c ∈ range (Finsupp.mapDomain (fun s : Simplex U n ↦ (mvInclUToX U).comp s))
  rw [Finsupp.mem_range_mapDomain_iff _ (inc_injective U n)]
  constructor
  · intro h s hs
    by_contra hne
    have hm : ∀ x, s x ∈ U := fun x ↦ h s (Finsupp.mem_support_iff.mpr hne) (mem_range_self _)
    exact hs ⟨⟨fun x ↦ ⟨s x, hm x⟩, s.continuous.subtype_mk _⟩, rfl⟩
  · intro h s hs
    have hs' : s ∈ range (fun t : Simplex U n ↦ (mvInclUToX U).comp t) :=
      by_contra fun hn ↦ (Finsupp.mem_support_iff.mp hs) (h s hn)
    obtain ⟨t, rfl⟩ := hs'
    rintro _ ⟨x, rfl⟩
    exact (t x).property

private theorem cycle_of_inc (U : Set X) {n : ℕ} (c : Ch U n)
    (hc : Cycle (concreteMapChain ℚ (mvInclUToX U) n c)) : Cycle c := by
  cases n with
  | zero =>
    have he : (aug X).comp (concreteMapChain ℚ (mvInclUToX U) 0) = aug U :=
      Finsupp.lhom_ext fun s r ↦ by simp only [Nat.reduceAdd, LinearMap.coe_comp,
          Function.comp_apply, concreteMapChain_single, aug_single]
    exact (LinearMap.congr_fun he c).symm.trans hc
  | succ n =>
    have hi : Function.Injective (concreteMapChain ℚ (mvInclUToX U) n) :=
      Finsupp.mapDomain_injective (inc_injective U n)
    apply hi
    rw [map_zero]
    exact (LinearMap.congr_fun (concreteBoundary_comp_mapChain ℚ (mvInclUToX U) n) c).symm.trans hc

/-- A null-homotopic inclusion gives linear fillings in the larger set for
augmented cycles supported in the smaller one. -/
theorem local_fill {U V : Set X} (h : V ⊆ U)
    (hh : (⟨Set.inclusion h, continuous_inclusion h⟩ : C(↥V, ↥U)).Nullhomotopic) (n : ℕ) :
    ∃ L : Ch X n →ₗ[ℚ] Ch X (n + 1), ∀ c, Supported V c → Cycle c →
      bd X n (L c) = c ∧ Supported U (L c) := by
  let i := mvInclUToX U
  let j : C(↥V, ↥U) := ⟨Set.inclusion h, continuous_inclusion h⟩
  let m := concreteMapChain ℚ i (n + 1)
  obtain ⟨S, hS⟩ := lift_range ((bd X n).comp m)
  refine ⟨m.comp S, fun c hs hc ↦ ⟨hS c ?_, (supported_iff _).mpr ⟨S c, rfl⟩⟩⟩
  obtain ⟨v, rfl⟩ := (supported_iff c).mp hs
  obtain ⟨w, hw⟩ := null_fill j hh v (cycle_of_inc V v hc)
  refine ⟨w, ?_⟩
  calc
    bd X n (m w) = concreteMapChain ℚ i n (bd U n w) :=
      LinearMap.congr_fun (concreteBoundary_comp_mapChain ℚ i n) w
    _ = concreteMapChain ℚ i n (concreteMapChain ℚ j n v) := by rw [hw]
    _ = concreteMapChain ℚ (i.comp j) n v :=
      (LinearMap.congr_fun (concreteMapChain_comp ℚ i j n) v).symm
    _ = _ := rfl

end TopologyByExample.Lefschetz

end
end _Consolidated_006

-- Source: Lefschetz/Subdivision.lean
section _Consolidated_007

/-!
# Size and support of iterated singular subdivision

Subdivision keeps the images of the new simplices inside the original simplex. In a compact
metric space, a sufficiently high subdivision puts each new simplex inside a ball of
any prescribed positive radius.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

section

open Set Filter Topology

namespace TopologyByExample.Lefschetz

/-- Every simplex in the subdivision of a single simplex has image in that simplex's image. -/
theorem sd_range {X : Type*} [TopologicalSpace X] {n : ℕ} (s : Simplex X n) (k : ℕ)
    (t : Simplex X n)
    (ht : t ∈ (((sdSingular ℚ X n) ^ k) (Finsupp.single s 1)).support) :
    Set.range t ⊆ Set.range s := by
  classical
  rw [sdSingular_pow_single] at ht
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  rintro _ ⟨p, rfl⟩
  exact ⟨g p, rfl⟩

/-- Iterated subdivision eventually puts each simplex inside a ball of the prescribed radius. -/
theorem eventually_small {X : Type*} [MetricSpace X] [CompactSpace X] {δ : ℝ} (hd : 0 < δ)
    {n : ℕ} (s : Simplex X n) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ t ∈ (((sdSingular ℚ X n) ^ k) (Finsupp.single s 1)).support,
        ∃ x : X, Set.range t ⊆ Metric.ball x δ := by
  classical
  obtain ⟨centers, hcenters⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => Metric.ball x (δ / 2)) (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hd)⟩)
  have hcover (x : X) : Metric.ball x δ ∪ (Metric.closedBall x (δ / 2))ᶜ = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ Metric.closedBall x (δ / 2)
    · exact Or.inl (Metric.closedBall_subset_ball (half_lt_self hd) hy)
    · exact Or.inr hy
  choose K hK using fun x : X =>
    exists_sdSingular_pow_small_single ℚ Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl
      (hcover x) s
  refine eventually_atTop.mpr ⟨centers.sup K, fun k hk t ht => ?_⟩
  let p : stdSimplex ℝ (Fin (n + 1)) := stdSimplex.vertex 0
  obtain ⟨x, hx⟩ := mem_iUnion.mp (hcenters (mem_univ (t p)))
  obtain ⟨hxcenters, hxball⟩ := mem_iUnion.mp hx
  have hle : K x ≤ k := (Finset.le_sup hxcenters).trans hk
  have hpow : ((sdSingular ℚ X n) ^ k) (Finsupp.single s 1) =
      ((sdSingular ℚ X n) ^ (k - K x))
        (((sdSingular ℚ X n) ^ (K x)) (Finsupp.single s 1)) := by
    rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hle]
  rw [hpow] at ht
  rcases sdSingular_pow_preserves_small ℚ (k - K x) (hK x) t ht with hin | hout
  · exact ⟨x, hin⟩
  · exact ((hout (mem_range_self p)) (Metric.ball_subset_closedBall hxball)).elim

end TopologyByExample.Lefschetz

end
end _Consolidated_007

-- Source: Lefschetz/Support.lean
section _Consolidated_008

/-!
# Finite support for maps of singular chains

We will approximate a self-map by a chain operator whose values in
each degree are supported on a common finite set of singular simplices.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace TopologyByExample.Lefschetz

variable {A B C X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The basis vector indexed by a simplex or another label. -/
def vec (a : A) : A →₀ ℚ := Finsupp.single a 1

theorem expand (c : A →₀ ℚ) : c = ∑ i ∈ c.support, c i • vec i := by
  simp only [vec, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact (Finsupp.sum_single c).symm

/-- A nonzero coefficient in the image must come from some basis vector
in the support of the input. -/
theorem mem_image_support (L : (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ)) {c : A →₀ ℚ}
    {b : B} (hb : b ∈ (L c).support) : ∃ a ∈ c.support, b ∈ (L (vec a)).support := by
  classical
  by_contra! h
  have he := expand c
  apply Finsupp.mem_support_iff.mp hb
  rw [he, map_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [map_smul, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp (h i hi), smul_zero]

/-- Finite support uniformly over all inputs. -/
def FiniteOutput (L : (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ)) : Prop :=
  ∃ t : Finset B, ∀ x, (L x).support ⊆ t

theorem finiteOutput_of_columns (L : (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ)) (s : Finset B)
    (h : ∀ a, (L (vec a)).support ⊆ s) : FiniteOutput L := by
  refine ⟨s, fun x b hb ↦ ?_⟩
  obtain ⟨a, _, ha⟩ := mem_image_support L hb
  exact h a ha

theorem FiniteOutput.post {L : (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ)} (h : FiniteOutput L)
    (M : (B →₀ ℚ) →ₗ[ℚ] (C →₀ ℚ)) : FiniteOutput (M.comp L) := by
  classical
  obtain ⟨t, ht⟩ := h
  refine ⟨t.biUnion fun b ↦ (M (vec b)).support, fun x i hi ↦ ?_⟩
  obtain ⟨b, hb, hu⟩ := mem_image_support M (c := L x) hi
  exact Finset.mem_biUnion.mpr ⟨b, ht _ hb, hu⟩

theorem FiniteOutput.pre {L : (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ)} (h : FiniteOutput L)
    (M : (C →₀ ℚ) →ₗ[ℚ] (A →₀ ℚ)) : FiniteOutput (L.comp M) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun x ↦ ht (M x)⟩

/-- A column-by-column choice among finitely many operators preserves the bound. -/
theorem finiteOutput_choice {ι : Type*} [Finite ι] (L : ι → (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ))
    (h : ∀ i, FiniteOutput (L i)) (M : (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ))
    (hm : ∀ a, ∃ i, M (vec a) = L i (vec a)) : FiniteOutput M := by
  classical
  let := Fintype.ofFinite ι
  choose t ht using h
  apply finiteOutput_of_columns M (Finset.univ.biUnion t)
  intro a b hb
  obtain ⟨i, hi⟩ := hm a
  rw [hi] at hb
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht i _ hb⟩

theorem Supported.mono {U W : Set X} {c : Ch X n} (h : Supported U c) (hw : U ⊆ W) :
    Supported W c := fun s hs ↦ (h s hs).trans hw

/-- Every simplex in a boundary is a face of a simplex in the chain. -/
theorem mem_boundary {c : Ch X (n + 1)} {t : Simplex X n} (ht : t ∈ (bd X n c).support) :
    ∃ s ∈ c.support, ∃ i : Fin (n + 2), s.comp (stdFaceMap i) = t := by
  obtain ⟨s, hs, h⟩ := mem_image_support _ ht
  refine ⟨s, hs, ?_⟩
  classical
  by_contra! he
  apply Finsupp.mem_support_iff.mp h
  rw [vec, bd, concreteBoundary_single, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (he i).symm, smul_zero]

theorem face_support {s : Simplex X (n + 1)} {t : Simplex X n}
    (ht : t ∈ (bd X n (vec s)).support) : ∃ i : Fin (n + 2), s.comp (stdFaceMap i) = t := by
  obtain ⟨u, hu, h⟩ := mem_boundary ht
  have : u = s := by simpa only [vec, ne_eq, one_ne_zero, not_false_eq_true,
      Finsupp.support_single, Finset.mem_singleton] using hu
  exact this ▸ h

theorem Supported.boundary {U : Set X} {c : Ch X (n + 1)} (h : Supported U c) :
    Supported U (bd X n c) := by
  intro t ht
  obtain ⟨s, hs, i, rfl⟩ := mem_boundary ht
  exact fun _ ⟨x, hx⟩ ↦ h _ hs ⟨stdFaceMap i x, hx⟩

/-- Two linear maps that agree on the columns occurring in a chain agree on the chain. -/
theorem eq_on_support {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L M : (A →₀ ℚ) →ₗ[ℚ] V) {c : A →₀ ℚ}
    (h : ∀ a ∈ c.support, L (vec a) = M (vec a)) : L c = M c := by
  have he := expand c
  rw [he, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [map_smul, map_smul, h i hi]

end TopologyByExample.Lefschetz

end
end _Consolidated_008

-- Source: Lefschetz/LocalScale.lean
section _Consolidated_009

/-!
# Uniform scales for local contractions

Choose a common radius by applying the Lebesgue number lemma to
neighbourhoods which contract in balls of a prescribed radius.
Iterating backwards gives a finite sequence of contraction scales.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

open Set Topology Metric

namespace TopologyByExample.Lefschetz

private theorem shrink {X : Type*} [MetricSpace X] [CompactSpace X]
    (lc : LocallyContractibleSpace X)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ x : X, ∃ h : ball x (2 * δ) ⊆ ball x (ε / 2),
      (ContinuousMap.inclusion h).Nullhomotopic := by
  choose V hs hv hn using fun x : X ↦ lc x (ball x (ε / 4))
    (ball_mem_nhds x (by positivity))
  have hcov : univ ⊆ ⋃ x, interior (V x) :=
    fun x _ ↦ mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hv x)⟩
  obtain ⟨d, hd, hc⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun _ ↦ isOpen_interior) hcov
  refine ⟨min (d / 2) ε, by positivity, min_le_right _ _, fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := hc x trivial
  have h₁ : ball x (2 * min (d / 2) ε) ⊆ V y :=
    (ball_subset_ball (by linarith [min_le_left (d / 2) ε] :
      2 * min (d / 2) ε ≤ d)).trans (hy.trans interior_subset)
  have hxy : dist y x < ε / 4 := by
    rw [dist_comm]
    exact hs y (interior_subset (hy (mem_ball_self hd)))
  have h₂ : ball y (ε / 4) ⊆ ball x (ε / 2) := by
    intro z hz
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z y x]
  exact ⟨h₁.trans ((hs y).trans h₂), ((hn y).comp_left (.inclusion h₁)).comp_right (.inclusion h₂)⟩

/-- Inclusions of nested balls that contract over a finite number of stages. -/
theorem scales {X : Type*} [MetricSpace X] [CompactSpace X] (lc : LocallyContractibleSpace X)
    (D : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Monotone r ∧ r D ≤ ε ∧ ∀ n < D, ∀ x : X,
      ∃ h : ball x (2 * r n) ⊆ ball x (r (n + 1) / 2),
        (⟨Set.inclusion h, continuous_inclusion h⟩ :
          C(↥(ball x (2 * r n)), ↥(ball x (r (n + 1) / 2)))).Nullhomotopic := by
  induction D with
  | zero => exact ⟨fun _ ↦ ε, fun _ ↦ he, monotone_const, le_rfl, by simp⟩
  | succ D ih =>
    obtain ⟨s, hs, hm, hD, hc⟩ := ih
    obtain ⟨δ, hd, hle, hδ⟩ := shrink lc (hs 0)
    let r : ℕ → ℝ := fun n ↦ Nat.casesOn n δ s
    refine ⟨r, ?_, monotone_nat_of_le_succ ?_, hD, ?_⟩
    · rintro (_ | n)
      · exact hd
      · exact hs n
    · rintro (_ | n)
      · exact hle
      · exact hm (Nat.le_succ n)
    · rintro (_ | n) h
      · exact hδ
      · exact hc n (Nat.lt_of_succ_lt_succ h)

end TopologyByExample.Lefschetz

end _Consolidated_009

-- Source: Lefschetz/Columns.lean
section _Consolidated_010

/-!
# A finite approximation indexed by vertex labels

For each nonempty set of vertex labels we choose a centre and a linear
filling operator. The approximate image of a simplex is obtained by
filling the approximate image of its boundary. Linearity forces the
latter to vanish when a label repeats. Indeed, all faces with fewer
labels already have zero input, and the others use the same operator,
which can be pulled out of the sum over faces.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace TopologyByExample.Lefschetz

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}

/-- The labels of the vertices of a singular simplex. -/
def labels (a : X → Fin m) (s : Simplex X n) : Finset (Fin m) :=
  Finset.univ.image fun i ↦ a (s (stdSimplex.vertex i))

theorem labels_nonempty (a : X → Fin m) (s : Simplex X n) : (labels a s).Nonempty :=
  ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

theorem labels_mono (a : X → Fin m) {s : Simplex X (n + 1)} {t : Simplex X n}
    (ht : t ∈ (bd X n (vec s)).support) : labels a t ⊆ labels a s := by
  obtain ⟨i, rfl⟩ := face_support ht
  intro j hj
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_image.mpr ⟨i.succAbove k, Finset.mem_univ _,
    by simp [stdFaceMap, stdSimplex.map_vertex]⟩

theorem aug_bd (c : Ch X 1) : aug X (bd X 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [Nat.reduceAdd, map_zero]
  | add x y hx hy => simp only [Nat.reduceAdd, map_add, hx, hy, add_zero]
  | single s q =>
    simp only [Nat.reduceAdd, bd, concreteBoundary_single, Finsupp.smul_single, smul_eq_mul,
        one_mul, Fin.sum_univ_two, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
        pow_zero, Nat.mod_succ, pow_one, Finsupp.single_neg, neg_mul, map_add, aug_single,
        map_neg, add_neg_cancel]

theorem bd_bd (c : Ch X (n + 2)) : bd X n (bd X (n + 1) c) = 0 :=
  LinearMap.congr_fun (concreteBoundary_comp_concreteBoundary ℚ X n) c

/-- Data for a recursive replacement of simplices by singular chains. -/
structure Scheme (X : Type*) [TopologicalSpace X] (m : ℕ) where
  /-- A vertex receives one of finitely many labels. -/
  label : X → Fin m
  /-- Centre associated to each set of labels. -/
  center : Finset (Fin m) → X
  /-- A choice of filling in each dimension and for each set of labels. -/
  fill : ∀ n : ℕ, Finset (Fin m) → Ch X n →ₗ[ℚ] Ch X (n + 1)

namespace Scheme

variable (P : Scheme X m)

/-- Replace vertices by centres and successively fill the boundaries. -/
def approx : ∀ j : ℕ, Ch X j →ₗ[ℚ] Ch X j
  | 0 => Finsupp.linearCombination ℚ fun s ↦ vec (constSimplex 0 (P.center (labels P.label s)))
  | j + 1 => Finsupp.linearCombination ℚ fun s ↦
    P.fill j (labels P.label s) (approx j (bd X j (vec s)))

theorem approx_zero (s : Simplex X 0) :
    P.approx 0 (vec s) = vec (constSimplex 0 (P.center (labels P.label s))) := by
  rw [approx, vec, Finsupp.linearCombination_single, one_smul]

theorem approx_succ (s : Simplex X (n + 1)) :
    P.approx (n + 1) (vec s) = P.fill n (labels P.label s) (P.approx n (bd X n (vec s))) := by
  rw [approx, vec, Finsupp.linearCombination_single, one_smul]
  rfl

theorem approx_aug (c : Ch X 0) : aug X (P.approx 0 c) = aug X c := by
  apply eq_on_support ((aug X).comp (P.approx 0)) (aug X)
  intro s _
  rw [LinearMap.comp_apply, approx_zero, vec, vec, aug_single, aug_single]

theorem finite_approx (j : ℕ) : FiniteOutput (P.approx j) := by
  classical
  induction j with
  | zero =>
    apply finiteOutput_of_columns _ (Finset.univ.image fun a ↦ constSimplex 0 (P.center a))
    intro s
    rw [approx_zero, vec, Finsupp.support_single _ one_ne_zero]
    exact Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
  | succ j ih =>
    refine finiteOutput_choice (fun a ↦ (P.fill j a).comp ((P.approx j).comp (bd X j)))
      (fun a ↦ (ih.pre _).post _) _ (fun s ↦ ⟨labels P.label s, P.approx_succ s⟩)

private theorem same_labels {s : Simplex X 1} (h : (labels P.label s).card ≤ 1)
    {t : Simplex X 0} (ht : t ∈ (bd X 0 (vec s)).support) :
    labels P.label t = labels P.label s := by
  have hsub := labels_mono P.label ht
  have hp := Finset.card_pos.mpr (labels_nonempty P.label t)
  exact Finset.eq_of_subset_of_card_le hsub (h.trans hp)

/-- A simplex with repeated vertex label has zero approximate boundary.
This does not require any chain map identity for the filling operators. -/
theorem boundary_zero (j : ℕ) (s : Simplex X (j + 1)) (h : (labels P.label s).card ≤ j + 1) :
    P.approx j (bd X j (vec s)) = 0 := by
  induction j with
  | zero =>
    let u := vec (constSimplex 0 (P.center (labels P.label s)))
    have he := eq_on_support (P.approx 0) ((aug X).smulRight u)
      (c := bd X 0 (vec s)) (by
        intro t ht
        rw [approx_zero, P.same_labels h ht, LinearMap.smulRight_apply,
          show aug X (vec t) = 1 from aug_single t 1, one_smul])
    rw [he, LinearMap.smulRight_apply, aug_bd, zero_smul]
  | succ j ih =>
    let M := (P.fill j (labels P.label s)).comp ((P.approx j).comp (bd X j))
    have he := eq_on_support (P.approx (j + 1)) M (c := bd X (j + 1) (vec s)) (by
      intro t ht
      change P.approx (j + 1) (vec t) = P.fill j _ (P.approx j (bd X j (vec t)))
      rw [approx_succ]
      by_cases heq : labels P.label t = labels P.label s
      · rw [heq]
      have hlt := Finset.card_lt_card (show labels P.label t ⊂ labels P.label s from
        ⟨labels_mono P.label ht, fun hst ↦ heq (Finset.Subset.antisymm
          (labels_mono P.label ht) hst)⟩)
      rw [ih t (by omega), map_zero, map_zero])
    rw [he]
    simp only [M, LinearMap.comp_apply, bd_bd, map_zero]

end Scheme

end TopologyByExample.Lefschetz

end
end _Consolidated_010

-- Source: Lefschetz/Retract.lean
section _Consolidated_011

/-!
# A chain retraction onto rational homology

Choose cycle representatives for every homology class and a projection
which on cycles takes the homology class. A chain homotopy measures the
difference between the resulting projection onto representatives and
the identity on chains.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace TopologyByExample.Lefschetz

/-- The cycle condition for ordinary (unaugmented) homology. -/
def ClosedChain {X : Type*} [TopologicalSpace X] : ∀ {n : ℕ}, Ch X n → Prop
  | 0, _ => True
  | n + 1, c => bd X n c = 0

/-- A splitting of the singular chain complex, natural on homology. -/
structure Retraction (X : Type*) [TopologicalSpace X] where
  /-- Projection extending the homology class map on cycles. -/
  proj : ∀ n, Ch X n →ₗ[ℚ] SingularHomology ℚ X n
  /-- Chosen representatives. -/
  rep : ∀ n, SingularHomology ℚ X n →ₗ[ℚ] Ch X n
  /-- Chain homotopy from the identity to projection onto representatives. -/
  hom : ∀ n, Ch X n →ₗ[ℚ] Ch X (n + 1)
  /-- Representatives have the prescribed class. -/
  proj_rep : ∀ n z, proj n (rep n z) = z
  /-- Every representative is a cycle. -/
  closed_rep : ∀ n z, ClosedChain (rep n z)
  /-- Boundaries have zero class. -/
  proj_bd : ∀ n c, proj n (bd X n c) = 0
  /-- The homotopy identity at degree zero. -/
  zero : ∀ c, bd X 0 (hom 0 c) + rep 0 (proj 0 c) = c
  /-- The homotopy identity in positive degree. -/
  succ : ∀ n c, bd X (n + 1) (hom (n + 1) c) + hom n (bd X n c) +
    rep (n + 1) (proj (n + 1) c) = c
  /-- The homology class of a pushed-forward cycle. -/
  naturality : ∀ (f : C(X, X)) n (c : Ch X n), ClosedChain c →
    proj n (concreteMapChain ℚ f n c) = singularHomologyMap ℚ f n (proj n c)

end TopologyByExample.Lefschetz

end
end _Consolidated_011

-- Source: Lefschetz/Uniform.lean
section _Consolidated_012

/-!
# A common subdivision depth for finitely supported operators

A family of chain operators with finite output support in finitely many degrees admits
one subdivision depth at which all its output simplices have small images.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

section

open Filter

namespace TopologyByExample.Lefschetz

/-- Subdivide chains carried by a prescribed finite set of simplices uniformly. -/
theorem eventually_small_on {X : Type*} [MetricSpace X] [CompactSpace X] {δ : ℝ}
    (hd : 0 < δ) {n : ℕ} (t : Finset (Simplex X n)) :
    ∀ᶠ k : ℕ in atTop, ∀ c : Ch X n, c.support ⊆ t →
      ∀ u ∈ (((sdSingular ℚ X n) ^ k) c).support, ∃ x, Set.range u ⊆ Metric.ball x δ := by
  have h : ∀ᶠ k : ℕ in atTop, ∀ s ∈ t, ∀ u ∈ (((sdSingular ℚ X n) ^ k) (vec s)).support,
      ∃ x, Set.range u ⊆ Metric.ball x δ :=
    t.finite_toSet.eventually_all.mpr fun s _ ↦ eventually_small hd s
  filter_upwards [h] with k hk c hc u hu
  obtain ⟨s, hs, hsu⟩ := mem_image_support ((sdSingular ℚ X n) ^ k) hu
  exact hk s (hc hs) u hsu

/-- If the operators have finite output support and vanish in high degrees, sufficiently many
subdivisions put every simplex in every output chain inside a ball of the prescribed radius. -/
theorem uniform_small {X : Type*} [MetricSpace X] [CompactSpace X] {δ : ℝ} (hd : 0 < δ)
    (L : ∀ n, Ch X n →ₗ[ℚ] Ch X (n + 1)) (hfin : ∀ n, FiniteOutput (L n))
    (ht : ∃ D, ∀ n ≥ D, L n = 0) :
    ∀ᶠ k : ℕ in atTop, ∀ n c, ∀ t ∈ (((sdSingular ℚ X (n + 1)) ^ k) (L n c)).support,
      ∃ x, Set.range t ⊆ Metric.ball x δ := by
  classical
  obtain ⟨D, hD⟩ := ht
  choose support hsupport using hfin
  have hsmall := (Finset.range D).finite_toSet.eventually_all.mpr
    (fun n _ ↦ eventually_small_on hd (support n))
  filter_upwards [hsmall] with k hk n c t ht
  by_cases hn : n < D
  · exact hk n (Finset.mem_range.mpr hn) (L n c) (hsupport n c) t ht
  · simp only [hD n (Nat.le_of_not_gt hn), LinearMap.zero_apply, map_zero, Finsupp.support_zero,
      Finset.notMem_empty] at ht

end TopologyByExample.Lefschetz

end
end _Consolidated_012

-- Source: Lefschetz/Control.lean
section _Consolidated_013

/-!
# Local chain identities for a labelled approximation

We work on simplices contained in small balls. When the dimension
increases by one, the approximate boundary is supported close enough
to the chosen centre to be filled in the next ball. Above the dimension
bound on the cover, repeated labels make the approximate boundary zero.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace TopologyByExample.Lefschetz

open Metric

variable {X : Type*} [MetricSpace X] {m D : ℕ}

/-- Metric control on the centres, labels and fillings in a scheme. -/
structure Control (P : Scheme X m) (f : C(X, X)) (D : ℕ) (r : ℕ → ℝ) (δ : ℝ) : Prop where
  /-- The radii are positive. -/
  pos : ∀ n, 0 < r n
  /-- More room is allowed in higher degrees. -/
  mono : Monotone r
  /-- A ball of radius δ has at most D + 1 labels. -/
  order : ∀ x, (P.label '' ball x δ).ncard ≤ D + 1
  /-- Any nonempty subset of the nearby labels gives a centre close to the image of x. -/
  close : ∀ x (A : Finset (Fin m)), A.Nonempty → ↑A ⊆ P.label '' ball x δ →
    dist (P.center A) (f x) < r 0 / 2
  /-- The chosen linear operators fill sufficiently small cycles. -/
  fills : ∀ n < D, ∀ A c, Supported (ball (P.center A) (2 * r n)) c → Cycle c →
    bd X n (P.fill n A c) = c ∧ Supported (ball (P.center A) (r (n + 1) / 2)) (P.fill n A c)

namespace Control

variable {P : Scheme X m} {f : C(X, X)} {r : ℕ → ℝ} {δ : ℝ} (h : Control P f D r δ)

theorem nearby {n : ℕ} {s : Simplex X n} {x : X} (hs : range s ⊆ ball x δ) :
    ↑(labels P.label s) ⊆ P.label '' ball x δ := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  exact ⟨s (stdSimplex.vertex j), hs ⟨_, rfl⟩, rfl⟩

private theorem face_nearby {n : ℕ} {s : Simplex X (n + 1)} {t : Simplex X n} {x : X}
    (hs : range s ⊆ ball x δ) (ht : t ∈ (bd X n (vec s)).support) :
    range t ⊆ ball x δ := by
  obtain ⟨i, rfl⟩ := face_support ht
  exact fun _ ⟨u, hu⟩ ↦ hs ⟨stdFaceMap i u, hu⟩

private def Respects (P : Scheme X m) : ∀ n, Simplex X n → Prop
  | 0, _ => True
  | n + 1, s => bd X n (P.approx (n + 1) (vec s)) = P.approx n (bd X n (vec s))

private theorem cycle_of_faces {n : ℕ} (s : Simplex X (n + 1))
    (he : ∀ t ∈ (bd X n (vec s)).support, Respects P n t) :
    Cycle (P.approx n (bd X n (vec s))) := by
  cases n with
  | zero => rw [Cycle, P.approx_aug, aug_bd]
  | succ n =>
    have heq := eq_on_support ((bd X n).comp (P.approx (n + 1)))
      ((P.approx n).comp (bd X n)) (c := bd X (n + 1) (vec s)) he
    rw [Cycle]
    simpa only [LinearMap.comp_apply, bd_bd, map_zero] using heq

include h

private theorem control (n : ℕ) (hn : n ≤ D) (s : Simplex X n) (x : X)
    (hs : range s ⊆ ball x δ) :
    Supported (ball (f x) (r n)) (P.approx n (vec s)) ∧ Respects P n s := by
  induction n with
  | zero =>
    refine ⟨?_, trivial⟩
    rw [P.approx_zero]
    intro t ht z hz
    have ht' : t = constSimplex 0 (P.center (labels P.label s)) := by
      simpa only [Nat.reduceAdd, vec, ne_eq, one_ne_zero, not_false_eq_true,
          Finsupp.support_single, Finset.mem_singleton] using ht
    subst t
    obtain ⟨u, rfl⟩ := hz
    change dist (P.center (labels P.label s)) (f x) < r 0
    exact (h.close x _ (labels_nonempty _ _) (nearby hs)).trans (half_lt_self (h.pos 0))
  | succ n ih =>
    let A := labels P.label s
    have hnear := h.close x A (labels_nonempty _ _) (nearby hs)
    have hr := h.mono (Nat.zero_le n)
    have hr' := h.mono (Nat.zero_le (n + 1))
    have hi := fun t ht ↦ ih (Nat.le_of_succ_le hn) t (face_nearby hs ht)
    have hc := cycle_of_faces s (fun t ht ↦ (hi t ht).2)
    have hsupp : Supported (ball (P.center A) (2 * r n)) (P.approx n (bd X n (vec s))) := by
      intro u hu z hz
      obtain ⟨t, ht, htu⟩ := mem_image_support (P.approx n) hu
      have hz' := mem_ball.mp ((hi t ht).1 u htu hz)
      rw [mem_ball]
      linarith [dist_triangle_right z (P.center A) (f x), h.pos 0]
    obtain ⟨hb, hf⟩ := h.fills n hn A _ hsupp hc
    rw [Respects, P.approx_succ]
    refine ⟨hf.mono ?_, hb⟩
    intro z hz
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z (P.center A) (f x)]

/-- The approximation stays in a prescribed ball around the image. -/
theorem supported (n : ℕ) (hn : n ≤ D) (s : Simplex X n) (x : X)
    (hs : range s ⊆ ball x δ) :
    Supported (ball (f x) (r n)) (P.approx n (vec s)) :=
  (h.control n hn s x hs).1

/-- Keep only the first D + 1 degrees of the approximation. -/
def truncate (P : Scheme X m) (D n : ℕ) : Ch X n →ₗ[ℚ] Ch X n :=
  if n ≤ D then P.approx n else 0

theorem chain (n : ℕ) (s : Simplex X (n + 1)) (hs : ∃ x, range s ⊆ ball x δ) :
    bd X n (truncate P D (n + 1) (vec s)) = truncate P D n (bd X n (vec s)) := by
  obtain ⟨x, hx⟩ := hs
  by_cases hl : n + 1 ≤ D
  · rw [truncate, if_pos hl, truncate, if_pos (Nat.le_of_succ_le hl)]
    exact (h.control _ hl s x hx).2
  rw [truncate, if_neg hl, LinearMap.zero_apply, map_zero, truncate]
  split
  · symm
    apply P.boundary_zero
    rw [← ncard_coe_finset]
    exact (ncard_le_ncard (nearby hx)).trans ((h.order x).trans (by omega))
  · rfl

/-- If the displacement is at least the two error bounds then every simplex
in the approximation is disjoint from its input simplex. -/
theorem separate (hm : ∀ x, r D + δ ≤ dist (f x) x) (n : ℕ) (s : Simplex X n)
    (hs : ∃ x, range s ⊆ ball x δ) :
    ∀ t ∈ (truncate P D n (vec s)).support, Disjoint (range s) (range t) := by
  obtain ⟨x, hx⟩ := hs
  rw [truncate]
  split
  · rename_i hn
    intro t ht
    apply disjoint_left.mpr
    intro z hz hzt
    have h₁ := mem_ball.mp (hx hz)
    have h₂ := mem_ball.mp ((h.control n hn s x hx).1 t ht hzt)
    linarith [dist_triangle_left (f x) x z, h.mono hn, hm x]
  · simp only [LinearMap.zero_apply, Finsupp.support_zero, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true]

end Control

end TopologyByExample.Lefschetz

end
end _Consolidated_013

-- Source: Lefschetz/UniformRep.lean
section _Consolidated_014

/-!
# A common subdivision depth for homology representatives

A finite basis of each homology group bounds the support of every chosen representative
in that degree. When homology vanishes in high degrees, one subdivision depth suffices
to make all chosen representatives small.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

section

open Filter

namespace TopologyByExample.Lefschetz

/-- In finite-dimensional, bounded homology, sufficiently many subdivisions make
all chosen representatives small. -/
theorem uniform_rep {X : Type*} [MetricSpace X] [CompactSpace X] {d : ℕ} {δ : ℝ}
    (A : Retraction X) (hd : 0 < δ) (hf : ∀ n, Module.Finite ℚ (SingularHomology ℚ X n))
    (hv : ∀ n, d < n → Subsingleton (SingularHomology ℚ X n)) :
    ∀ᶠ k : ℕ in atTop, ∀ n z,
      ∀ t ∈ (((sdSingular ℚ X n) ^ k) (A.rep n z)).support,
        ∃ x, Set.range t ⊆ Metric.ball x δ := by
  classical
  let (n : ℕ) : Module.Finite ℚ (SingularHomology ℚ X n) := hf n
  let b (n : ℕ) := Module.finBasis ℚ (SingularHomology ℚ X n)
  let B (n : ℕ) := (A.rep n).comp (b n).repr.symm.toLinearMap
  let support (n : ℕ) : Finset (Simplex X n) :=
    Finset.univ.biUnion fun i => (A.rep n (b n i)).support
  have hsupport (n : ℕ) (z : SingularHomology ℚ X n) : (A.rep n z).support ⊆ support n := by
    intro t ht
    have ht' : t ∈ (B n ((b n).repr z)).support := by simpa [B] using ht
    obtain ⟨i, _, hi⟩ := mem_image_support (B n) ht'
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa [B, vec] using hi⟩
  have hsmall : ∀ᶠ k : ℕ in atTop, ∀ n ∈ Finset.range (d + 1),
      ∀ c : Ch X n, c.support ⊆ support n →
        ∀ t ∈ (((sdSingular ℚ X n) ^ k) c).support, ∃ x, Set.range t ⊆ Metric.ball x δ :=
    ((Finset.range (d + 1)).finite_toSet.eventually_all).mpr fun n _ =>
      eventually_small_on hd (support n)
  filter_upwards [hsmall] with k hk n z t ht
  by_cases hn : n ≤ d
  · exact hk n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) _ (hsupport n z) t ht
  · let : Subsingleton (SingularHomology ℚ X n) := hv n (Nat.lt_of_not_ge hn)
    have hz : z = 0 := Subsingleton.elim _ _
    simp only [hz, map_zero, Finsupp.support_zero, Finset.notMem_empty] at ht

end TopologyByExample.Lefschetz

end
end _Consolidated_014

-- Source: Lefschetz/Choose.lean
section _Consolidated_015

/-!
# A controlled scheme from a dimension bound

Choose successively smaller radii for local contractions, then choose
a finite labelling so that nearby points have close images. For each
set of labels, one of its centres determines a local filling operator.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace TopologyByExample.Lefschetz

open Metric

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Choose a controlled approximation through degree D with at most q + 1
labels near each point. The two bounds are kept separate for use in higher degrees. -/
theorem choose_scheme [Nonempty X] (lc : LocallyContractibleSpace X)
    (f : C(X, X)) {q D : ℕ} (hD : CoveringDimLe X q) (hle : q ≤ D)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (m : ℕ) (P : Scheme X m) (r : ℕ → ℝ) (δ : ℝ),
      0 < δ ∧ r D + δ ≤ ε ∧ Control P f D r δ ∧
        (∀ x, (P.label '' ball x δ).ncard ≤ q + 1) ∧
        (∀ x z, z ∈ ball x δ → dist (f z) (f x) < r 0) ∧
        ∀ g : C(X, X), (∀ x, dist (g x) (f x) < r 0 / 2 / 2) →
          Control P g D r δ ∧ (∀ x z, z ∈ ball x δ → dist (g z) (g x) < r 0) := by
  classical
  obtain ⟨r, hr, hm, htop, hb⟩ := scales lc D (half_pos he)
  obtain ⟨m, c, a, d, hd, ha⟩ := label_cover f hD (half_pos (half_pos (hr 0)))
  let δ := min d (ε / 2)
  have hδ (x : X) : ball x δ ⊆ ball x d := ball_subset_ball (min_le_left _ _)
  let u (A : Finset (Fin m)) := if h : A.Nonempty then c h.choose else Classical.arbitrary X
  have hex (n : ℕ) (A : Finset (Fin m)) :
      ∃ L : Ch X n →ₗ[ℚ] Ch X (n + 1), n < D → ∀ z,
        Supported (ball (u A) (2 * r n)) z → Cycle z →
          bd X n (L z) = z ∧ Supported (ball (u A) (r (n + 1) / 2)) (L z) := by
    by_cases hn : n < D
    · obtain ⟨h, hh⟩ := hb n hn (u A)
      obtain ⟨L, hL⟩ := local_fill h hh n
      exact ⟨L, fun _ ↦ hL⟩
    · exact ⟨0, fun h ↦ (hn h).elim⟩
  choose L hL using hex
  have ho (x : X) : (a '' ball x δ).ncard ≤ q + 1 :=
    (ncard_le_ncard (image_mono (hδ x))).trans (ha x).1
  let P : Scheme X m := ⟨a, u, L⟩
  have aux (g : C(X, X)) (hg : ∀ x, dist (g x) (f x) < r 0 / 2 / 2) :
      Control P g D r δ ∧ (∀ x z, z ∈ ball x δ → dist (g z) (g x) < r 0) := by
    refine ⟨⟨hr, hm, fun x ↦ (ho x).trans (Nat.add_le_add_right hle 1), ?_,
      fun n hn A ↦ hL n A hn⟩, ?_⟩
    · intro x A hA hs
      change dist (u A) (g x) < r 0 / 2
      dsimp only [u]
      rw [dif_pos hA]
      obtain ⟨z, hz, heq⟩ := hs hA.choose_spec
      change a z = _ at heq
      rw [← heq]
      linarith [(ha x).2 z (hδ x hz), hg x, dist_triangle_right (c (a z)) (g x) (f x)]
    · intro x z hz
      have h₁ := (ha x).2 z (hδ x hz)
      have h₂ := (ha z).2 z (mem_ball_self hd)
      linarith [dist_triangle_left (f z) (f x) (c (a z)), hg x, hg z,
        dist_triangle_right (g z) (g x) (f x), dist_triangle (g z) (f z) (f x)]
  have af := aux f (fun x ↦ by rw [dist_self]; exact half_pos (half_pos (hr 0)))
  exact ⟨m, P, r, δ, lt_min hd (half_pos he),
    by linarith [show δ ≤ ε / 2 from min_le_right _ _], af.1, ho, af.2, aux⟩

end TopologyByExample.Lefschetz

end
end _Consolidated_015

-- Source: Lefschetz/Comparison.lean
section _Consolidated_016

/-!
# Comparing a labelled approximation with the induced singular map

On a small simplex, subtract the homotopy already constructed on its
boundary from the difference of the two images. The resulting cycle
lies in the ball used for the next filling and so bounds there. This
constructs a comparison on cycles degree by degree.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

noncomputable section

open Set Metric

namespace TopologyByExample.Lefschetz

private theorem supported_sub {X : Type*} [TopologicalSpace X] {U : Set X} {n : ℕ}
    {a b : Ch X n} (ha : Supported U a) (hb : Supported U b) : Supported U (a - b) := by
  intro s hs
  by_cases h : s ∈ a.support
  · exact ha s h
  apply hb
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.notMem_support_iff.mp h] at hs
  simpa only [Finsupp.mem_support_iff, ne_eq, zero_sub, neg_eq_zero] using hs

namespace Control

variable {X : Type*} [MetricSpace X] {m D : ℕ} {P : Scheme X m}
  {f : C(X, X)} {r : ℕ → ℝ} {δ : ℝ} (h : Control P f D r δ)

private def difference (P : Scheme X m) (f : C(X, X)) (n : ℕ) : Ch X n →ₗ[ℚ] Ch X n :=
  P.approx n - concreteMapChain ℚ f n

include h

private theorem difference_supported
    (hf : ∀ x z, z ∈ ball x δ → dist (f z) (f x) < r 0)
    {n : ℕ} (hn : n ≤ D) (s : Simplex X n) (x : X) (hs : range s ⊆ ball x δ) :
    Supported (ball (f x) (r n)) (difference P f n (vec s)) := by
  refine supported_sub (h.supported n hn s x hs) ?_
  intro t ht z hz
  have he : t = f.comp s := by simpa only [vec, concreteMapChain_single, ne_eq, one_ne_zero,
      not_false_eq_true, Finsupp.support_single, Finset.mem_singleton] using ht
  subst t
  obtain ⟨u, rfl⟩ := hz
  exact lt_of_lt_of_le (hf x _ (hs ⟨u, rfl⟩)) (h.mono (Nat.zero_le n))

private theorem fill_columns {n : ℕ} (hn : n < D) (L : Ch X n →ₗ[ℚ] Ch X n)
    (hl : ∀ (s : Simplex X n) (x : X), range s ⊆ ball x δ →
      Supported (ball (f x) (r n)) (L (vec s)) ∧ Cycle (L (vec s))) :
    ∃ J : Ch X n →ₗ[ℚ] Ch X (n + 1),
      (∀ (s : Simplex X n) (x : X), range s ⊆ ball x δ →
        Supported (ball (f x) (r (n + 1))) (J (vec s))) ∧
      ∀ c : Ch X n, (∀ s ∈ c.support, ∃ x, range s ⊆ ball x δ) → bd X n (J c) = L c := by
  let J : Ch X n →ₗ[ℚ] Ch X (n + 1) :=
    Finsupp.linearCombination ℚ fun s ↦ P.fill n (labels P.label s) (L (vec s))
  have hJ (s : Simplex X n) (x : X) (hs : range s ⊆ ball x δ) :
      Supported (ball (f x) (r (n + 1))) (J (vec s)) ∧ bd X n (J (vec s)) = L (vec s) := by
    let A := labels P.label s
    have hA : ↑A ⊆ P.label '' ball x δ := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨s (stdSimplex.vertex j), hs ⟨_, rfl⟩, rfl⟩
    have hc := h.close x A (labels_nonempty _ _) hA
    obtain ⟨hu, hv⟩ := hl s x hs
    have hb : ball (f x) (r n) ⊆ ball (P.center A) (2 * r n) := by
      intro y hy
      rw [mem_ball] at hy ⊢
      linarith [dist_triangle_right y (P.center A) (f x), h.mono (Nat.zero_le n), h.pos 0]
    obtain ⟨he, ht⟩ := h.fills n hn A _ (hu.mono hb) hv
    have hvec : J (vec s) = P.fill n A (L (vec s)) := by
      rw [show J = _ from rfl, vec, Finsupp.linearCombination_single, one_smul]
      rfl
    rw [hvec]
    refine ⟨ht.mono ?_, he⟩
    intro y hy
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y (P.center A) (f x), h.mono (Nat.zero_le (n + 1))]
  refine ⟨J, fun s x hs ↦ (hJ s x hs).1, fun c hs ↦ ?_⟩
  apply eq_on_support ((bd X n).comp J) L
  intro s hmem
  obtain ⟨x, hx⟩ := hs s hmem
  exact (hJ s x hx).2

private theorem compare_columns (hf : ∀ x z, z ∈ ball x δ → dist (f z) (f x) < r 0)
    (n : ℕ) (hn : n < D) :
    ∃ J : Ch X n →ₗ[ℚ] Ch X (n + 1),
      (∀ (s : Simplex X n) (x : X), range s ⊆ ball x δ →
        Supported (ball (f x) (r (n + 1))) (J (vec s))) ∧
      ∀ c : Ch X n, ClosedChain c → (∀ s ∈ c.support, ∃ x, range s ⊆ ball x δ) →
        bd X n (J c) = difference P f n c := by
  induction n with
  | zero =>
    have hc (s : Simplex X 0) (x : X) (hs : range s ⊆ ball x δ) :
        Supported (ball (f x) (r 0)) (difference P f 0 (vec s)) ∧
        Cycle (difference P f 0 (vec s)) := by
      refine ⟨h.difference_supported hf hn.le s x hs, ?_⟩
      rw [Cycle, difference, LinearMap.sub_apply, map_sub, P.approx_aug, vec,
        concreteMapChain_single, aug_single, aug_single, sub_self]
    obtain ⟨J, hu, hv⟩ := h.fill_columns hn _ hc
    exact ⟨J, hu, fun c _ ↦ hv c⟩
  | succ n ih =>
    obtain ⟨J, hu, hv⟩ := ih (Nat.lt_of_succ_lt hn)
    let L := difference P f (n + 1) - J.comp (bd X n)
    have hl (s : Simplex X (n + 1)) (x : X) (hs : range s ⊆ ball x δ) :
        Supported (ball (f x) (r (n + 1))) (L (vec s)) ∧ Cycle (L (vec s)) := by
      have hfaces (t) (ht : t ∈ (bd X n (vec s)).support) : range t ⊆ ball x δ := by
        obtain ⟨i, rfl⟩ := face_support ht
        exact fun _ ⟨u, hz⟩ ↦ hs ⟨stdFaceMap i u, hz⟩
      constructor
      · refine supported_sub (h.difference_supported hf hn.le s x hs) ?_
        intro u hmem
        obtain ⟨t, ht, htu⟩ := mem_image_support J (c := bd X n (vec s)) hmem
        exact hu t x (hfaces t ht) u htu
      · have hc : ClosedChain (bd X n (vec s)) := by
          cases n with
          | zero => trivial
          | succ n => exact bd_bd _
        have hbd := hv _ hc (fun t ht ↦ ⟨x, hfaces t ht⟩)
        have he := h.chain n s ⟨x, hs⟩
        rw [truncate, if_pos hn.le, truncate, if_pos (Nat.le_of_succ_le hn.le)] at he
        have hm := LinearMap.congr_fun (concreteBoundary_comp_mapChain ℚ f n) (vec s)
        rw [Cycle, show L = difference P f (n + 1) - J.comp (bd X n) from rfl,
          LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hbd]
        change bd X n (P.approx (n + 1) (vec s) - concreteMapChain ℚ f (n + 1) (vec s)) -
          (P.approx n (bd X n (vec s)) - concreteMapChain ℚ f n (bd X n (vec s))) = 0
        rw [map_sub, he]
        exact sub_eq_zero.mpr (congrArg (P.approx n (bd X n (vec s)) - ·) hm)
    obtain ⟨K, hk, he⟩ := h.fill_columns hn L hl
    refine ⟨K, hk, fun c hc hs ↦ ?_⟩
    rw [he c hs, show L = difference P f (n + 1) - J.comp (bd X n) from rfl,
      LinearMap.sub_apply, LinearMap.comp_apply, show bd X n c = 0 from hc, map_zero, sub_zero]

/-- On small cycles the approximation and pushforward by the original map
differ by a boundary. -/
theorem comparison (hf : ∀ x z, z ∈ ball x δ → dist (f z) (f x) < r 0)
    (n : ℕ) (hn : n < D) (c : Ch X n) (hc : ClosedChain c)
    (hs : ∀ s ∈ c.support, ∃ x, range s ⊆ ball x δ) :
    ∃ w : Ch X (n + 1), bd X n w = P.approx n c - concreteMapChain ℚ f n c := by
  obtain ⟨J, _, he⟩ := h.compare_columns hf n hn
  exact ⟨J c, he c hc hs⟩

end Control

end TopologyByExample.Lefschetz

end
end _Consolidated_016

-- Source: Lefschetz/Classes.lean
section _Consolidated_017

/-!
# The homology action of a finite approximation

Subdivision replaces a representative by a homologous cycle. Once each
simplex is small enough for comparison, the approximation of this cycle
represents the image of the original class under the continuous map.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

noncomputable section

open Set Metric

namespace TopologyByExample.Lefschetz

section Subdivision

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- Subdivision preserves cycles. -/
theorem ClosedChain.subdivide {c : Ch X n} (hc : ClosedChain c) (k : ℕ) :
    ClosedChain (((sdSingular ℚ X n) ^ k) c) := by
  cases n with
  | zero => trivial
  | succ n =>
    change bd X n c = 0 at hc
    change bd X n (((sdSingular ℚ X (n + 1)) ^ k) c) = 0
    have h := LinearMap.congr_fun (concreteBoundary_comp_sdSingular_pow ℚ X n k) c
    refine h.trans ?_
    change ((sdSingular ℚ X n) ^ k) (bd X n c) = 0
    rw [hc, map_zero]

/-- Subdivision preserves the class of a cycle. -/
theorem Retraction.proj_subdivide (A : Retraction X) {c : Ch X n} (hc : ClosedChain c)
    (k : ℕ) : A.proj n (((sdSingular ℚ X n) ^ k) c) = A.proj n c := by
  cases n with
  | zero =>
    rw [sdSingular_zero, ← Module.End.one_eq_id, one_pow, Module.End.one_eq_id,
      LinearMap.id_apply]
  | succ n =>
    change bd X n c = 0 at hc
    have h := LinearMap.congr_fun (homotopySingularIter_identity ℚ X n k) c
    change bd X (n + 1) (homotopySingularIter ℚ X (n + 1) k c) +
      homotopySingularIter ℚ X n k (bd X n c) = c - ((sdSingular ℚ X (n + 1)) ^ k) c at h
    rw [hc, map_zero, add_zero] at h
    symm
    rw [← sub_eq_zero, ← map_sub, ← h, A.proj_bd]

end Subdivision

/-- The approximation on sufficiently subdivided representatives induces the original
continuous map on homology in each degree below the control bound. -/
theorem Retraction.approx_class {X : Type*} [MetricSpace X] {m D : ℕ} {P : Scheme X m}
    {f : C(X, X)} {r : ℕ → ℝ} {δ : ℝ} (A : Retraction X) (h : Control P f D r δ)
    (hf : ∀ x z, z ∈ ball x δ → dist (f z) (f x) < r 0) (n : ℕ) (hn : n < D)
    (k : ℕ) (z : SingularHomology ℚ X n)
    (hs : ∀ s ∈ (((sdSingular ℚ X n) ^ k) (A.rep n z)).support, ∃ x, range s ⊆ ball x δ) :
    A.proj n (P.approx n (((sdSingular ℚ X n) ^ k) (A.rep n z))) =
      singularHomologyMap ℚ f n z := by
  have hc := (A.closed_rep n z).subdivide k
  obtain ⟨w, hw⟩ := h.comparison hf n hn _ hc hs
  have he := A.proj_bd n w
  rw [hw, map_sub, sub_eq_zero, A.naturality f n _ hc,
    A.proj_subdivide (A.closed_rep n z), A.proj_rep] at he
  exact he

end TopologyByExample.Lefschetz

end
end _Consolidated_017
/-!
# Consolidated module `TopologyByExample.Theorems.Consolidated.LefschetzPart02`

Consolidated from 4 open-problem solution module(s).

This file was consolidated by Antigravity (Google's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

-- Source: Lefschetz/Split.lean
section _Consolidated_001

/-!
# Splitting the singular chain complex over the rationals

A section of the boundary map on its range gives a projection onto cycles by
subtracting a chosen lift of the boundary. Choosing representatives of homology
then splits each cycle into a representative and a boundary. Lifting this last
boundary gives a chain homotopy from the identity to the projection onto the
chosen representatives. The projection to homology is natural on cycles.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

noncomputable section

open CategoryTheory

namespace TopologyByExample.Lefschetz

variable {X : Type*} [TopologicalSpace X]

private abbrev K (X : Type*) [TopologicalSpace X] := concreteSingularChainComplex ℚ X
private abbrev Z (X : Type*) [TopologicalSpace X] (n : ℕ) := (K X).cycles n

private def cls (n : ℕ) : Z X n →ₗ[ℚ] SingularHomology ℚ X n :=
  ((K X).homologyπ n ≫ (singularHomologyIsoConcrete ℚ X n).inv).hom

private theorem cls_surjective (n : ℕ) : Function.Surjective (cls (X := X) n) :=
  (ModuleCat.epi_iff_surjective ((K X).homologyπ n ≫
    (singularHomologyIsoConcrete ℚ X n).inv)).mp inferInstance

private theorem cls_zero (n : ℕ) (z : Z X n) :
    cls n z = 0 ↔ ∃ w : Ch X (n + 1), (K X).toCycles (n + 1) n w = z := by
  let S := ShortComplex.mk ((K X).toCycles (n + 1) n) ((K X).homologyπ n)
    ((K X).toCycles_comp_homologyπ (n + 1) n)
  have hS := S.exact_of_g_is_cokernel ((K X).homologyIsCokernel (n + 1) n (ChainComplex.prev ℕ n))
  change (singularHomologyIsoConcrete ℚ X n).symm.toLinearEquiv ((K X).homologyπ n z) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff]
  change z ∈ LinearMap.ker S.g.hom ↔ z ∈ LinearMap.range S.f.hom
  rw [(ShortComplex.moduleCat_exact_iff_range_eq_ker S).mp hS]

private theorem cls_naturality (f : C(X, X)) (n : ℕ) (z : Z X n) :
    cls n (HomologicalComplex.cyclesMap (concreteSingularChainMap ℚ f) n z) =
      singularHomologyMap ℚ f n (cls n z) := by
  let e := singularHomologyIsoConcrete ℚ X n
  let g := concreteSingularChainMap ℚ f
  have he := congrArg (fun φ ↦ HomologicalComplex.homologyMap φ n)
    (singularChainComplexIsoConcrete_naturality ℚ f)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at he
  have hh : singularHomologyMap ℚ f n ≫ e.hom =
      e.hom ≫ HomologicalComplex.homologyMap g n := he
  have hi : e.inv ≫ singularHomologyMap ℚ f n =
      HomologicalComplex.homologyMap g n ≫ e.inv := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← hh, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h :
      (K X).homologyπ n ≫ e.inv ≫ singularHomologyMap ℚ f n =
        HomologicalComplex.cyclesMap g n ≫ (K X).homologyπ n ≫ e.inv := by
    rw [hi, HomologicalComplex.homologyπ_naturality_assoc]
  exact congrArg (fun m : Z X n ⟶ SingularHomology ℚ X n ↦ m z) h.symm

private theorem d_succ (n : ℕ) (c : Ch X (n + 1)) :
    (K X).d (n + 1) n c = bd X n c :=
  congrArg (fun g : (K X).X (n + 1) ⟶ (K X).X n ↦ g c)
    (concreteSingularChainComplex_d_succ ℚ X n)

private theorem cycles_bd (n : ℕ) (c : Ch X (n + 1)) :
    (K X).iCycles n ((K X).toCycles (n + 1) n c) = bd X n c := by
  have he := congrArg (fun g : (K X).X (n + 1) ⟶ (K X).X n ↦ g c)
    ((K X).toCycles_i (n + 1) n)
  exact he.trans (d_succ n c)

private theorem closed_cycle (n : ℕ) (z : Z X n) : ClosedChain ((K X).iCycles n z) := by
  cases n with
  | zero => trivial
  | succ n =>
    change bd X n ((K X).iCycles (n + 1) z) = 0
    rw [← d_succ]
    exact congrArg (fun g : Z X (n + 1) ⟶ (K X).X n ↦ g z)
      ((K X).iCycles_d (n + 1) n)

private theorem lift_closed {n : ℕ} (c : Ch X n) (hc : ClosedChain c) :
    ∃ z : Z X n, (K X).iCycles n z = c := by
  let j := (ComplexShape.down ℕ).next n
  let S := ShortComplex.mk ((K X).iCycles n) ((K X).d n j) ((K X).iCycles_d n j)
  have hS := S.exact_of_f_is_kernel ((K X).cyclesIsKernel n j rfl)
  change c ∈ LinearMap.range S.f.hom
  rw [(ShortComplex.moduleCat_exact_iff_range_eq_ker S).mp hS]
  change (K X).d n ((ComplexShape.down ℕ).next n) c = 0
  cases n with
  | zero => simp
  | succ n =>
    rw [ChainComplex.next_nat_succ, d_succ]
    exact hc

/-- Choose preimages linearly on the subspace of boundaries and extend to all chains. -/
private theorem boundary_section (X : Type*) [TopologicalSpace X] (n : ℕ) :
    ∃ s : Ch X n →ₗ[ℚ] Ch X (n + 1), ∀ c, bd X n (s (bd X n c)) = bd X n c := by
  let d := bd X n
  obtain ⟨S, hS⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  refine ⟨S.comp d.range.subtype.leftInverse, fun c ↦ ?_⟩
  let v := d.rangeRestrict c
  change d (S (d.range.subtype.leftInverse (d.range.subtype v))) = v.val
  rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr d.range.subtype_injective)]
  exact congrArg Subtype.val (LinearMap.congr_fun hS v)

private def part (s : ∀ n, Ch X n →ₗ[ℚ] Ch X (n + 1)) : ∀ n, Ch X n →ₗ[ℚ] Ch X n
  | 0 => LinearMap.id
  | n + 1 => LinearMap.id - (s n).comp (bd X n)

private theorem part_closed (s : ∀ n, Ch X n →ₗ[ℚ] Ch X (n + 1))
    (hs : ∀ n c, bd X n (s n (bd X n c)) = bd X n c) (n : ℕ) (c : Ch X n) :
    ClosedChain (part s n c) := by
  cases n with
  | zero => trivial
  | succ n =>
    change bd X n (c - s n (bd X n c)) = 0
    rw [map_sub, hs, sub_self]

private theorem part_eq (s : ∀ n, Ch X n →ₗ[ℚ] Ch X (n + 1))
    (n : ℕ) (c : Ch X n) (hc : ClosedChain c) : part s n c = c := by
  cases n with
  | zero => rfl
  | succ n =>
    change c - s n (bd X n c) = c
    change bd X n c = 0 at hc
    rw [hc, map_zero, sub_zero]

/-- Retract the rational singular complex of an arbitrary space onto its homology,
with the induced map on cycles given by singular homology functoriality. -/
theorem exists_retraction (X : Type*) [TopologicalSpace X] : Nonempty (Retraction X) := by
  choose s hs using boundary_section X
  choose r hr using fun n ↦ (cls (X := X) n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (cls_surjective n))
  let R (n : ℕ) : SingularHomology ℚ X n →ₗ[ℚ] Ch X n :=
    ((K X).iCycles n).hom.comp (r n)
  let P (n : ℕ) : Ch X n →ₗ[ℚ] SingularHomology ℚ X n :=
    (cls n).comp (((K X).iCycles n).hom.leftInverse.comp (part s n))
  let H (n : ℕ) : Ch X n →ₗ[ℚ] Ch X (n + 1) :=
    (s n).comp (part s n - (R n).comp (P n))
  have hp (n : ℕ) (c : Ch X n) (z : Z X n) (hz : (K X).iCycles n z = part s n c) :
      P n c = cls n z := by
    change cls n (((K X).iCycles n).hom.leftInverse (part s n c)) = cls n z
    rw [← hz]
    exact congrArg (cls n) (LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective _).mp inferInstance)) z)
  have hpz (n : ℕ) (z : Z X n) : P n ((K X).iCycles n z) = cls n z :=
    hp n _ z (part_eq s n _ (closed_cycle n z)).symm
  have hpb (n : ℕ) (c : Ch X (n + 1)) : P n (bd X n c) = 0 := by
    rw [← cycles_bd, hpz]
    exact (cls_zero n _).mpr ⟨c, rfl⟩
  have hhom (n : ℕ) (c : Ch X n) : bd X n (H n c) = part s n c - R n (P n c) := by
    obtain ⟨z, hz⟩ := lift_closed _ (part_closed s hs n c)
    have hcls : cls n (z - r n (P n c)) = 0 := by
      rw [map_sub, ← hp n c z hz, sub_eq_zero]
      exact (LinearMap.congr_fun (hr n) (P n c)).symm
    obtain ⟨w, hw⟩ := (cls_zero n _).mp hcls
    have hw' : bd X n w = part s n c - R n (P n c) := by
      rw [← cycles_bd, hw, map_sub, hz]
      rfl
    change bd X n (s n (part s n c - R n (P n c))) = _
    rw [← hw', hs]
  refine ⟨⟨P, R, H, ?_, ?_, hpb, ?_, ?_, ?_⟩⟩
  · intro n z
    exact (hpz n (r n z)).trans (LinearMap.congr_fun (hr n) z)
  · intro n z
    exact closed_cycle n (r n z)
  · intro c
    rw [hhom, sub_add_cancel]
    rfl
  · intro n c
    have h : H n (bd X n c) = s n (bd X n c) := by
      have hcl : ClosedChain (bd X n c) := by
        rw [← cycles_bd]
        exact closed_cycle n _
      change s n (part s n (bd X n c) - R n (P n (bd X n c))) = _
      rw [hpb, map_zero, sub_zero, part_eq s n _ hcl]
    rw [hhom, h]
    change c - s n (bd X n c) - _ + _ + _ = _
    abel
  · intro f n c hc
    obtain ⟨z, rfl⟩ := lift_closed c hc
    let g := concreteSingularChainMap ℚ f
    have he : (K X).iCycles n (HomologicalComplex.cyclesMap g n z) =
        concreteMapChain ℚ f n ((K X).iCycles n z) :=
      congrArg (fun m : Z X n ⟶ (K X).X n ↦ m z) (HomologicalComplex.cyclesMap_i g n)
    rw [← he, hpz, hpz]
    exact cls_naturality f n z

end TopologyByExample.Lefschetz

end
end _Consolidated_001

-- Source: Lefschetz/Finite.lean
section _Consolidated_002

/-!
# Rational homology and covering dimension

Apply the approximation to the identity map. Arbitrary representatives
can be subdivided until they are small, so the approximating operator
surjects onto homology after projection. It uses finitely many simplices
in each degree and is zero on small chains above the dimension bound.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace TopologyByExample.Lefschetz

open Metric

variable {X : Type*} [MetricSpace X] [CompactSpace X] {d : ℕ}

omit [CompactSpace X] in
theorem empty_homology [IsEmpty X] (n : ℕ) :
    Subsingleton (SingularHomology ℚ X n) := by
  obtain ⟨A⟩ := exists_retraction X
  constructor
  intro a b
  have h : A.rep n a = A.rep n b := by
    ext s
    exact isEmptyElim (s (stdSimplex.vertex 0))
  exact Function.LeftInverse.injective (A.proj_rep n) h

/-- For a compact locally contractible metric space of covering dimension at most d,
rational homology is finite-dimensional and vanishes in degrees greater than d. -/
theorem finite_homology (lc : LocallyContractibleSpace X) (hd : CoveringDimLe X d) (n : ℕ) :
    Module.Finite ℚ (SingularHomology ℚ X n) ∧
      (d < n → Subsingleton (SingularHomology ℚ X n)) := by
  classical
  cases isEmpty_or_nonempty X with
  | inl he =>
    have := empty_homology (X := X) n
    exact ⟨inferInstance, fun _ ↦ this⟩
  | inr hne =>
    obtain ⟨A⟩ := exists_retraction X
    obtain ⟨m, P, r, δ, hδ, _, h, ho, hf, _⟩ :=
      choose_scheme lc (.id X) hd (le_max_left d (n + 1)) zero_lt_one
    have surj (z : SingularHomology ℚ X n) :
        ∃ c : Ch X n, (∀ s ∈ c.support, ∃ x, range s ⊆ ball x δ) ∧
          A.proj n (P.approx n c) = z := by
      obtain ⟨k, hk⟩ := (eventually_small_on hδ (A.rep n z).support).exists
      have hs := hk (A.rep n z) Finset.Subset.rfl
      refine ⟨_, hs, ?_⟩
      have hz := A.approx_class h hf n (by omega) k z hs
      rw [singularHomologyMap_id] at hz
      exact hz
    constructor
    · obtain ⟨t, ht⟩ := P.finite_approx n
      apply Module.Finite.of_fg_top
      refine Submodule.fg_def.mpr ⟨_, t.finite_toSet.image (fun s ↦ A.proj n (vec s)), ?_⟩
      apply Submodule.eq_top_iff'.mpr
      intro z
      obtain ⟨c, _, hc⟩ := surj z
      rw [← hc, expand (P.approx n c), map_sum]
      apply Submodule.sum_mem
      intro s hs
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, ht c hs, rfl⟩)
    · intro hn
      cases n with
      | zero => omega
      | succ j =>
        have hz (z : SingularHomology ℚ X (j + 1)) : z = 0 := by
          obtain ⟨c, hs, hc⟩ := surj z
          have hzero : P.approx (j + 1) c = 0 := by
            apply eq_on_support (P.approx (j + 1)) 0 (c := c)
            intro s hsc
            obtain ⟨x, hx⟩ := hs s hsc
            rw [P.approx_succ, P.boundary_zero j s, map_zero, LinearMap.zero_apply]
            rw [← ncard_coe_finset]
            exact (ncard_le_ncard (Control.nearby hx)).trans ((ho x).trans hn)
          rw [← hc, hzero, map_zero]
        exact ⟨fun a b ↦ (hz a).trans (hz b).symm⟩

end TopologyByExample.Lefschetz

end
end _Consolidated_002

-- Source: Lefschetz/Obstruction.lean
section _Consolidated_003

/-!
# The chain trace obstruction on small simplices

Compose the approximation with the homotopy to homology representatives.
Subdivide the resulting chains and the representatives to one common
depth so that they are small. On small simplices the homotopy identity
recovers the subdivided approximation, which misses its input. On large
simplices every term is small. In both cases the diagonal is zero, so
the alternating trace of the induced maps vanishes.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace TopologyByExample.Lefschetz

variable {X : Type*} [MetricSpace X]

private theorem bd_sd (n k : ℕ) (c : Ch X (n + 1)) :
    bd X n (((sdSingular ℚ X (n + 1)) ^ k) c) =
      ((sdSingular ℚ X n) ^ k) (bd X n c) :=
  LinearMap.congr_fun (concreteBoundary_comp_sdSingular_pow ℚ X n k) c

private theorem separated_diagonal {n : ℕ} (k : ℕ) (s : Simplex X n) (c : Ch X n)
    (h : ∀ t ∈ c.support, Disjoint (range s) (range t)) :
    ((sdSingular ℚ X n) ^ k) c s = 0 := by
  by_contra hne
  obtain ⟨t, ht, hs⟩ := mem_image_support ((sdSingular ℚ X n) ^ k)
    (Finsupp.mem_support_iff.mpr hne)
  have hx : s (stdSimplex.vertex 0) ∈ range s := mem_range_self _
  exact disjoint_left.mp (h t ht) hx (sd_range t k s hs hx)

/-- An approximation missing all its small input simplices forces zero Lefschetz number. -/
theorem obstruction [CompactSpace X] {d m : ℕ} {δ : ℝ} {r : ℕ → ℝ}
    {P : Scheme X m} {f : C(X, X)} (hd : 0 < δ)
    (h : Control P f (d + 1) r δ)
    (hf : ∀ x z, z ∈ Metric.ball x δ → dist (f z) (f x) < r 0)
    (hm : ∀ x, r (d + 1) + δ ≤ dist (f x) x)
    (hfin : ∀ n, Module.Finite ℚ (SingularHomology ℚ X n))
    (hv : ∀ n, d < n → Subsingleton (SingularHomology ℚ X n)) :
    number f = 0 := by
  obtain ⟨A⟩ := exists_retraction X
  let T := Control.truncate P (d + 1)
  let L (n : ℕ) := (A.hom n).comp (T n)
  have hl (n : ℕ) : FiniteOutput (L n) := by
    apply FiniteOutput.post
    dsimp only [T, Control.truncate]
    split
    · exact P.finite_approx n
    · exact ⟨∅, fun _ ↦ by simp⟩
  have hL (n : ℕ) (hn : d + 2 ≤ n) : L n = 0 := by
    simp [L, T, Control.truncate, show ¬ n ≤ d + 1 by omega]
  obtain ⟨k, hk, hj⟩ := ((uniform_small hd L hl ⟨d + 2, hL⟩).and
    (uniform_rep A hd hfin hv)).exists
  let R (n : ℕ) := ((sdSingular ℚ X (n + 1)) ^ k).comp (L n)
  let p (n : ℕ) := (A.proj n).comp (T n)
  let j (n : ℕ) := ((sdSingular ℚ X n) ^ k).comp (A.rep n)
  have hp (n : ℕ) : (singularHomologyMap ℚ f n).hom = (p n).comp (j n) := by
    apply LinearMap.ext
    intro z
    by_cases hn : d < n
    · have := hv n hn
      exact Subsingleton.elim _ _
    · dsimp only [p, j, T, LinearMap.comp_apply, Control.truncate]
      rw [if_pos (show n ≤ d + 1 by omega)]
      exact (A.approx_class h hf n (by omega) k z (hj n z)).symm
  rw [number_eq_sum f (d + 2) (fun n hn ↦ hv n (by omega))]
  simp only [hp]
  refine supertrace (Simplex X) (bd X) R (fun n ↦ (hl n).post _)
    (fun n ↦ ↥(SingularHomology ℚ X n)) p j ?_ ?_ (d + 3)
    (fun n hn ↦ by simp [R, hL n (by omega)])
  · intro s
    have hs : ∃ x, range s ⊆ Metric.ball x δ := by
      refine ⟨s (stdSimplex.vertex 0), ?_⟩
      rintro _ ⟨t, rfl⟩
      rw [Subsingleton.elim t (stdSimplex.vertex 0)]
      exact Metric.mem_ball_self hd
    change (bd X 0 (((sdSingular ℚ X 1) ^ k) (A.hom 0 (T 0 (vec s)))) +
      ((sdSingular ℚ X 0) ^ k) (A.rep 0 (A.proj 0 (T 0 (vec s))))) s = 0
    rw [bd_sd, ← map_add, A.zero]
    exact separated_diagonal k s _ (h.separate hm 0 s hs)
  · intro n s
    by_cases hs : ∃ x, range s ⊆ Metric.ball x δ
    · change (bd X (n + 1) (((sdSingular ℚ X (n + 2)) ^ k)
          (A.hom (n + 1) (T (n + 1) (vec s)))) +
        ((sdSingular ℚ X (n + 1)) ^ k) (A.hom n (T n (bd X n (vec s)))) +
        ((sdSingular ℚ X (n + 1)) ^ k)
          (A.rep (n + 1) (A.proj (n + 1) (T (n + 1) (vec s))))) s = 0
      have hb : bd X n (T (n + 1) (vec s)) = T n (bd X n (vec s)) := h.chain n s hs
      rw [bd_sd, ← hb, ← map_add, ← map_add, A.succ]
      exact separated_diagonal k s _ (h.separate hm _ _ hs)
    · have hsum {a b c : ℚ} (ha : a = 0) (hb : b = 0) (hc : c = 0) : a + b + c = 0 := by
        simp [ha, hb, hc]
      rw [Finsupp.add_apply, Finsupp.add_apply]
      refine hsum ?_ ?_ ?_
      · apply Finsupp.notMem_support_iff.mp
        intro ht
        obtain ⟨t, ht', i, he⟩ := mem_boundary ht
        obtain ⟨x, hx⟩ := hk _ _ t ht'
        apply hs
        rw [← he]
        refine ⟨x, ?_⟩
        rintro _ ⟨v, rfl⟩
        exact hx ⟨stdFaceMap i v, rfl⟩
      · exact Finsupp.notMem_support_iff.mp (fun ht ↦ hs (hk _ _ s ht))
      · exact Finsupp.notMem_support_iff.mp (fun ht ↦ hs (hj _ _ s ht))

end TopologyByExample.Lefschetz

end
end _Consolidated_003

-- Source: Lefschetz/FixedPoint.lean
section _Consolidated_004

/-!
# The Lefschetz fixed-point theorem

A fixed-point-free map of a compact metric space has a positive minimum
displacement. Use this as a bound on the approximation error to force
vanishing of the Lefschetz number. Compact CW complexes satisfy the
required dimension and local contractibility hypotheses.

This file was written by Codex (OpenAI's AI model) working under the direction of Lucas Wiman.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace TopologyByExample.Lefschetz

variable {X : Type*} [MetricSpace X] [CompactSpace X] (hdim : ∃ d, CoveringDimLe X d)

/- Lefschetz fixed-point theorem for finite-dimensional locally contractible
compact metric spaces. -/
include hdim in
theorem lefschetz_of_locallyContractible (lc : LocallyContractibleSpace X)
    (f : C(X, X)) (hn : number f ≠ 0) : ∃ x, f x = x := by
  obtain ⟨d, hD⟩ := hdim
  have h := finite_homology lc hD
  cases isEmpty_or_nonempty X with
  | inl he =>
    have hz : (singularHomologyMap ℚ f 0).hom = 0 := by
      have := empty_homology (X := X) 0
      exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _
    apply (hn _).elim
    rw [number_eq_sum f 0 (fun n _ ↦ empty_homology n)]
    simp [hz]
  | inr hne =>
    obtain ⟨x, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (f.continuous.dist continuous_id).continuousOn
    by_contra! hfree
    have hε : 0 < dist (f x) x := dist_pos.mpr (hfree x)
    obtain ⟨m, P, r, δ, hd, he, hc, _, hf, _⟩ :=
      choose_scheme lc f hD (Nat.le_succ d) hε
    exact hn (obstruction hd hc hf (fun y ↦ he.trans (hmin (mem_univ y)))
      (fun n ↦ (h n).1) (fun n ↦ (h n).2))


end TopologyByExample.Lefschetz
end
end _Consolidated_004

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped nonZeroDivisors TensorProduct
namespace TopologyByExample

/- 扩张系数与单纯链中的任意直和交换。 -/
private def changeCoeffs (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℚ)
    [PreservesColimitsOfSize.{0,0} F] (A : ModuleCat.{0} ℤ) :
    sigmaConst.obj (F.obj A) ≅ sigmaConst.{0}.obj A ⋙ F :=
  NatIso.ofComponents (fun S : Type ↦ (PreservesCoproduct.iso F (fun _ : S ↦ A)).symm)
    (by
      intro S T f
      dsimp [sigmaConst]
      apply Sigma.hom_ext
      intro i
      simp only [Sigma.ι_comp_map'_assoc, ι_comp_sigmaComparison,
        ι_comp_sigmaComparison_assoc, Category.id_comp, ← F.map_comp, Sigma.ι_comp_map'])

private def changeChains (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℚ)
    [PreservesColimitsOfSize.{0,0} F] [F.Additive] (A : ModuleCat.{0} ℤ) (S : SSet.{0}) :
    S.chainComplex (F.obj A) ≅ (F.mapHomologicalComplex _).obj (S.chainComplex A) := by
  let e : S ⋙ sigmaConst.obj (F.obj A) ≅ (S ⋙ sigmaConst.obj A) ⋙ F :=
    Functor.isoWhiskerLeft S (changeCoeffs F A)
  refine (alternatingFaceMapComplex _).mapIso e ≪≫ ?_
  exact eqToIso (congrArg (fun G ↦ G.obj (S ⋙ sigmaConst.obj A))
    (map_alternatingFaceMapComplex F).symm)

/- 在 ℤ 上张量乘 ℚ 是正合的，因此同调有理化保持秩。 -/
private theorem rational_rank (M : ModuleCat.{0} ℤ) :
    Module.finrank ℚ ((ModuleCat.extendScalars (algebraMap ℤ ℚ)).obj M) =
      Module.finrank ℤ M := by
  change Module.finrank ℚ (ℚ ⊗[ℤ] M) = _
  rw [IsFractionRing.finrank_right_eq ℤ ℚ]
  have : IsLocalizedModule ℤ⁰ (TensorProduct.mk ℤ ℚ M 1) :=
    IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  exact @IsLocalizedModule.finrank_eq ℤ M (ℚ ⊗[ℤ] M) _ _ _ _ _ ℤ⁰ (TensorProduct.mk ℤ ℚ M 1) this le_rfl

private theorem homology_rank (X : Type) [TopologicalSpace X] (n : ℕ) :
    Module.finrank ℚ (SingularHomology ℚ X n) =
      Module.finrank ℤ ((((singularChainComplexFunctor (ModuleCat ℤ)).obj
        (.of ℤ ℤ)).obj (.of X)).homology n) := by
  let F := ModuleCat.extendScalars.{0,0,0} (algebraMap ℤ ℚ)
  have hflat : (algebraMap ℤ ℚ).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have : PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  let S := TopCat.toSSet.obj (TopCat.of X)
  let A := ModuleCat.of ℤ ℤ
  let e : ModuleCat.of ℚ (ULift.{0} ℚ) ≅ F.obj A :=
    LinearEquiv.toModuleIso (ULift.moduleEquiv.trans
      (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).symm)
  let i := ((SSet.chainComplexFunctor (ModuleCat ℚ)).mapIso e).app S ≪≫ changeChains F A S
  let k := S.chainComplex A
  let j : ((F.mapHomologicalComplex _).obj k).homology n ≅ F.obj (k.homology n) :=
    (k.sc n).mapHomologyIso F
  exact ((HomologicalComplex.homologyMapIso i n ≪≫ j).toLinearEquiv.finrank_eq).trans
    (rational_rank (k.homology n))

end TopologyByExample
end

noncomputable section
open Set Metric Topology
open scoped NNReal
namespace TopologyByExample.Lefschetz

/- 取最大分离集作标号。一个小球内的标号经平移、缩放后构成半径二的球内的分离集。 -/
private theorem net {X : Type} [MetricSpace X] [CompactSpace X] {r : ℝ} (hr : 0 < r) :
    ∃ (m : ℕ) (c : Fin m → X) (a : X → Fin m), (∀ x, dist x (c (a x)) ≤ r) ∧
      ∀ i j, i ≠ j → r < dist (c i) (c j) := by
  classical
  let ε : ℝ≥0 := ⟨r, hr.le⟩
  have he : 0 < ε := hr
  obtain ⟨N, _, hN, hc⟩ := exists_finite_isCover_of_isCompact (ε := ε / 2)
    (by positivity) (isCompact_univ (X := X))
  have hb : packingNumber ε (univ : Set X) ≠ ⊤ := by
    have h := packingNumber_two_mul_le_externalCoveringNumber (ε / 2) (univ : Set X)
    rw [mul_div_cancel₀ _ (by norm_num)] at h
    exact ne_of_lt (lt_of_le_of_lt (h.trans hc.externalCoveringNumber_le_encard)
      (encard_lt_top_iff.mpr hN))
  let S := maximalSeparatedSet ε (univ : Set X)
  have hs : S.Finite := encard_ne_top_iff.mp ((encard_maximalSeparatedSet hb) ▸ hb)
  let := hs.fintype
  let e := Fintype.equivFin S
  have hex (x : X) : ∃ y : S, dist x y.val ≤ r := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp
      ((isCover_maximalSeparatedSet hb).subset_iUnion_closedBall (mem_univ x))
    exact ⟨⟨y, hy⟩, hxy⟩
  choose b h using hex
  refine ⟨_, fun i ↦ (e.symm i).val, fun x ↦ e (b x), fun x ↦ by simpa using h x, ?_⟩
  intro i j hij
  have hd : (ε : ENNReal) < edist (e.symm i).val (e.symm j).val :=
    isSeparated_maximalSeparatedSet (e.symm i).property (e.symm j).property
      (fun h ↦ hij (e.symm.injective (Subtype.ext h)))
  rw [edist_nndist, ENNReal.coe_lt_coe] at hd
  exact hd

private theorem bound {X E : Type} [MetricSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (g : X → E) (hg : Isometry g)
    {m : ℕ} (c : Fin m → X) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ i j, i ≠ j → r < dist (c i) (c j))
    (s : Set (Fin m)) (x : X) (hs : ∀ i ∈ s, dist (c i) x ≤ 2 * r) :
    s.ncard ≤ 5 ^ Module.finrank ℝ E := by
  classical
  let b (i : Fin m) := r⁻¹ • (g (c i) - g x)
  have hd (i j : Fin m) (h : i ≠ j) : 1 ≤ ‖b i - b j‖ := by
    dsimp [b]
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm, hg.dist_eq, le_inv_mul_iff₀ hr, mul_one]
    exact (hsep i j h).le
  have hi : Function.Injective b := by
    intro i j he
    by_contra hn
    have h := hd i j hn
    norm_num [he] at h
  have ht := (s.toFinite.image b)
  rw [← (hi.injOn (s := s)).ncard_image, ncard_eq_toFinset_card _ ht]
  apply Besicovitch.card_le_of_separated
  · intro y hy
    obtain ⟨i, hi', rfl⟩ := ht.mem_toFinset.mp hy
    dsimp [b]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm,
      hg.dist_eq, inv_mul_le_iff₀ hr, mul_comm]
    exact hs i hi'
  · intro y hy z hz h
    obtain ⟨i, _, rfl⟩ := ht.mem_toFinset.mp hy
    obtain ⟨j, _, rfl⟩ := ht.mem_toFinset.mp hz
    exact hd i j (fun he ↦ h (congrArg b he))

private theorem labels_of_isometry {X E : Type} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : X → E} (hg : Isometry g) : ∃ d, CoveringDimLe X d := by
  refine ⟨5 ^ Module.finrank ℝ E, ?_⟩
  intro f ρ hρ
  let r := ρ / 3
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨m,c,a,hc,hs⟩ := net (X := X) hr
  obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) r hr
  refine ⟨m,c,a ∘ f,δ,hδ, fun x ↦ ?_⟩
  have h (z : X) (hz : z ∈ ball x δ) : dist (c (a (f z))) (f x) ≤ 2*r := by
    linarith [hc (f z), hf (mem_ball.mp hz), dist_triangle_left (c (a (f z))) (f x) (f z)]
  refine ⟨(bound g hg c hr hs _ (f x) ?_).trans (Nat.le_succ _), fun z hz ↦
    (h z hz).trans_lt (by unfold r; linarith)⟩
  rintro i ⟨z,hz,rfl⟩
  exact h z hz

variable (n : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

include n in
omit [CompactSpace X] [T2Space X] in
private theorem chart_lc : LocallyContractibleSpace X := by
  intro x U hU
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hy : e x ∈ e.symm.source := e.map_source hx
  have hv : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    (e.symm.continuousAt hy).preimage_mem_nhds (by rwa [e.left_inv hx])
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (e.symm.open_source.mem_nhds hy) hv)
  let V := e.symm '' ball (e x) r
  have hVU : V ⊆ U := image_subset_iff.mpr (hb.trans inter_subset_right)
  have hV : V ∈ 𝓝 x := by
    simpa only [e.left_inv hx] using e.symm.image_mem_nhds hy (ball_mem_nhds (e x) hr)
  have : ContractibleSpace (ball (e x) r) := Metric.contractibleSpace_ball hr
  have : ContractibleSpace V :=
    (e.symm.homeomorphOfImageSubsetSource (hb.trans inter_subset_left) rfl).symm.contractibleSpace
  obtain ⟨v, hid⟩ := id_nullhomotopic V
  refine ⟨V,hVU,hV,ContinuousMap.inclusion hVU v, ?_⟩
  convert! ContinuousMap.Homotopic.comp (.refl _) hid
  ext
  simp

/- 在闭邻域上延拓坐标，并添加一个在该邻域外为零的连续函数以分离点。 -/
private theorem chart_embedding :
    ∃ (s : Finset X) (g : X → (↥s → (Fin n → ℝ) × ℝ)), IsEmbedding g := by
  classical
  let H := EuclideanSpace ℝ (Fin n)
  let e : H ≃ₜ (Fin n → ℝ) := PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)
  have loc (x : X) : ∃ U ∈ 𝓝 x, ∃ f : C(X, (Fin n → ℝ) × ℝ),
      ∀ y ∈ U, ∀ z, f y = f z → y = z := by
    let a := chartAt H x
    obtain ⟨K,hK,hc,ha⟩ := exists_mem_nhds_isClosed_subset (a.open_source.mem_nhds
      (show x ∈ a.source from mem_chart_source _ _))
    let u : C(K, Fin n → ℝ) := ⟨fun p ↦ e (a p),
      e.continuous.comp (continuousOn_iff_continuous_domRestrict.mp (a.continuousOn.mono ha))⟩
    obtain ⟨g,hg⟩ := u.exists_restrict_eq hc
    obtain ⟨w,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed
      (isOpen_interior (s := K)).isClosed_compl (isClosed_singleton (x := x))
      (by simp [mem_interior_iff_mem_nhds.mpr hK])
    have hw : w x ≠ 0 := by
      have hw1 : w x = 1 := h1 (mem_singleton x)
      exact hw1 ▸ one_ne_zero
    refine ⟨{y | w y ≠ 0}, w.continuous.continuousAt.eventually_ne hw, g.prodMk w, ?_⟩
    have inside (z : X) (hz : w z ≠ 0) : z ∈ K :=
      interior_subset (by by_contra hn; exact hz (h0 hn))
    intro y hy z he
    have hw' : w y = w z := congrArg Prod.snd he
    have hy' := inside y hy
    have hz' := inside z (hw' ▸ (show w y ≠ 0 from hy))
    apply a.injOn (ha hy') (ha hz')
    apply e.injective
    exact (ContinuousMap.congr_fun hg ⟨y,hy'⟩).symm.trans
      ((congrArg Prod.fst he).trans (ContinuousMap.congr_fun hg ⟨z,hz'⟩))
  choose U hU f hf using loc
  obtain ⟨s,_,hs⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ ↦ hU x)
  refine ⟨s, fun y i ↦ f i y, (Continuous.isClosedEmbedding
    (continuous_pi fun i : ↥s ↦ (f i).continuous) ?_).isEmbedding⟩
  intro y z he
  obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
  exact hf x y hy z (congrFun he ⟨x,hx⟩)

end TopologyByExample.Lefschetz
end

open TopologyByExample TopologyByExample.Lefschetz
open Metric AlgebraicTopology

namespace TopologyByExample.Lefschetz

variable {X : Type} [MetricSpace X] [CompactSpace X]

/- 对恒等映射，迹就是维数。将整数 Euler 特征逐项映入 ℚ。 -/
omit [CompactSpace X] in
private theorem number_id (hf : ∀ n, Module.Finite ℚ (SingularHomology ℚ X n)) :
    number (ContinuousMap.id X) = (OMA.S_mo_458379.eulerChar X : ℚ) := by
  let C := ((singularChainComplexFunctor (ModuleCat ℤ)).obj (.of ℤ ℤ)).obj (.of X)
  let a : ℕ → ℤ := fun n ↦ ((ComplexShape.down ℕ).χ n : ℤ) * Module.finrank ℤ (C.homology n)
  let φ := (Int.castRingHom ℚ).toAddMonoidHom
  change number (ContinuousMap.id X) = φ (∑ᶠ n, a n)
  have hi : Function.Injective φ := Int.cast_injective
  rw [φ.map_finsum_of_injective hi, number]
  apply finsum_congr
  intro n
  have := hf n
  rw [singularHomologyMap_id]
  change (-1 : ℚ) ^ n * LinearMap.trace ℚ (SingularHomology ℚ X n) LinearMap.id =
    (((((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) * (Module.finrank ℤ (C.homology n) : ℤ) : ℤ) : ℚ)
  rw [LinearMap.trace_id, homology_rank]
  dsimp only [C]
  simp

/- 同一组小链近似可同时计算恒等映射和邻近映射诱导的同调作用。 -/
private theorem fixed_near (lc : LocallyContractibleSpace X) (hdim : ∃ d, CoveringDimLe X d)
    (he : OMA.S_mo_458379.eulerChar X ≠ 0) :
    ∃ U : Set C(X, X), IsOpen U ∧ ContinuousMap.id X ∈ U ∧
      ∀ f ∈ U, ∃ x : X, f x = x := by
  obtain ⟨d,hd⟩ := hdim
  have hf := finite_homology lc hd
  have hn : number (ContinuousMap.id X) ≠ 0 := by
    rw [number_id (fun n ↦ (hf n).1)]
    exact_mod_cast he
  obtain ⟨x₀,_⟩ := lefschetz_of_locallyContractible ⟨d,hd⟩ lc _ hn
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨m,P,r,δ,hδ,_,h,_,hid,hnear⟩ :=
    choose_scheme lc (ContinuousMap.id X) hd (Nat.le_succ d) zero_lt_one
  have hr := half_pos (half_pos (h.pos 0))
  refine ⟨ball (ContinuousMap.id X) (r 0 / 2 / 2), isOpen_ball, mem_ball_self hr, ?_⟩
  intro f hmem
  obtain ⟨hg,hfg⟩ := hnear f ((ContinuousMap.dist_lt_iff hr).mp (mem_ball.mp hmem))
  obtain ⟨A⟩ := exists_retraction X
  obtain ⟨k,hk⟩ := (uniform_rep A hδ (fun n ↦ (hf n).1) (fun n ↦ (hf n).2)).exists
  have eq (n : ℕ) : (singularHomologyMap ℚ f n).hom =
      (singularHomologyMap ℚ (ContinuousMap.id X) n).hom := by
    apply LinearMap.ext
    intro z
    by_cases hnd : d < n
    · have := (hf n).2 hnd
      exact Subsingleton.elim _ _
    exact (A.approx_class hg hfg n (by omega) k z (hk n z)).symm.trans
      (A.approx_class h hid n (by omega) k z (hk n z))
  apply lefschetz_of_locallyContractible ⟨d,hd⟩ lc f
  unfold number at hn ⊢
  simp_rw [eq]
  exact hn

end TopologyByExample.Lefschetz

theorem OMA.solution : type_of% @OMA.S_mo_458379.main := by
  intro n X t hc ht hs hX he
  obtain ⟨s,g,hg⟩ := chart_embedding n X
  let : MetricSpace X := hg.comapMetricSpace g
  have hi : Isometry g := Isometry.of_dist_eq fun _ _ ↦ rfl
  obtain ⟨U,ho,hu,hfix⟩ := fixed_near (chart_lc n X) (labels_of_isometry hi) he
  exact ⟨U,ho,hu,fun f hf ↦ hfix ⟨f,f.continuous⟩ hf⟩

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
