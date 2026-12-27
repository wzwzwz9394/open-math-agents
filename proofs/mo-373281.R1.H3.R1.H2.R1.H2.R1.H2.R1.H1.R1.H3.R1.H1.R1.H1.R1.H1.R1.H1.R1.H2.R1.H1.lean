import OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @benfavre

-- Credit: @bigdegenenergy

noncomputable section

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial

open private Homology2 from OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
open private Homology3 from OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
open private Integral3 Coefficients Coefficients.mk from OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev F₂ := ModuleCat.of (ZMod 2) (ZMod 2)
private abbrev restrict := ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod 2))
private abbrev Z₂ := restrict.obj F₂

private def redCoeff : Z ⟶ Z₂ :=
  ModuleCat.semilinearMapAddEquiv (Int.castRingHom (ZMod 2)) Z F₂ {
    toFun := fun x => (x : ZMod 2)
    map_add' := Int.cast_add
    map_smul' := fun r x => show (((r * x : ℤ)) : ZMod 2) = (r : ZMod 2) * x from
      Int.cast_mul r x }

private abbrev coefficients : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (2 • 𝟙 Z) redCoeff (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ℤ at x
    change (((2 : ℕ) • (x : ℤ) : ℤ) : ZMod 2) = 0
    rw [two_nsmul, Int.cast_add]
    exact CharTwo.add_self_eq_zero _)

private theorem coefficients_exact : coefficients.ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro x
    change ℤ at x
    change ((x : ℤ) : ZMod 2) = 0 ↔ ∃ y : ℤ, (2 : ℕ) • y = (x : ℤ)
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Nat.cast_ofNat, dvd_def, two_mul, two_nsmul, eq_comm]
  · intro x y h
    change ℤ at x y
    change (2 : ℕ) • (x : ℤ) = (2 : ℕ) • (y : ℤ) at h
    rw [two_nsmul, two_nsmul] at h
    change (x : ℤ) = (y : ℤ)
    omega
  · change Function.Surjective (fun x : ℤ => (x : ZMod 2))
    exact ZMod.intCast_surjective

private abbrev chainEval (X : TopCat.{0}) : ModuleCat.{0} ℤ ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{0} ℤ)) ⋙
    (evaluation _ _).obj X

private abbrev coeffChains (X : TopCat.{0}) := coefficients.map (chainEval X)

private theorem coeffChains_exact (X : TopCat.{0}) : (coeffChains X).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let J := (TopCat.toSSet.obj X) _⦋n⦌
  let C := ModuleCat.{0} ℤ
  let K : C ⥤ Discrete J ⥤ C := Functor.const (Discrete J)
  let G : C ⥤ C := K ⋙ colim
  have h := coefficients_exact.map_of_exact G
  change (coefficients.map (chainEval X ⋙ HomologicalComplex.eval _ _ n)).ShortExact
  -- compare the two coproduct presentations
  let e (R : C) : ∐ (fun _ : J => R) ≅ G.obj R :=
    HasColimit.isoOfNatIso (Discrete.natIsoFunctor (F := K.obj R)).symm
  have hn (R T : C) (f : R ⟶ T) :
      (chainEval X ⋙ HomologicalComplex.eval _ _ n).map f ≫ (e T).hom =
        (e R).hom ≫ G.map f := by
    apply Limits.Sigma.hom_ext
    intro j
    change Limits.Sigma.ι (fun _ : J => R) j ≫ Limits.Sigma.map (fun _ : J => f) ≫ (e T).hom =
      Limits.Sigma.ι (fun _ : J => R) j ≫ (e R).hom ≫ colim.map (K.map f)
    rw [Limits.Sigma.ι_map_assoc]
    change f ≫ colimit.ι (Discrete.functor (fun _ : J => T)) (Discrete.mk j) ≫ (e T).hom =
      colimit.ι (Discrete.functor (fun _ : J => R)) (Discrete.mk j) ≫ (e R).hom ≫
        colim.map (K.map f)
    rw [HasColimit.isoOfNatIso_ι_hom, HasColimit.isoOfNatIso_ι_hom_assoc, colimit.ι_map]
    simp [K, Discrete.natIsoFunctor]
  exact (ShortComplex.shortExact_iff_of_iso
    (ShortComplex.isoMk (e _) (e _) (e _) (hn _ _ _).symm (hn _ _ _).symm)).mpr h

private abbrev shape := ComplexShape.down ℕ

private abbrev comparisonAt (X : SSet.{0}) (n : ℕ) :
    (X.chainComplex Z₂).X n ⟶ restrict.obj ((X.chainComplex F₂).X n) :=
  sigmaComparison restrict (fun _ : X _⦋n⦌ => F₂)

private lemma ι_comparisonAt (X : SSet.{0}) (n : ℕ) (s : X _⦋n⦌) :
    X.ιChainComplex s ≫ comparisonAt X n = restrict.map (X.ιChainComplex s) :=
  ι_comp_sigmaComparison _ _ _

private lemma ι_comparisonAt_assoc (X : SSet.{0}) (n : ℕ)
    (s : X _⦋n⦌) {T : ModuleCat.{0} ℤ}
    (f : restrict.obj ((X.chainComplex F₂).X n) ⟶ T) :
    X.ιChainComplex s ≫ comparisonAt X n ≫ f = restrict.map (X.ιChainComplex s) ≫ f := by
  rw [← Category.assoc, ι_comparisonAt]

private def comparison (X : SSet.{0}) :
    X.chainComplex Z₂ ≅ (restrict.mapHomologicalComplex shape).obj (X.chainComplex F₂) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (PreservesCoproduct.iso restrict (fun _ : X _⦋n⦌ => F₂)).symm) (by
    intro i j hij
    have hij' : j + 1 = i := hij
    subst i
    change comparisonAt X (j + 1) ≫ restrict.map ((X.chainComplex F₂).d (j + 1) j) =
      (X.chainComplex Z₂).d (j + 1) j ≫ comparisonAt X j
    apply X.chainComplex_hom_ext
    intro s
    simp only [ι_comparisonAt_assoc, ← Functor.map_comp,
      SSet.ιChainComplex_d_assoc, SSet.ιChainComplex_d, Preadditive.sum_comp,
      Preadditive.zsmul_comp, ι_comparisonAt, Functor.map_sum, Functor.map_zsmul])

private lemma comparison_natural {X Y : SSet.{0}} (f : X ⟶ Y) :
    SSet.chainComplexMap f Z₂ ≫ (comparison Y).hom =
      (comparison X).hom ≫ (restrict.mapHomologicalComplex shape).map
        (SSet.chainComplexMap f F₂) := by
  ext n : 1
  change (SSet.chainComplexMap f Z₂).f n ≫ comparisonAt Y n =
    comparisonAt X n ≫ restrict.map ((SSet.chainComplexMap f F₂).f n)
  apply X.chainComplex_hom_ext
  intro s
  simp only [SSet.ι_chainComplexMap_f_assoc, ι_comparisonAt,
    ι_comparisonAt_assoc, ← Functor.map_comp, SSet.ι_chainComplexMap_f]

private def restrictHomology (K : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ) (n : ℕ) :
    ((restrict.mapHomologicalComplex shape).obj K).homology n ≅ restrict.obj (K.homology n) :=
  (K.sc n).mapHomologyIso restrict

private lemma restrictHomology_natural {K L : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ}
    (f : K ⟶ L) (n : ℕ) :
    HomologicalComplex.homologyMap ((restrict.mapHomologicalComplex shape).map f) n ≫
        (restrictHomology L n).hom =
      (restrictHomology K n).hom ≫ restrict.map (HomologicalComplex.homologyMap f n) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ shape n).map f) restrict

private def homologyComparison (X : SSet.{0}) (n : ℕ) :
    (X.chainComplex Z₂).homology n ≅ restrict.obj ((X.chainComplex F₂).homology n) :=
  (HomologicalComplex.homologyFunctor _ shape n).mapIso (comparison X) ≪≫
    restrictHomology (X.chainComplex F₂) n

private lemma homologyComparison_natural {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ) :
    SSet.homologyMap f Z₂ n ≫ (homologyComparison Y n).hom =
      (homologyComparison X n).hom ≫ restrict.map (SSet.homologyMap f F₂ n) := by
  have e := congrArg (fun k => HomologicalComplex.homologyMap k n) (comparison_natural f)
  simp only [HomologicalComplex.homologyMap_comp] at e
  change HomologicalComplex.homologyMap (SSet.chainComplexMap f Z₂) n ≫
      HomologicalComplex.homologyMap (comparison Y).hom n ≫
      (restrictHomology (Y.chainComplex F₂) n).hom =
    (HomologicalComplex.homologyMap (comparison X).hom n ≫
      (restrictHomology (X.chainComplex F₂) n).hom) ≫ restrict.map (SSet.homologyMap f F₂ n)
  rw [← Category.assoc, e, Category.assoc, restrictHomology_natural, ← Category.assoc]

private abbrev chainMap (R : ModuleCat.{0} ℤ) {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj R).map f

private def coeffChainsMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    coeffChains X ⟶ coeffChains Y :=
  ShortComplex.homMk (chainMap Z f) (chainMap Z f) (chainMap Z₂ f)
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).map coefficients.f).naturality f)
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).map coefficients.g).naturality f)

private def modComparison (X : TopCat.{0}) :
    (coeffChains X).X₃.homology 3 ≅ restrict.obj (Homology3.obj X) :=
  homologyComparison (TopCat.toSSet.obj X) 3

private def modTwo (X : TopCat.{0}) :
    Integral3.obj X ⟶ restrict.obj (Homology3.obj X) :=
  HomologicalComplex.homologyMap (coeffChains X).g 3 ≫ (modComparison X).hom

private theorem down_rel : shape.Rel 3 2 := rfl

private def connecting (X : TopCat.{0}) :
    restrict.obj (Homology3.obj X) ⟶ Homology2.obj X :=
  (modComparison X).inv ≫ (coeffChains_exact X).δ 3 2 down_rel

private lemma modComparison_natural {X Y : TopCat.{0}} (f : X ⟶ Y) :
    HomologicalComplex.homologyMap (chainMap Z₂ f) 3 ≫ (modComparison Y).hom =
      (modComparison X).hom ≫ restrict.map (Homology3.map f) :=
  homologyComparison_natural (TopCat.toSSet.map f) 3

private def coefficientReduction (T : TopCat.{0}) :
    Integral3.obj T ⟶ (coeffChains T).X₃.homology 3 :=
  HomologicalComplex.homologyMap (coeffChains T).g 3

private def modChainMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (coeffChains X).X₃.homology 3 ⟶ (coeffChains Y).X₃.homology 3 :=
  HomologicalComplex.homologyMap (chainMap Z₂ f) 3

set_option maxHeartbeats 900000 in
private lemma reduction_natural {X Y : TopCat.{0}} (f : X ⟶ Y) :
    Integral3.map f ≫ modTwo Y = modTwo X ≫ restrict.map (Homology3.map f) := by
  have e := congrArg (fun k => HomologicalComplex.homologyMap k 3) (coeffChainsMap f).comm₂₃
  simp only [HomologicalComplex.homologyMap_comp] at e
  change Integral3.map f ≫ coefficientReduction Y =
    coefficientReduction X ≫ modChainMap f at e
  have em : modChainMap f ≫ (modComparison Y).hom =
      (modComparison X).hom ≫ restrict.map (Homology3.map f) := modComparison_natural f
  change Integral3.map f ≫ coefficientReduction Y ≫ (modComparison Y).hom =
    (coefficientReduction X ≫ (modComparison X).hom) ≫ restrict.map (Homology3.map f)
  rw [← Category.assoc, e, Category.assoc, em, ← Category.assoc]

private def integralBoundary (T : TopCat.{0}) :
    (coeffChains T).X₃.homology 3 ⟶ Homology2.obj T :=
  (coeffChains_exact T).δ 3 2 down_rel

set_option maxHeartbeats 900000 in
private lemma connecting_natural {X Y : TopCat.{0}} (f : X ⟶ Y) :
    restrict.map (Homology3.map f) ≫ connecting Y = connecting X ≫ Homology2.map f := by
  have h : integralBoundary X ≫ Homology2.map f = modChainMap f ≫ integralBoundary Y :=
    HomologicalComplex.HomologySequence.δ_naturality
      (coeffChainsMap f) (coeffChains_exact X) (coeffChains_exact Y) 3 2 down_rel
  have hcomp : restrict.map (Homology3.map f) ≫ (modComparison Y).inv =
      (modComparison X).inv ≫ modChainMap f := by
    symm
    apply (Iso.inv_comp_eq (modComparison X)).2
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (modComparison Y)).2 (modComparison_natural f)
  change restrict.map (Homology3.map f) ≫ ((modComparison Y).inv ≫ integralBoundary Y) =
    ((modComparison X).inv ≫ integralBoundary X) ≫ Homology2.map f
  rw [← Category.assoc, hcomp, Category.assoc, ← h, ← Category.assoc]

set_option maxHeartbeats 900000 in
private lemma exact_reduction (X : TopCat.{0}) :
    Function.Exact (modTwo X) (connecting X) := by
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((coeffChains_exact X).homology_exact₃ 3 2 down_rel)
  intro x
  change (coeffChains_exact X).δ 3 2 _ ((modComparison X).inv x) = 0 ↔
    ∃ y, (modComparison X).hom (HomologicalComplex.homologyMap (coeffChains X).g 3 y) = x
  have hx := h ((modComparison X).inv x)
  change (coeffChains_exact X).δ 3 2 down_rel ((modComparison X).inv x) = 0 ↔
    ∃ y, HomologicalComplex.homologyMap (coeffChains X).g 3 y = (modComparison X).inv x at hx
  erw [hx]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [hy]
    exact ConcreteCategory.congr_hom (modComparison X).inv_hom_id x
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [← hy]
    exact (ConcreteCategory.congr_hom (modComparison X).hom_inv_id _).symm

set_option maxHeartbeats 900000 in
private lemma exact_connecting (X : TopCat.{0}) :
    Function.Exact (connecting X) (fun c : Homology2.obj X => (2 : ℕ) • c) := by
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((coeffChains_exact X).homology_exact₁ 3 2 down_rel)
  have hm : HomologicalComplex.homologyMap (coeffChains X).f 2 =
      (2 : ℕ) • 𝟙 (Homology2.obj X) := by
    let F := chainEval X ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) shape 2
    change F.map ((2 : ℕ) • 𝟙 Z) = (2 : ℕ) • 𝟙 (F.obj Z)
    rw [Functor.map_nsmul, F.map_id]
  intro x
  change (2 : ℕ) • x = 0 ↔ ∃ y, (coeffChains_exact X).δ 3 2 _
    ((modComparison X).inv y) = x
  have hx := h x
  change HomologicalComplex.homologyMap (coeffChains X).f 2 x = 0 ↔
    ∃ y, (coeffChains_exact X).δ 3 2 _ y = x at hx
  erw [hm] at hx
  change (2 : ℕ) • x = 0 ↔ ∃ y, (coeffChains_exact X).δ 3 2 _ y = x at hx
  erw [hx]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(modComparison X).hom y, ?_⟩
    have he := ConcreteCategory.congr_hom (modComparison X).hom_inv_id y
    change (modComparison X).inv ((modComparison X).hom y) = y at he
    exact (congrArg (fun z => (coeffChains_exact X).δ 3 2 down_rel z) he).trans hy
  · rintro ⟨y, hy⟩
    exact ⟨_, hy⟩

set_option maxHeartbeats 1200000 in
private def result : Coefficients :=
  Coefficients.mk
    (fun X => (modTwo X).hom.toAddMonoidHom)
    (fun X => (connecting X).hom.toAddMonoidHom)
    (by
      intro X Y f b
      change modTwo Y (Integral3.map f b) = restrict.map (Homology3.map f) (modTwo X b)
      rw [← ModuleCat.comp_apply, reduction_natural, ModuleCat.comp_apply])
    (by
      intro X Y f b
      let z : restrict.obj (Homology3.obj X) := b
      exact congrArg (fun k : restrict.obj (Homology3.obj X) ⟶ Homology2.obj Y => k z)
        (connecting_natural f))
    exact_reduction exact_connecting

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  ⟨OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1.result⟩
