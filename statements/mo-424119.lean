import Mathlib

/-!
# MO 424119: Two natural morphisms of sheaves with the same source and target; do they agree?

Source: https://mathoverflow.net/questions/424119

Given a 3x3 diagram of locally compact Hausdorff topological spaces (with closed-embedding
vertical morphisms so that proper pushforward `p_! = p_*` is exact) in which the four squares
`ABCD`, `DEGH`, `ABFG`, and `CEFH` are commutative and Cartesian while `CDFG` does not commute,
do the two canonical base-change compositions
`a^* c^! e^* h^! K ⟶ b^! f^! i^* j^* K`
in the bounded-below derived category `D^+(Sh(A, ℚ))` necessarily agree for every sheaf `K` on `H`?
-/

namespace OMA.S_mo_424119

open CategoryTheory Category Limits TopologicalSpace Topology

noncomputable section

/-- Sheaves of `ℚ`-vector spaces on a topological space `X`. -/
abbrev ShQ (X : TopCat.{0}) := TopCat.Sheaf (ModuleCat.{0} ℚ) X

/-- Standard derived category instance for `ShQ X`. -/
local instance instHasDerivedCategoryShQ (X : TopCat.{0}) :
    HasDerivedCategory.{1} (ShQ X) :=
  HasDerivedCategory.standard (ShQ X)

/-- The bounded-below derived category `D^+(Sh(X, ℚ))`. -/
abbrev DPlus (X : TopCat.{0}) := DerivedCategory.Plus (ShQ X)

/-- Sheaf pushforward `p_* : ShQ X ⥤ ShQ Y`. -/
abbrev shPush {X Y : TopCat.{0}} (p : X ⟶ Y) : ShQ X ⥤ ShQ Y :=
  TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) p

/-- Sheaf pullback `p^* : ShQ Y ⥤ ShQ X`. -/
abbrev shPull {X Y : TopCat.{0}} (p : X ⟶ Y) : ShQ Y ⥤ ShQ X :=
  TopCat.Sheaf.pullback (ModuleCat.{0} ℚ) p

/-- The standard adjunction `p^* ⊣ p_*` on sheaves of `ℚ`-vector spaces. -/
abbrev shAdj {X Y : TopCat.{0}} (p : X ⟶ Y) : shPull p ⊣ shPush p :=
  TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℚ) p

/-- `Opens.map p` is representably flat for every continuous map `p : X ⟶ Y`. -/
instance instRepresentablyFlatOpensMap {X Y : TopCat.{0}} (p : X ⟶ Y) :
    RepresentablyFlat (Opens.map p) where
  cofiltered U :=
    { cone_objs := fun V₁ V₂ =>
        ⟨StructuredArrow.mk (Y := V₁.right ⊓ V₂.right)
            (homOfLE (le_inf V₁.hom.le V₂.hom.le)),
          StructuredArrow.homMk (homOfLE inf_le_left),
          StructuredArrow.homMk (homOfLE inf_le_right),
          trivial⟩
      cone_maps := fun V₁ _ f g =>
        ⟨V₁, 𝟙 V₁,
          StructuredArrow.hom_ext _ _ (Subsingleton.elim (𝟙 V₁.right ≫ f.right) _)⟩
      nonempty := ⟨StructuredArrow.mk (Y := ⊤) (homOfLE le_top)⟩ }

/-- `shPull p` preserves finite limits. -/
instance instPreservesFiniteLimitsShPull {X Y : TopCat.{0}} (p : X ⟶ Y) :
    PreservesFiniteLimits (shPull p) :=
  letI : ReflectsLimits (forget (ModuleCat.{0} ℚ)) := reflectsLimits_of_reflectsIsomorphisms
  Functor.sheafPullbackConstruction.preservesFiniteLimits (Opens.map p) (ModuleCat.{0} ℚ)
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

/-- `shPull p` is additive. -/
instance instAdditiveShPull {X Y : TopCat.{0}} (p : X ⟶ Y) :
    (shPull p).Additive :=
  Functor.additive_of_preserves_binary_products (shPull p)

/-- `shPush p` is additive. -/
instance instAdditiveShPush {X Y : TopCat.{0}} (p : X ⟶ Y) :
    (shPush p).Additive :=
  Functor.additive_of_preserves_binary_products (shPush p)

/-- Exactness of `shPush` is preserved by composition. -/
instance instPreservesFiniteColimitsShPushComp {X Y Z : TopCat.{0}} (p : X ⟶ Y) (q : Y ⟶ Z)
    [PreservesFiniteColimits (shPush p)] [PreservesFiniteColimits (shPush q)] :
    PreservesFiniteColimits (shPush (p ≫ q)) :=
  inferInstanceAs (PreservesFiniteColimits (shPush p ⋙ shPush q))

/-- Canonical pullback composition isomorphism `(p ≫ q)^* ≅ q^* ⋙ p^*` on `ShQ`,
defined as the mate of the definitional identity `(p ≫ q)_* = p_* ⋙ q_*`. -/
def shPullCompIso {X Y Z : TopCat.{0}} (p : X ⟶ Y) (q : Y ⟶ Z) :
    shPull (p ≫ q) ≅ shPull q ⋙ shPull p :=
  Adjunction.leftAdjointUniq (shAdj (p ≫ q)) ((shAdj q).comp (shAdj p))

/-- Canonical proper base change transformation `r^* ∘ w_* ⟶ v_* ∘ u^*` on `ShQ`
for a commutative square `u ≫ w = v ≫ r` (in diagrammatic order:
`shPush w ⋙ shPull r ⟶ shPull u ⋙ shPush v`). -/
def shPBC {X Y Z W : TopCat.{0}} {u : X ⟶ Y} {v : X ⟶ Z} {w : Y ⟶ W} {r : Z ⟶ W}
    (hsq : u ≫ w = v ≫ r) :
    shPush w ⋙ shPull r ⟶ shPull u ⋙ shPush v :=
  let sqIso : shPush u ⋙ shPush w ≅ shPush v ⋙ shPush r :=
    eqToIso (congrArg shPush hsq)
  let α : shPush w ⟶ (shPull u ⋙ shPush v) ⋙ shPush r :=
    (Functor.leftUnitor (shPush w)).inv ≫
      Functor.whiskerRight (shAdj u).unit (shPush w) ≫
      (Functor.associator (shPull u) (shPush u) (shPush w)).hom ≫
      Functor.whiskerLeft (shPull u) sqIso.hom ≫
      (Functor.associator (shPull u) (shPush v) (shPush r)).inv
  Functor.whiskerRight α (shPull r) ≫
    (Functor.associator (shPull u ⋙ shPush v) (shPush r) (shPull r)).hom ≫
    Functor.whiskerLeft (shPull u ⋙ shPush v) (shAdj r).counit ≫
    (Functor.rightUnitor (shPull u ⋙ shPush v)).hom

/-- An exact functor between sheaf categories induces a functor on `DPlus`. -/
def exactMapDPlus {X Y : TopCat.{0}} (F : ShQ X ⥤ ShQ Y)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    DPlus X ⥤ DPlus Y :=
  (DerivedCategory.TStructure.t (C := ShQ Y)).plus.lift
    (DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory)
    (fun K =>
      let ⟨n, L, e, hL⟩ := K.property
      letI : L.IsStrictlyGE n := hL
      ⟨n, (F.mapHomologicalComplex (.up ℤ)).obj L,
        F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app L,
        ⟨fun i hi => F.map_isZero (hL.isZero i hi)⟩⟩)

/-- Lift a natural transformation between exact functors to `DPlus`. -/
def exactMapDPlusNatTrans {X Y : TopCat.{0}} {F G : ShQ X ⥤ ShQ Y}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : F ⟶ G) :
    exactMapDPlus F ⟶ exactMapDPlus G :=
  let αD : F.mapDerivedCategory ⟶ G.mapDerivedCategory :=
    Localization.liftNatTrans DerivedCategory.Q
      (HomologicalComplex.quasiIso (ShQ X) (.up ℤ))
      (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
      (G.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
      F.mapDerivedCategory G.mapDerivedCategory
      (Functor.whiskerRight (NatTrans.mapHomologicalComplex α (.up ℤ)) DerivedCategory.Q)
  { app := fun K => ObjectProperty.homMk (αD.app K.obj)
    naturality := fun _ _ f =>
      DerivedCategory.Plus.ι.map_injective (αD.naturality f.hom) }

/-- Lift a natural isomorphism between exact functors to `DPlus`. -/
def exactMapDPlusNatIso {X Y : TopCat.{0}} {F G : ShQ X ⥤ ShQ Y}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ≅ G) :
    exactMapDPlus F ≅ exactMapDPlus G :=
  let eD : F.mapDerivedCategory ≅ G.mapDerivedCategory :=
    Localization.liftNatIso DerivedCategory.Q
      (HomologicalComplex.quasiIso (ShQ X) (.up ℤ))
      (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
      (G.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
      F.mapDerivedCategory G.mapDerivedCategory
      (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) DerivedCategory.Q)
  NatIso.ofComponents
    (fun K =>
      { hom := ObjectProperty.homMk (eD.hom.app K.obj)
        inv := ObjectProperty.homMk (eD.inv.app K.obj)
        hom_inv_id := DerivedCategory.Plus.ι.map_injective (eD.hom_inv_id_app K.obj)
        inv_hom_id := DerivedCategory.Plus.ι.map_injective (eD.inv_hom_id_app K.obj) })
    (fun f => DerivedCategory.Plus.ι.map_injective (eD.hom.naturality f.hom))

/-- Canonical composition isomorphism
`exactMapDPlus (F ⋙ G) ≅ exactMapDPlus F ⋙ exactMapDPlus G`. -/
def exactMapDPlusCompIso {X Y Z : TopCat.{0}}
    (F : ShQ X ⥤ ShQ Y) (G : ShQ Y ⥤ ShQ Z)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    exactMapDPlus (F ⋙ G) ≅ exactMapDPlus F ⋙ exactMapDPlus G :=
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ShQ X) (.up ℤ))
      ((F ⋙ G).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
      (F.mapDerivedCategory ⋙ G.mapDerivedCategory) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors G.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ)) G.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ))
        DerivedCategory.Q⟩
  let eD : (F ⋙ G).mapDerivedCategory ≅ F.mapDerivedCategory ⋙ G.mapDerivedCategory :=
    Localization.liftNatIso DerivedCategory.Q
      (HomologicalComplex.quasiIso (ShQ X) (.up ℤ))
      ((F ⋙ G).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
      ((F ⋙ G).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
      (F ⋙ G).mapDerivedCategory (F.mapDerivedCategory ⋙ G.mapDerivedCategory)
      (Iso.refl _)
  NatIso.ofComponents
    (fun K =>
      { hom := ObjectProperty.homMk (eD.hom.app K.obj)
        inv := ObjectProperty.homMk (eD.inv.app K.obj)
        hom_inv_id := DerivedCategory.Plus.ι.map_injective (eD.hom_inv_id_app K.obj)
        inv_hom_id := DerivedCategory.Plus.ι.map_injective (eD.inv_hom_id_app K.obj) })
    (fun f => DerivedCategory.Plus.ι.map_injective (eD.hom.naturality f.hom))

/-- Derived pullback `p^* : DPlus Y ⥤ DPlus X`. -/
def pullD {X Y : TopCat.{0}} (p : X ⟶ Y) : DPlus Y ⥤ DPlus X :=
  exactMapDPlus (shPull p)

/-- Derived pushforward `p_! = p_* : DPlus X ⥤ DPlus Y` for an exact pushforward. -/
def pushD {X Y : TopCat.{0}} (p : X ⟶ Y) [PreservesFiniteColimits (shPush p)] :
    DPlus X ⥤ DPlus Y :=
  exactMapDPlus (shPush p)

/-- Canonical composition isomorphism for derived pullbacks:
`pullD (p ≫ q) ≅ pullD q ⋙ pullD p`. -/
def pullDCompIso {X Y Z : TopCat.{0}} (p : X ⟶ Y) (q : Y ⟶ Z) :
    pullD (p ≫ q) ≅ pullD q ⋙ pullD p :=
  exactMapDPlusNatIso (shPullCompIso p q) ≪≫ exactMapDPlusCompIso (shPull q) (shPull p)

/-- Canonical composition isomorphism for derived pushforwards:
`pushD (p ≫ q) ≅ pushD p ⋙ pushD q`. -/
def pushDCompIso {X Y Z : TopCat.{0}} (p : X ⟶ Y) (q : Y ⟶ Z)
    [PreservesFiniteColimits (shPush p)] [PreservesFiniteColimits (shPush q)] :
    pushD (p ≫ q) ≅ pushD p ⋙ pushD q :=
  exactMapDPlusCompIso (shPush p) (shPush q)

/-- Derived proper base change `pushD w ⋙ pullD r ⟶ pullD u ⋙ pushD v`. -/
def pbcD {X Y Z W : TopCat.{0}} {u : X ⟶ Y} {v : X ⟶ Z} {w : Y ⟶ W} {r : Z ⟶ W}
    [PreservesFiniteColimits (shPush v)] [PreservesFiniteColimits (shPush w)]
    (hsq : u ≫ w = v ≫ r) :
    pushD w ⋙ pullD r ⟶ pullD u ⋙ pushD v :=
  (exactMapDPlusCompIso (shPush w) (shPull r)).inv ≫
    exactMapDPlusNatTrans (shPBC hsq) ≫
    (exactMapDPlusCompIso (shPull u) (shPush v)).hom

/-- Canonical base change morphism `u^* ∘ w^! ⟶ v^! ∘ r^*` (diagrammatically
`w_shriek ⋙ pullD u ⟶ pullD r ⋙ v_shriek`) for a square `u ≫ w = v ≫ r` whose
proper base change `pbcD hsq` is an isomorphism, given right adjoints `v_! ⊣ v^!`
and `w_! ⊣ w^!`. -/
def baseChange {X Y Z W : TopCat.{0}} {u : X ⟶ Y} {v : X ⟶ Z} {w : Y ⟶ W} {r : Z ⟶ W}
    [PreservesFiniteColimits (shPush v)] [PreservesFiniteColimits (shPush w)]
    (hsq : u ≫ w = v ≫ r) [IsIso (pbcD hsq)]
    {v_shriek : DPlus Z ⥤ DPlus X} {w_shriek : DPlus W ⥤ DPlus Y}
    (adj_v : pushD v ⊣ v_shriek) (adj_w : pushD w ⊣ w_shriek) :
    w_shriek ⋙ pullD u ⟶ pullD r ⋙ v_shriek :=
  let β : (w_shriek ⋙ pullD u) ⋙ pushD v ⟶ pullD r :=
    (Functor.associator w_shriek (pullD u) (pushD v)).hom ≫
      Functor.whiskerLeft w_shriek (inv (pbcD hsq)) ≫
      (Functor.associator w_shriek (pushD w) (pullD r)).inv ≫
      Functor.whiskerRight adj_w.counit (pullD r) ≫
      (Functor.leftUnitor (pullD r)).hom
  (Functor.rightUnitor (w_shriek ⋙ pullD u)).inv ≫
    Functor.whiskerLeft (w_shriek ⋙ pullD u) adj_v.unit ≫
    (Functor.associator (w_shriek ⋙ pullD u) (pushD v) v_shriek).inv ≫
    Functor.whiskerRight β v_shriek

/-- Composite adjunction `pushD (p ≫ q) ⊣ q_shriek ⋙ p_shriek`. -/
def adjComp {X Y Z : TopCat.{0}} {p : X ⟶ Y} {q : Y ⟶ Z}
    [PreservesFiniteColimits (shPush p)] [PreservesFiniteColimits (shPush q)]
    {p_shriek : DPlus Y ⥤ DPlus X} {q_shriek : DPlus Z ⥤ DPlus Y}
    (adj_p : pushD p ⊣ p_shriek) (adj_q : pushD q ⊣ q_shriek) :
    pushD (p ≫ q) ⊣ q_shriek ⋙ p_shriek :=
  (adj_p.comp adj_q).ofNatIsoLeft (pushDCompIso p q).symm

/-- First canonical morphism `a^* c^! e^* h^! K ⟶ b^! f^! i^* j^* K`, obtained by
cutting the diagram into the Cartesian squares `ABCD` and `CEFH`. -/
def morph1 {A B C D E F G H : TopCat.{0}}
    {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D} {e : D ⟶ E}
    {f : C ⟶ F} {h : E ⟶ H} {i : F ⟶ G} {j : G ⟶ H}
    [PreservesFiniteColimits (shPush b)] [PreservesFiniteColimits (shPush c)]
    [PreservesFiniteColimits (shPush f)] [PreservesFiniteColimits (shPush h)]
    (hABCD : a ≫ c = b ≫ d) (hCEFH : (d ≫ e) ≫ h = f ≫ (i ≫ j))
    [IsIso (pbcD hABCD)] [IsIso (pbcD hCEFH)]
    {b_shriek : DPlus C ⥤ DPlus A} {c_shriek : DPlus D ⥤ DPlus B}
    {f_shriek : DPlus F ⥤ DPlus C} {h_shriek : DPlus H ⥤ DPlus E}
    (adj_b : pushD b ⊣ b_shriek) (adj_c : pushD c ⊣ c_shriek)
    (adj_f : pushD f ⊣ f_shriek) (adj_h : pushD h ⊣ h_shriek)
    (K : DPlus H) :
    (pullD a).obj (c_shriek.obj ((pullD e).obj (h_shriek.obj K))) ⟶
      b_shriek.obj (f_shriek.obj ((pullD i).obj ((pullD j).obj K))) :=
  (baseChange hABCD adj_b adj_c).app ((pullD e).obj (h_shriek.obj K)) ≫
    b_shriek.map ((pullDCompIso d e).inv.app (h_shriek.obj K)) ≫
    b_shriek.map ((baseChange hCEFH adj_f adj_h).app K) ≫
    b_shriek.map (f_shriek.map ((pullDCompIso i j).hom.app K))

/-- Second canonical morphism `a^* c^! e^* h^! K ⟶ b^! f^! i^* j^* K`, obtained by
cutting the diagram into the Cartesian squares `DEGH` and `ABFG`. -/
def morph2 {A B C D E F G H : TopCat.{0}}
    {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {e : D ⟶ E}
    {f : C ⟶ F} {g : D ⟶ G} {h : E ⟶ H} {i : F ⟶ G} {j : G ⟶ H}
    [PreservesFiniteColimits (shPush b)] [PreservesFiniteColimits (shPush c)]
    [PreservesFiniteColimits (shPush f)] [PreservesFiniteColimits (shPush g)]
    [PreservesFiniteColimits (shPush h)]
    (hDEGH : e ≫ h = g ≫ j) (hABFG : a ≫ (c ≫ g) = (b ≫ f) ≫ i)
    [IsIso (pbcD hDEGH)] [IsIso (pbcD hABFG)]
    {b_shriek : DPlus C ⥤ DPlus A} {c_shriek : DPlus D ⥤ DPlus B}
    {f_shriek : DPlus F ⥤ DPlus C} {g_shriek : DPlus G ⥤ DPlus D}
    {h_shriek : DPlus H ⥤ DPlus E}
    (adj_b : pushD b ⊣ b_shriek) (adj_c : pushD c ⊣ c_shriek)
    (adj_f : pushD f ⊣ f_shriek) (adj_g : pushD g ⊣ g_shriek)
    (adj_h : pushD h ⊣ h_shriek)
    (K : DPlus H) :
    (pullD a).obj (c_shriek.obj ((pullD e).obj (h_shriek.obj K))) ⟶
      b_shriek.obj (f_shriek.obj ((pullD i).obj ((pullD j).obj K))) :=
  (pullD a).map (c_shriek.map ((baseChange hDEGH adj_g adj_h).app K)) ≫
    (baseChange hABFG (adjComp adj_b adj_f) (adjComp adj_c adj_g)).app ((pullD j).obj K)

/-- Affirmative statement of MO 424119 (for locally compact Hausdorff spaces with closed-embedding
vertical maps and sheaves of `ℚ`-vector spaces): the two canonical base-change morphisms
`morph1` and `morph2` always agree. -/
theorem main :
    ∀ (A B C D E F G H : TopCat.{0})
      [LocallyCompactSpace A] [T2Space A]
      [LocallyCompactSpace B] [T2Space B]
      [LocallyCompactSpace C] [T2Space C]
      [LocallyCompactSpace D] [T2Space D]
      [LocallyCompactSpace E] [T2Space E]
      [LocallyCompactSpace F] [T2Space F]
      [LocallyCompactSpace G] [T2Space G]
      [LocallyCompactSpace H] [T2Space H]
      (a : A ⟶ B) (b : A ⟶ C) (c : B ⟶ D) (d : C ⟶ D) (e : D ⟶ E)
      (f : C ⟶ F) (g : D ⟶ G) (h : E ⟶ H) (i : F ⟶ G) (j : G ⟶ H)
      (_hb : IsClosedEmbedding b) (_hc : IsClosedEmbedding c)
      (_hf : IsClosedEmbedding f) (_hg : IsClosedEmbedding g) (_hh : IsClosedEmbedding h)
      [PreservesFiniteColimits (shPush b)] [PreservesFiniteColimits (shPush c)]
      [PreservesFiniteColimits (shPush f)] [PreservesFiniteColimits (shPush g)]
      [PreservesFiniteColimits (shPush h)]
      (hABCD : IsPullback a b c d) (hDEGH : IsPullback e g h j)
      (hABFG : IsPullback a (b ≫ f) (c ≫ g) i) (hCEFH : IsPullback (d ≫ e) f h (i ≫ j))
      (_hCDFG : d ≫ g ≠ f ≫ i)
      [IsIso (pbcD hABCD.w)] [IsIso (pbcD hDEGH.w)]
      [IsIso (pbcD hABFG.w)] [IsIso (pbcD hCEFH.w)]
      (b_shriek : DPlus C ⥤ DPlus A) (c_shriek : DPlus D ⥤ DPlus B)
      (f_shriek : DPlus F ⥤ DPlus C) (g_shriek : DPlus G ⥤ DPlus D)
      (h_shriek : DPlus H ⥤ DPlus E)
      (adj_b : pushD b ⊣ b_shriek) (adj_c : pushD c ⊣ c_shriek)
      (adj_f : pushD f ⊣ f_shriek) (adj_g : pushD g ⊣ g_shriek)
      (adj_h : pushD h ⊣ h_shriek)
      (K : ShQ H),
      morph1 hABCD.w hCEFH.w adj_b adj_c adj_f adj_h
        ((DerivedCategory.Plus.singleFunctor (ShQ H) 0).obj K) =
      morph2 hDEGH.w hABFG.w adj_b adj_c adj_f adj_g adj_h
        ((DerivedCategory.Plus.singleFunctor (ShQ H) 0).obj K) := by
  sorry

end

end OMA.S_mo_424119
