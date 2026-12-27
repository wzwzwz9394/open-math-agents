import OMAStatements.S_mo_476961
import Mathlib

universe w v₁ v₂ u₁ u₂

namespace A476961

open CategoryTheory Limits MonoidalCategory Opposite OMA.S_mo_476961

/-- The poset `0 < 1`, as the opposite of a small category. -/
abbrev J : Type w := (ULift.{w} (Fin 2))ᵒᵖ

abbrev K : Type w := J.{w}ᵒᵖ

def q : K.{w} ⥤ Fin 2 := unopUnop _ ⋙ (show Monotone (ULift.down : ULift.{w} (Fin 2) → Fin 2) from
  fun _ _ h => h).functor

def k0 : K.{w} := op (op ⟨0⟩)
def k1 : K.{w} := op (op ⟨1⟩)
def ar : k0.{w} ⟶ k1.{w} :=
  (homOfLE (show (⟨0⟩ : ULift.{w} (Fin 2)) ≤ ⟨1⟩ from by
    change (0 : Fin 2) ≤ 1; decide)).op.op

section Abstract

variable {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]

/-- The diagram of a morphism. -/
def dia {x x' : X} (γ : x ⟶ x') : K.{w} ⥤ X := q ⋙ ComposableArrows.mk₁ γ

/-- Being an equivalence on maximal subgroupoids. -/
def CoreEq (Φ : X ⥤ Y) : Prop :=
  (∀ y, ∃ x, Nonempty (Φ.obj x ≅ y)) ∧
    (∀ x x' (e : Φ.obj x ≅ Φ.obj x'), ∃ f : x ≅ x', Φ.map f.hom = e.hom) ∧
    ∀ x x' (f g : x ≅ x'), Φ.map f.hom = Φ.map g.hom → f = g

lemma coreEq_of (Φ : X ⥤ Y) (h : Φ.core.IsEquivalence) : CoreEq Φ := by
  refine ⟨fun y => ?_, fun x x' e => ?_, fun x x' f g hfg => ?_⟩
  · obtain ⟨x, ⟨e⟩⟩ := h.essSurj.mem_essImage ⟨y⟩
    exact ⟨x.of, ⟨(Core.inclusion Y).mapIso e⟩⟩
  · obtain ⟨f, hf⟩ := h.full.map_surjective (X := ⟨x⟩) (Y := ⟨x'⟩) ⟨e⟩
    exact ⟨f.iso, congrArg (fun t => t.iso.hom) hf⟩
  · have := h.faithful.map_injective (X := ⟨x⟩) (Y := ⟨x'⟩) (a₁ := ⟨f⟩) (a₂ := ⟨g⟩)
      (congrArg CoreHom.mk (Iso.ext hfg))
    exact congrArg CoreHom.iso this

lemma equiv_of_coreEq (Φ : X ⥤ Y) (h : CoreEq Φ)
    (hK : CoreEq ((Functor.whiskeringRight K.{w} X Y).obj Φ)) : Φ.IsEquivalence := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨g1, g2, -⟩ := hK
  have hid : ∀ x (f : x ≅ x), Φ.map f.hom = 𝟙 _ → f.hom = 𝟙 _ := fun x f hf =>
    congrArg Iso.hom (h3 _ _ f (Iso.refl _) (hf.trans (Φ.map_id x).symm))
  refine { faithful := ⟨fun {x x' γ γ'} hγ => ?_⟩, full := ⟨fun {x x'} g => ?_⟩
           essSurj := ⟨fun y => h1 y⟩ }
  · let e : ComposableArrows.mk₁ γ ⋙ Φ ≅ ComposableArrows.mk₁ γ' ⋙ Φ :=
      ComposableArrows.isoMk₁ (Iso.refl _) (Iso.refl _)
        ((Category.comp_id _).trans (hγ.trans (Category.id_comp _).symm))
    obtain ⟨f, hf⟩ := g2 (dia γ) (dia γ') (Functor.isoWhiskerLeft q e)
    have hn := f.hom.naturality ar.{w}
    rw [show f.hom.app k0 = 𝟙 _ from hid x (f.app k0) (NatTrans.congr_app hf k0),
      show f.hom.app k1 = 𝟙 _ from hid x' (f.app k1) (NatTrans.congr_app hf k1)] at hn
    exact (Category.comp_id _).symm.trans (hn.trans (Category.id_comp _))
  · obtain ⟨D, ⟨e⟩⟩ := g1 (dia g)
    obtain ⟨f0, hf0⟩ := h2 (D.obj k0) x (e.app k0)
    obtain ⟨f1, hf1⟩ := h2 (D.obj k1) x' (e.app k1)
    refine ⟨f0.inv ≫ D.map ar ≫ f1.hom, ?_⟩
    rw [Φ.map_comp, Φ.map_comp, hf1, show Φ.map f0.inv = (e.app k0).inv from
      congrArg Iso.inv (Iso.ext hf0 : Φ.mapIso f0 = _)]
    exact (Iso.inv_comp_eq _).2 (e.hom.naturality ar.{w})

end Abstract

section Arrow

variable (C : PrSym.{w})

instance : HasColimitsOfSize.{w, w} C.carrier :=
  let ⟨_, _, h⟩ := IsLocallyPresentable.exists_cardinal.{w} C.carrier; h.toHasColimitsOfSize

/-- The arrow category with the pointwise tensor product. -/
def arr : PrSym.{w} where
  carrier := K.{w} ⥤ C.carrier
  preservesLeft X := preservesColimits_of_evaluation _ fun k =>
    inferInstanceAs (PreservesColimitsOfSize.{w, w} ((evaluation K _).obj k ⋙ tensorLeft (X.obj k)))
  preservesRight X := preservesColimits_of_evaluation _ fun k =>
    inferInstanceAs (PreservesColimitsOfSize.{w, w} ((evaluation K _).obj k ⋙ tensorRight (X.obj k)))

variable {C} {A : PrSym.{w}}

open Functor.LaxMonoidal Functor.Monoidal

/-- Diagrams of functors as functors to diagrams. -/
def LF : (K.{w} ⥤ SymFunctor A C) ⥤ A.carrier ⥤ K.{w} ⥤ C.carrier :=
  (Functor.whiskeringRight _ _ _).obj
    { obj := fun G : SymFunctor A C => G.F, map := fun α => α.1 } ⋙ flipFunctor _ _ _

/-- Their monoidal structure. -/
def Lbraided (D : K.{w} ⥤ SymFunctor A C) : (LF.obj D).Braided where
  __ := Functor.CoreMonoidal.toMonoidal (F := LF.obj D)
    { εIso := NatIso.ofComponents (fun k => εIso (D.obj k).F) fun f =>
        (Category.id_comp _).trans (D.map f).2.unit.symm
      μIso := fun a b => NatIso.ofComponents (fun k => μIso (D.obj k).F a b) fun f =>
        ((D.map f).2.tensor a b).symm
      μIso_hom_natural_left := fun f b => by ext k; exact μ_natural_left (D.obj k).F f b
      μIso_hom_natural_right := fun b f => by ext k; exact μ_natural_right (D.obj k).F b f
      associativity := fun a b c => by ext k; exact associativity (D.obj k).F a b c
      left_unitality := fun a => by ext k; exact left_unitality (D.obj k).F a
      right_unitality := fun a => by ext k; exact right_unitality (D.obj k).F a }
  braided a b := by ext k; exact Functor.LaxBraided.braided (F := (D.obj k).F) a b

/-- The object of `Fun^{⊗,L}(A, Arr C)` given by a diagram. -/
def Lobj (D : K.{w} ⥤ SymFunctor A C) : SymFunctor A (arr C) where
  F := LF.obj D
  braided := Lbraided D
  preserves := preservesColimits_of_evaluation _ fun k =>
    inferInstanceAs (PreservesColimitsOfSize.{w, w} (D.obj k).F)

/-- The comparison of diagrams of functors with functors to diagrams. -/
def L : (K.{w} ⥤ SymFunctor A C) ⥤ SymFunctor A (arr C) where
  obj := Lobj
  map τ := ⟨LF.map τ, NatTrans.ext (funext fun k => (τ.app k).2.unit),
    fun a b => NatTrans.ext (funext fun k => (τ.app k).2.tensor a b)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (L (A := A) (C := C)).Faithful where
  map_injective {D D' τ τ'} h := NatTrans.ext (funext fun k => Subtype.ext (NatTrans.ext (funext
    fun a => NatTrans.congr_app (NatTrans.congr_app (congrArg Subtype.val h) a) k)))

instance : (L (A := A) (C := C)).Full where
  map_surjective {D D'} m :=
    ⟨{ app := fun k => ⟨{ app := fun a => NatTrans.app (m.1.app a) k
                          naturality := fun a b g => NatTrans.congr_app (m.1.naturality g) k },
          NatTrans.congr_app m.2.unit k, fun a b => NatTrans.congr_app (m.2.tensor a b) k⟩
       naturality := fun k l f => Subtype.ext (NatTrans.ext (funext fun a =>
          NatTrans.naturality (m.1.app a) f)) }, rfl⟩

/-- Evaluation is symmetric monoidal. -/
def evBraided (k : K.{w}) : ((evaluation K.{w} C.carrier).obj k).Braided where
  ε := 𝟙 _
  η := 𝟙 _
  μ _ _ := 𝟙 _
  δ _ _ := 𝟙 _
  braided X Y := (Category.id_comp _).trans (Category.comp_id _).symm

variable (C) in
/-- Evaluation as a symmetric monoidal functor. -/
def ev (k : K.{w}) : SymFunctor (arr C) C :=
  @SymFunctor.mk (arr C) C _ (evBraided k)
    (inferInstanceAs (PreservesColimitsOfSize.{w, w} ((evaluation K C.carrier).obj k)))

variable (C) in
/-- Evaluation is natural. -/
def evMap {k l : K.{w}} (f : k ⟶ l) : ev C k ⟶ ev C l :=
  ⟨(evaluation K.{w} C.carrier).map f, Category.id_comp _, fun _ _ =>
    (Category.id_comp _).trans (Category.comp_id _).symm⟩

/-- The diagram given by a functor to the arrow category. -/
def Rdia (H : SymFunctor A (arr C)) : K.{w} ⥤ SymFunctor A C where
  obj k := (restrict H C).obj (ev C k)
  map f := (restrict H C).map (evMap C f)
  map_id k := Subtype.ext (NatTrans.ext (funext fun a => (H.F.obj a).map_id k))
  map_comp f g := Subtype.ext (NatTrans.ext (funext fun a => (H.F.obj a).map_comp f g))

/-- An isomorphism of symmetric monoidal functors from a monoidal natural isomorphism. -/
def isoOfHom {A B : PrSym.{w}} {G H : SymFunctor A B} (e : G.F ≅ H.F)
    (h : NatTrans.IsMonoidal e.hom) : G ≅ H :=
  ⟨⟨e.hom, h⟩, ⟨e.inv, inferInstance⟩, Subtype.ext e.hom_inv_id, Subtype.ext e.inv_hom_id⟩

lemma L_Rdia (H : SymFunctor A (arr C)) : Nonempty (L.obj (Rdia H) ≅ H) :=
  ⟨isoOfHom (NatIso.ofComponents (fun a => NatIso.ofComponents (fun k => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
      fun _ => NatTrans.ext (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    ⟨NatTrans.ext (funext fun _ => (Category.comp_id _).trans (Category.id_comp _)),
      fun a b => NatTrans.ext (funext fun k => (Category.comp_id _).trans ((Category.id_comp _).trans
        ((Category.id_comp _).symm.trans (congrArg (· ≫ NatTrans.app (μ H.F a b) k)
          (MonoidalCategory.id_tensorHom_id _ _).symm))))⟩⟩

end Arrow

section Pairs

variable {A B : PrSym.{w}} (C : PrSym.{w})

/-- Diagrams of pairs of functors as pairs of functors to the arrow category. -/
def M : (K.{w} ⥤ SymFunctor A C × SymFunctor B C) ⥤
    SymFunctor A (arr C) × SymFunctor B (arr C) :=
  ((Functor.whiskeringRight K.{w} _ _).obj (CategoryTheory.Prod.fst _ _) ⋙ L).prod'
    ((Functor.whiskeringRight K.{w} _ _).obj (CategoryTheory.Prod.snd _ _) ⋙ L)

instance : (M (A := A) (B := B) C).Faithful where
  map_injective {D D' τ τ'} h := by
    have h1 := L.map_injective (congrArg (fun t => t.1) h)
    have h2 := L.map_injective (congrArg (fun t => t.2) h)
    refine NatTrans.ext (funext fun k => ?_)
    exact Prod.ext (NatTrans.congr_app h1 k) (NatTrans.congr_app h2 k)

instance : (M (A := A) (B := B) C).Full where
  map_surjective {D D'} m := by
    obtain ⟨t1, ht1⟩ := L.map_surjective m.1
    obtain ⟨t2, ht2⟩ := L.map_surjective m.2
    refine ⟨{ app := fun k => (t1.app k, t2.app k)
              naturality := fun k l f => Prod.ext (t1.naturality f) (t2.naturality f) }, ?_⟩
    exact Prod.ext ht1 ht2

end Pairs

/-- The comparison functor of the arrow category is the functor on arrows. -/
lemma coreEq_arrow {A B T : PrSym.{w}} (i : SymFunctor A T) (j : SymFunctor B T) (C : PrSym.{w})
    (h : CoreEq (theta i j (arr C))) :
    CoreEq ((Functor.whiskeringRight K.{w} _ _).obj (theta i j C)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y => ?_, fun D D' e => ?_, fun D D' f g hfg => ?_⟩
  · obtain ⟨x, ⟨e⟩⟩ := h1 ((M C).obj y)
    obtain ⟨e'⟩ := L_Rdia x
    exact ⟨Rdia x, ⟨(M C).preimageIso ((theta i j (arr C)).mapIso e' ≪≫ e)⟩⟩
  · obtain ⟨f, hf⟩ := h2 (L.obj D) (L.obj D') ((M C).mapIso e)
    exact ⟨L.preimageIso f, (M C).map_injective
      ((congrArg (theta i j (arr C)).map (L.map_preimage f.hom)).trans hf)⟩
  · have := congrArg (M C).map hfg
    exact Iso.ext (L.map_injective (congrArg Iso.hom (h3 _ _ (L.mapIso f) (L.mapIso g) this)))

end A476961

theorem OMA.solution : type_of% @OMA.S_mo_476961.main := by
  intro A B T i j h C
  exact A476961.equiv_of_coreEq _ (A476961.coreEq_of _ (h C))
    (A476961.coreEq_arrow i j C (A476961.coreEq_of _ (h (A476961.arr C))))
