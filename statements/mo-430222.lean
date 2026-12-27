import Mathlib

/-!
# Morally free toposes are free?

Source: https://mathoverflow.net/questions/430222

A Grothendieck topos `E` is called *free* if `E ≌ (Cᵒᵖ ⥤ Type)` for some small category `C`
with finite limits. Following Anel–Joyal and Di Liberti (MathOverflow 430222), we equip the
category `GeomMor F E` of geometric morphisms `F → E` (represented by their finite-limit-
preserving left-adjoint inverse-image functors `f* : E ⥤ F`) and the category `LexOp E F` of
finite-limit-preserving functors `E ⥤ F` with the contravariant (direct-image) 2-cell direction
`g* ⟶ f*` (equivalently `f_* ⟶ g_*`), under which the forgetful functor
`forgetGeom F E : GeomMor F E ⥤ LexOp E F` has a left adjoint on every free topos `E = Psh(C)`
(given by left Kan extension along Yoneda). A Grothendieck topos `E` is *morally free* if
`forgetGeom F E` has a left adjoint for every Grothendieck topos `F`.

Question (MO 430222): Is every morally free Grothendieck topos free?
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_430222

/-- A category `E` is a Grothendieck topos if it is equivalent to the category of sheaves of sets
on some small site `(C, J)`. -/
def IsGrothendieckTopos (E : Type 1) [Category.{0} E] : Prop :=
  ∃ (C : Type) (_ : SmallCategory C) (J : GrothendieckTopology C),
    Nonempty (E ≌ Sheaf J Type)

/-- A Grothendieck topos `E` is free if it is equivalent to `Cᵒᵖ ⥤ Type` for some small category
`C` with finite limits. -/
def IsFreeTopos (E : Type 1) [Category.{0} E] : Prop :=
  ∃ (C : Type) (_ : SmallCategory C) (_ : HasFiniteLimits C),
    Nonempty (E ≌ (Cᵒᵖ ⥤ Type))

/-- The category of finite-limit-preserving functors `E ⥤ F` with contravariant 2-cells
`G₂.functor ⟶ G₁.functor`. -/
structure LexOp (E F : Type 1) [Category.{0} E] [Category.{0} F] where
  functor : E ⥤ F
  preservesFiniteLimits : PreservesFiniteLimits functor

instance instCategoryLexOp (E F : Type 1) [Category.{0} E] [Category.{0} F] :
    Category.{1} (LexOp E F) where
  Hom G₁ G₂ := G₂.functor ⟶ G₁.functor
  id G := 𝟙 G.functor
  comp α β := β ≫ α
  id_comp _ := Category.comp_id _
  comp_id _ := Category.id_comp _
  assoc _ _ _ := (Category.assoc _ _ _).symm

/-- The category `Topoi(F, E)` of geometric morphisms `F → E`, represented by their inverse-image
functors `inv : E ⥤ F` (preserving finite limits and having a right adjoint), with 2-cells
`g.inv ⟶ f.inv` (equivalently `f_* ⟶ g_*`). -/
structure GeomMor (F E : Type 1) [Category.{0} E] [Category.{0} F] where
  inv : E ⥤ F
  preservesFiniteLimits : PreservesFiniteLimits inv
  isLeftAdjoint : inv.IsLeftAdjoint

instance instCategoryGeomMor (F E : Type 1) [Category.{0} E] [Category.{0} F] :
    Category.{1} (GeomMor F E) where
  Hom f g := g.inv ⟶ f.inv
  id f := 𝟙 f.inv
  comp α β := β ≫ α
  id_comp _ := Category.comp_id _
  comp_id _ := Category.id_comp _
  assoc _ _ _ := (Category.assoc _ _ _).symm

/-- The forgetful functor `U : Topoi(F, E) ↪ Lex(E, F)` forgetting the right adjoint. -/
def forgetGeom (F E : Type 1) [Category.{0} E] [Category.{0} F] :
    GeomMor F E ⥤ LexOp E F where
  obj f := ⟨f.inv, f.preservesFiniteLimits⟩
  map α := α
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A Grothendieck topos `E` is morally free if for every Grothendieck topos `F`, the forgetful
functor `forgetGeom F E : Topoi(F, E) ↪ Lex(E, F)` has a left adjoint. -/
def IsMorallyFree (E : Type 1) [Category.{0} E] : Prop :=
  ∀ (F : Type 1) [Category.{0} F], IsGrothendieckTopos F →
    (forgetGeom F E).IsRightAdjoint

/-- Question of MO 430222: Is every morally free Grothendieck topos free? -/
theorem main :
    ∀ (E : Type 1) [Category.{0} E], IsGrothendieckTopos E →
      IsMorallyFree E → IsFreeTopos E := by
  sorry

end OMA.S_mo_430222
