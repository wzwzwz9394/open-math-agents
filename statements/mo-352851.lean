import Mathlib

namespace OMA.S_mo_352851

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian DerivedCategory
open CategoryTheory.Pretriangulated

/-- 概形的小 étale site 上的阿贝尔群层。 -/
abbrev EtaleAb (X : Scheme.{0}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{0}

/-- 在小 étale site 上，取此常值层为源的导出 Hom 计算超上同调。 -/
noncomputable abbrev etaleZ (X : Scheme.{0}) : EtaleAb X :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift ℤ))

/-- 由到第零层的投影诱导的边缘映射，取 Z 为常值整数层时靶为层上同调。 -/
noncomputable def edge {C : Type 1} [Category.{1} C] [Abelian C]
    [HasDerivedCategory.{1} C] [HasExt.{0} C] (Z : C) {B : C} {K : DerivedCategory C}
    (p : K ⟶ (singleFunctor C 0).obj B) (n : ℕ) :
    ShiftedHom ((singleFunctor C 0).obj Z) K (n : ℤ) →+ Ext.{0} Z B n :=
  Ext.homAddEquiv.symm.toAddMonoidHom.comp (Preadditive.rightComp _ (p⟦(n : ℤ)⟧'))

/-- 两层 étale 超上同调的下降公式。K 是 κ : B → A[r+2] 的纤维，
故两层位于 0 与 -(r+1) 次。边缘映射的像是本次微分的核，
下一次边缘映射的核同构于本次微分的余核。 -/
theorem main :
    ∀ (X : Scheme.{0}) [HasDerivedCategory.{1} (EtaleAb X)]
      (A B : EtaleAb X) (r : ℕ) (κ : Ext.{0} B A (r + 2))
      (K : DerivedCategory (EtaleAb X)) (p : K ⟶ (singleFunctor _ 0).obj B)
      (δ : ((singleFunctor _ 0).obj A)⟦((r + 2 : ℕ) : ℤ)⟧ ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk p κ.hom δ ∈ distTriang _ →
      let d (n : ℕ) : B.H n →+ A.H (n + (r + 2)) := κ.postcomp (etaleZ X) rfl
      ∀ n : ℕ, (edge (etaleZ X) p n).range = (d n).ker ∧
        Nonempty ((A.H (n + (r + 2)) ⧸ (d n).range) ≃+
          (edge (etaleZ X) p (n + 1)).ker) := by sorry

end OMA.S_mo_352851
