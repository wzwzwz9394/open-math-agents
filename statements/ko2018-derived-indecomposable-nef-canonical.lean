import Mathlib

namespace OMA.S_ko2018_derived_indecomposable_nef_canonical

open CategoryTheory CategoryTheory.Limits

/-- Kawatani–Okawa 猜想的范畴论障碍。设复线性三角范畴的总 Hom 有限维，
自等价 S 与平移交换并满足 Serre 对偶的消失等价。若非零对象 E 的各平移之间
每个非零态射都是同构（特别地，E 可以是例外对象），且不可分解对象 Y
不同构于 E 的任何平移，则存在非平凡半正交分解 ⟨A, B⟩。两个分量都可容许，
A 是 E 的分次右正交，B 的不可分解对象都同构于 E 的平移。 -/
theorem main :
    ∀ (C : Type 1) [Category.{0} C] [HasZeroObject C] [HasShift C ℤ]
      [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
      [Pretriangulated C] [IsTriangulated C] [Linear ℂ C]
      [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)],
      (∀ X Y : C, ∃ s : Finset ℤ, ∀ n ∉ s,
        (∀ f : X⟦n⟧ ⟶ Y, f = 0) ∧ (∀ g : X ⟶ Y⟦n⟧, g = 0)) →
      ∀ (S : C ≌ C) [S.functor.CommShift ℤ],
      (∀ X Y : C, (∀ f : X ⟶ Y, f = 0) ↔ (∀ g : Y ⟶ S.functor.obj X, g = 0)) →
      ∀ E Y : C, ¬ IsZero E → Indecomposable Y →
      (∀ i j : ℤ, ∀ f : E⟦i⟧ ⟶ E⟦j⟧, f ≠ 0 → IsIso f) →
      (∀ n : ℤ, ¬ Nonempty (Y ≅ E⟦n⟧)) →
      ∃ A B : ObjectProperty C,
        A.IsTriangulated ∧ B.IsTriangulated ∧
        A.IsClosedUnderIsomorphisms ∧ B.IsClosedUnderIsomorphisms ∧
        A.ι.IsLeftAdjoint ∧ A.ι.IsRightAdjoint ∧
        B.ι.IsLeftAdjoint ∧ B.ι.IsRightAdjoint ∧
        B E ∧ (∃ X, A X ∧ ¬ IsZero X) ∧ (∃ X, B X ∧ ¬ IsZero X) ∧
        (∀ X, A X ↔ ∀ n : ℤ, ∀ f : E⟦n⟧ ⟶ X, f = 0) ∧
        (∀ X, B X → Indecomposable X → ∃ n : ℤ, Nonempty (X ≅ E⟦n⟧)) ∧
        B ≤ A.leftOrthogonal ∧ B.extensionProduct A = ⊤ := by sorry

end OMA.S_ko2018_derived_indecomposable_nef_canonical
