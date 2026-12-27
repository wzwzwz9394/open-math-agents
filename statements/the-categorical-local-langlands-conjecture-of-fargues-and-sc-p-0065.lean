import Mathlib

namespace OMA.S_the_categorical_local_langlands_conjecture_of_fargues_and_sc_p_0065

open CategoryTheory CategoryTheory.Limits

/-- 三角范畴中的紧对象。取值于交换群的 Hom(X, -) 保持所有小余积。 -/
def compactObjects (A : Type 1) [Category.{0} A] [Preadditive A] : ObjectProperty A :=
  fun X => ∀ I : Type, PreservesColimitsOfShape (Discrete I)
    (preadditiveCoyoneda.obj (Opposite.op X))

/-- Fargues–Scholze 猜想在同伦范畴层面的生成元判据。
S 和 A 分别代表谱侧与自守侧，W 代表作用于 Whittaker 层的函子。
若 G 厚生成自守侧的紧对象，只需在生成元之间的各次移位上检验余单位诱导的双射。
此条件等价于 R 在紧对象上全忠实且其本质像恰为 R(G) 的厚包络。
将该包络识别为猜想中的幂零奇异支撑子范畴仍是几何问题。 -/
theorem main :
    ∀ (S A : Type 1) [Category.{0} S] [Category.{0} A]
      [HasZeroObject S] [HasZeroObject A] [HasCoproducts.{0} A]
      [Preadditive S] [Preadditive A] [HasShift S ℤ] [HasShift A ℤ]
      [∀ n : ℤ, (shiftFunctor S n).Additive] [∀ n : ℤ, (shiftFunctor A n).Additive]
      [Pretriangulated S] [Pretriangulated A] [IsTriangulated S] [IsTriangulated A]
      [IsIdempotentComplete (compactObjects A).FullSubcategory]
      (W : S ⥤ A) (R : A ⥤ S) [W.CommShift ℤ] [R.CommShift ℤ]
      (adj : W ⊣ R) [adj.IsTriangulated]
      (G : ObjectProperty A) [G.Nonempty], G.triangEnvelope = compactObjects A →
      ((∀ (X Y : A), G X → G Y → ∀ n : ℤ,
          Function.Bijective (fun f : X ⟶ Y⟦n⟧ => adj.counit.app X ≫ f)) ↔
        (Nonempty ((compactObjects A).ι ⋙ R).FullyFaithful ∧
          (compactObjects A).map R = (G.map R).triangEnvelope)) := by sorry

end OMA.S_the_categorical_local_langlands_conjecture_of_fargues_and_sc_p_0065
