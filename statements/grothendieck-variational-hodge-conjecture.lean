import Mathlib

namespace OMA.S_grothendieck_variational_hodge_conjecture

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits

/-- 有理 Betti 上同调 H⁰，以有理奇异同调 H₀ 的对偶表示。 -/
abbrev BettiZero (Y : TopCat.{0}) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)).obj Y ⟶
    ModuleCat.of ℚ ℚ

/-- 在点 y 的同调类上取值。H₀ 的直和分解中，每个道路连通分支贡献一份 ℚ。 -/
noncomputable def valueAt {Y : TopCat.{0}} (α : BettiZero Y) (y : Y) : ℚ :=
  (Sigma.ι (fun _ : ZerothHomotopy Y => ModuleCat.of ℚ ℚ) (.mk y) ≫
    (Y.singularHomology₀Iso (ModuleCat.of ℚ ℚ)).inv ≫ α) (1 : ℚ)

/-- 变分 Hodge 猜想在 p = 0 时的逐纤维判据。X 表示代数纤维，Y 表示其解析空间，
π 表示比较映射。在不可约分支均为开集时，开闭集的唯一下降等价于每个有理 H⁰ 类
都由唯一的余维零代数循环表示。循环仅支撑在各分支的泛点上，分支的类是其示性函数。
此判据适用于纤维上的任意类，无需假设它来自全局平坦截面。 -/
theorem main :
    ∀ (X : Scheme.{0}) [AlgebraicGeometry.IsNoetherian X] (Y : TopCat.{0}) [LocallyPathConnectedSpace Y]
      (π : C(Y, X)), (∀ Z ∈ irreducibleComponents X, IsOpen Z) →
      ((∀ U : Set Y, IsClopen U → ∃! V : Set X, IsClopen V ∧ π ⁻¹' V = U) ↔
       (∀ α : BettiZero Y, ∃! z : AlgebraicCycle X ℚ,
         z.support ⊆ genericPoints X ∧
         ∀ η ∈ genericPoints X, ∀ y : Y, π y ∈ closure {η} → z η = valueAt α y)) := by sorry

end OMA.S_grothendieck_variational_hodge_conjecture
