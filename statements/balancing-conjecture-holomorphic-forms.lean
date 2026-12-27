import Mathlib

/-!
# Balancing Conjecture 的复射影空间情形

来源 https://lefttosolve.com/p/balancing-conjecture-holomorphic-forms

在 ℙⁿ × ℙⁿ 的标准 Chow 环 ℤ[x,y]/(x^(n+1),y^(n+1)) 中，余维 n 的类有唯一的
n 次齐次代表元。对角线 D 满足 D(x-y) = 0，且与 y^n 的交数 D(1,0) 为 1。
第一部分刻画此代表元。分解中的 x^n 支撑在点 × ℙⁿ 上，含因子 y 的余项可支撑在
ℙⁿ × 超平面上，因而对应 N = 1、权重 0。

第二部分采用全纯形式沿穿孔仿射锥到 ℙⁿ 的投影拉回后的描述。只用拉回形式的
缩放不变性就能证明所有正次数的形式消失，无须额外假设水平方向条件。
-/

namespace OMA.S_balancing_conjecture_holomorphic_forms

open MvPolynomial

theorem main :
    ∀ n : ℕ, 0 < n →
      (∀ D : MvPolynomial (Fin 2) ℤ,
        (D.IsHomogeneous n ∧ eval ![1, 0] D = 1 ∧
          D * (X 0 - X 1) ∈ Ideal.span ({X 0 ^ (n + 1), X 1 ^ (n + 1)} :
            Set (MvPolynomial (Fin 2) ℤ))) ↔
        D = X 0 ^ n + X 1 * ∑ i ∈ Finset.range n, X 0 ^ i * X 1 ^ (n - 1 - i)) ∧
      (let E := Fin (n + 1) → ℂ
       ∀ q : ℕ, 0 < q → ∀ ω : E → (E [⋀^Fin q]→L[ℂ] ℂ),
         DifferentiableOn ℂ ω ({0}ᶜ : Set E) →
         (∀ z : E, z ≠ 0 → ∀ c : ℂ, c ≠ 0 → ∀ v : Fin q → E,
           ω (c • z) (fun i => c • v i) = ω z v) →
         ∀ z : E, z ≠ 0 → ω z = 0) := by sorry

end OMA.S_balancing_conjecture_holomorphic_forms
