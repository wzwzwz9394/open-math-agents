import Mathlib

namespace OMA.S_exact_subrank_matrix_multiplication

/-- 普通矩阵乘法经三个独立的复线性映射精确实现逐坐标乘法。 -/
def Realizes {r n : ℕ}
    (X Y : (Fin n → ℂ) →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (L : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] (Fin n → ℂ)) : Prop :=
  ∀ x y, L (X x * Y y) = x * y

/-- 阶数为 r 的一次矩阵乘法可以恢复 n 个独立的标量乘积。 -/
def Achievable (r n : ℕ) : Prop :=
  ∃ (X Y : (Fin n → ℂ) →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (L : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] (Fin n → ℂ)), Realizes X Y L

/-- 可逆编码的支撑给出维数上界。五阶时，若某个标准基向量的
第二编码可逆，则最大值恰为 13。相同的分块构造给出一般的无条件放大律。 -/
theorem main :
    (∀ (r n : ℕ) (X Y : (Fin n → ℂ) →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
      (L : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] (Fin n → ℂ)),
      Realizes X Y L → ∀ (s : Finset (Fin n)) (y : Fin n → ℂ),
      (∀ i, i ∉ s → y i = 0) → IsUnit (Y y) → 2 * n ≤ r * r + s.card) ∧
    IsGreatest {n : ℕ | ∃ (X Y : (Fin n → ℂ) →ₗ[ℂ] Matrix (Fin 5) (Fin 5) ℂ)
      (L : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] (Fin n → ℂ)),
      Realizes X Y L ∧ ∃ i : Fin n, IsUnit (Y (Pi.single i 1))} 13 ∧
    (∀ r n : ℕ, Achievable r n → Achievable (5 * r) (13 * n)) := by sorry

end OMA.S_exact_subrank_matrix_multiplication
