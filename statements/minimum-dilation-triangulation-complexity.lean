import Mathlib

/-!
# 最小膨胀三角剖分的距离表判据

原题 https://lefttosolve.com/p/minimum-dilation-triangulation-complexity

对有限有理点集，给出只需一张实数距离表的等价可行性条件。
在原题的非共线输入上，三角剖分用极大的平面直线图表示。
-/

namespace OMA.S_minimum_dilation_triangulation_complexity

abbrev QPoint := ℚ × ℚ

def sqDist (a b : QPoint) : ℚ :=
  (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

noncomputable def euclid (a b : QPoint) : ℝ :=
  Real.sqrt (sqDist a b : ℝ)

def orient (a b c : QPoint) : ℚ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- 无向简单直线图。共线时用平方距离排除边内部的顶点，
最后一项用两个方向的异侧测试排除真交叉。 -/
def PlaneGraph {P : Finset QPoint} (E : ↥P → ↥P → Prop) : Prop :=
  (∀ a b, E a b → a ≠ b ∧ E b a) ∧
  (∀ a b c : ↥P, E a b →
    orient a b c ≠ 0 ∨ sqDist a b ≤ sqDist a c + sqDist c b) ∧
  (∀ a b c d : ↥P, E a b → E c d →
    0 ≤ orient a b c * orient a b d ∨ 0 ≤ orient c d a * orient c d b)

/-- 沿图中边行走，最后一个指标记录欧氏总长度。 -/
inductive Walk {P : Finset QPoint} (E : ↥P → ↥P → Prop) : ↥P → ↥P → ℝ → Prop
  | nil (x : ↥P) : Walk E x x 0
  | cons {x z y : ↥P} {r : ℝ} (edge : E x z) (tail : Walk E z y r) :
      Walk E x y (euclid x z + r)

structure MetricTable {V : Type} (d : V → V → ℝ) : Prop where
  diag : ∀ x, d x x = 0
  pos : ∀ x y, x ≠ y → 0 < d x y
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x y ≤ d x z + d z y

/-- 不能经过任何第三点等长分解的点对。 -/
def essential {V : Type} (d : V → V → ℝ) (x y : V) : Prop :=
  x ≠ y ∧ ∀ z, z ≠ x → z ≠ y → d x y < d x z + d z y

/-- 右端只含有限点上的检验和有理系数的至多二次约束。
该等价对任意有限点集成立，允许三个或更多点共线。 -/
theorem main :
    ∀ (P : Finset QPoint) (t : ℚ), 1 < t →
      ((∃ E : ↥P → ↥P → Prop, Maximal PlaneGraph E ∧
        ∀ x y : ↥P, x ≠ y → ∃ r : ℝ, Walk E x y r ∧ r ≤ (t : ℝ) * euclid x y) ↔
      (∃ d : ↥P → ↥P → ℝ, MetricTable d ∧ PlaneGraph (essential d) ∧
        (∀ x y : ↥P, essential d x y → d x y ^ 2 = (sqDist x y : ℝ)) ∧
        ∀ x y : ↥P, x ≠ y → d x y ^ 2 ≤ (t : ℝ) ^ 2 * (sqDist x y : ℝ))) := by sorry

end OMA.S_minimum_dilation_triangulation_complexity
