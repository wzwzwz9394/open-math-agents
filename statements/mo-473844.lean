import Mathlib

namespace OMA.S_mo_473844

open scoped commutatorElement

/-- 原环带上保留的基点，以及每轮两条带子的正、反向入口。 -/
inductive Mark where
  | base
  | cPos (i : ℕ)
  | cNeg (i : ℕ)
  | bPos (i : ℕ)
  | bNeg (i : ℕ)
  deriving DecidableEq

open Mark

/-- 沿带子走到另一端。基点处没有带子。 -/
def mate : Mark → Mark
  | base => base
  | cPos i => cNeg i
  | cNeg i => cPos i
  | bPos i => bNeg i
  | bNeg i => bPos i

/-- 在原边界上交错放置同一轮的四个粘贴区间。 -/
def feet (i : ℕ) : List Mark := [cPos i, bNeg i, cNeg i, bPos i]

def oldBoundary (n : ℕ) : List Mark := base :: (List.range n).flatMap feet

/-- 新边界的后继规则为先过带子，再沿原边界走到下一个标记。 -/
def step (n : ℕ) (x : Mark) : Mark := (oldBoundary n).formPerm (mate x)

def tour (n : ℕ) : List Mark := List.iterate (step n) base (4 * n + 1)

/-- 按原题的乘法次序记录 holonomy，反向经过带子时取逆。 -/
def label {G : Type} [Group G] (f : G) (c b : ℕ → G) : Mark → G
  | base => f
  | cPos i => c i
  | cNeg i => (c i)⁻¹
  | bPos i => b i
  | bNeg i => (b i)⁻¹

/-- 任意轮数的边界追踪。一次闭合遍历恰好经过所有入口各一次。
下一轮只延长回到基点前的部分，沿回路读出的 holonomy 是有序交换子积乘在 f 的右侧。 -/
theorem main :
    ∀ n : ℕ, (tour n).Nodup ∧ (tour n).Perm (oldBoundary n) ∧
      (step n)^[4 * n + 1] base = base ∧
      tour (n + 1) = tour n ++ [cPos n, bPos n, cNeg n, bNeg n] ∧
      ∀ (G : Type) [Group G] (f : G) (c b : ℕ → G),
        ((tour n).map (label f c b)).prod =
          f * ((List.range n).map fun i => ⁅c i, b i⁆).prod := by sorry

end OMA.S_mo_473844
