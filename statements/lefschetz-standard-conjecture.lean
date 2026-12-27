import Mathlib

/-!
# Lefschetz 标准猜想的算子判据与 Künneth 投影

原题 https://lefttosolve.com/p/lefschetz-standard-conjecture

这里证明原题中 Kleiman 等价表述的代数部分。以中维为原点，H j 表示
H^(d+j)，C a 表示余维 d+a 的有理代数对应在总上同调上诱导的算子。
只用它们对加减、复合的封闭性及次数规律，不要求对系数域 K 的数乘封闭。
-/

namespace OMA.S_lefschetz_standard_conjecture

structure LefschetzData (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  d : ℕ
  H : ℤ → Submodule K V
  L : Module.End K V
  C : ℤ → AddSubgroup (Module.End K V)
  diagonal : (1 : Module.End K V) ∈ C 0
  hyperplane : L ∈ C 1
  compose : ∀ {a b : ℤ} {f g : Module.End K V}, f ∈ C a → g ∈ C b → f * g ∈ C (a + b)
  shift : ∀ {a : ℤ} {f : Module.End K V}, f ∈ C a →
    ∀ j : ℤ, ∀ x ∈ H j, f x ∈ H (j + 2 * a)

namespace LefschetzData

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (X : LefschetzData K V)

/-- 起点在 H^(d-s) 的原始类，其链为 x, Lx, ..., L^s x。 -/
def Primitive (s : ℕ) (x : V) : Prop :=
  x ∈ X.H (-(s : ℤ)) ∧ (X.L ^ (s + 1)) x = 0

/-- 只用 Lefschetz 分解的生成性。 -/
def Spanned : Prop :=
  ∀ j : ℤ, X.H j ≤ Submodule.span K {y | ∃ s ≤ X.d, ∃ r ≤ s,
    2 * (r : ℤ) - s = j ∧ ∃ x, X.Primitive s x ∧ (X.L ^ r) x = y}

/-- n = d-i。对应 Z 仅须在 H^(d+n) 上实现 L^n 的逆。 -/
def Inverses : Prop :=
  ∀ n ≤ X.d, ∃ Z ∈ X.C (-(n : ℤ)),
    (∀ x ∈ X.H (-(n : ℤ)), Z ((X.L ^ n) x) = x) ∧
    (∀ y ∈ X.H (n : ℤ), (X.L ^ n) (Z y) = y)

/-- 同一个余维 d-1 的对应在每条原始链上实现无系数的降算子。 -/
def Lowering : Prop :=
  ∃ Λ ∈ X.C (-1), ∀ s ≤ X.d, ∀ x, X.Primitive s x →
    Λ x = 0 ∧ ∀ r < s, Λ ((X.L ^ (r + 1)) x) = (X.L ^ r) x

end LefschetzData

theorem main :
    ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (X : LefschetzData K V),
      X.Spanned →
      (X.Inverses ↔ X.Lowering) ∧
      (X.Inverses → ∀ j : ℤ, ∃ π ∈ X.C 0, ∀ k : ℤ, ∀ y ∈ X.H k,
        π y = if k = j then y else 0) := by
  sorry

end OMA.S_lefschetz_standard_conjecture
