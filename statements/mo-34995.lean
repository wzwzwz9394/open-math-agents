import Mathlib

namespace OMA.S_mo_34995

/-- 确定性多栈机，所有工作栈的字母表均有限。 -/
abbrev Machine := {M : Turing.TM2ComputableAux (Option Bool) Bool //
  ∀ k, Finite (M.tm.Γ k)}

/-- 输入为二进制串 x、分隔符和证书 w，停机时输出一位 b。记录实际步数。 -/
abbrev Run (M : Machine) (x w : List Bool) (b : Bool) :=
  Turing.TM2Outputs M.val.tm
    ((x.map some ++ [none] ++ w.map some).map M.val.inputAlphabet.symm)
    (some [M.val.outputAlphabet.symm b])

open Classical in
/-- 判定机的证书为空。 -/
def P : Set (Set (List Bool)) :=
  {L | ∃ (M : Machine) (r : ∀ x : List Bool, Run M x [] (decide (x ∈ L)))
      (p : Polynomial ℕ), ∀ x, (r x).steps ≤ p.eval x.length}

/-- 多项式长度的证书。验证机对所有长度合规的证书都须在多项式时间内给出答案。 -/
def NP : Set (Set (List Bool)) :=
  {L | ∃ (M : Machine) (q p : Polynomial ℕ) (V : List Bool → List Bool → Bool),
    (∀ x w : List Bool, w.length ≤ q.eval x.length →
      ∃ r : Run M x w (V x w), r.steps ≤ p.eval x.length) ∧
    ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧ V x w = true}

open Classical in
/-- 分离等价于存在这样的 NP 语言，每台正确判定机都有一列同答案、长度严格递增
的输入，沿该列的运行时间最终超过每个固定多项式。 -/
theorem main :
    P ≠ NP ↔
    ∃ L ∈ NP, ∀ (M : Machine) (r : ∀ x : List Bool, Run M x [] (decide (x ∈ L))),
      ∃ (b : Bool) (xs : ℕ → List Bool),
        StrictMono (fun n => (xs n).length) ∧
        (∀ n, xs n ∈ L ↔ b = true) ∧
        ∀ p : Polynomial ℕ, ∃ N : ℕ, ∀ n ≥ N,
          p.eval (xs n).length < (r (xs n)).steps := by sorry

end OMA.S_mo_34995
