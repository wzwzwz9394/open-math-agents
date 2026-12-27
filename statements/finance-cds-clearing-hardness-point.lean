import Mathlib

namespace OMA.S_finance_cds_clearing_hardness_point

/-- 有理数网络。cds j i k 是 j 写给 i、以 k 为参考银行的合约名义本金总额。 -/
structure Network (n : ℕ) where
  cash : Fin n → ℚ
  debt : Fin n → Fin n → ℚ
  cds : Fin n → Fin n → Fin n → ℚ
  cash_nonneg : ∀ i, 0 ≤ cash i
  debt_nonneg : ∀ i j, 0 ≤ debt i j
  cds_nonneg : ∀ i j k, 0 ≤ cds i j k
  no_self : ∀ i, debt i i = 0
  distinct_banks : ∀ i j k, cds i j k ≠ 0 → i ≠ j ∧ i ≠ k ∧ j ≠ k

variable {n : ℕ}

def liabilities (N : Network n) (r : Fin n → ℚ) (i : Fin n) : ℚ :=
  ∑ j, (N.debt i j + ∑ k, (1 - r k) * N.cds i j k)

/-- 按参考银行 k 汇总 CDS 收款，与 k 的普通债务付款合并。 -/
def assets (N : Network n) (r : Fin n → ℚ) (i : Fin n) : ℚ :=
  N.cash i + ∑ k, (r k * N.debt k i + (1 - r k) * ∑ j, r j * N.cds j i k)

def recovery (N : Network n) (r : Fin n → ℚ) (i : Fin n) : ℚ :=
  if 0 < liabilities N r i then min 1 (assets N r i / liabilities N r i) else 1

/-- 从 27/100 到 73/100 的七个等距档位。 -/
def rate (x : Fin n → ℕ) (i : Fin n) : ℚ :=
  27 / 100 + 23 / 300 * (x i : ℚ)

def step (N : Network n) (x : Fin n → ℕ) (i : Fin n) : ℕ :=
  if x i < 6 ∧ rate x i + 27 / 100 < recovery N (rate x) i then x i + 1 else x i

/-- CLEAR(27/100) 的一个可构造子类。对现金不足以保证最低回收率 46/100
的银行，要求按参考银行计算的 CDS 净敞口之和不超过网格内的最小负债。
允许违约的 CDS 卖方、未完全对冲的 CDS 和循环依赖。 -/
theorem main :
    ∀ (n : ℕ) (N : Network n),
      (∀ i, N.cash i < 46 / 100 * liabilities N (fun _ => 27 / 100) i →
        (∑ k, max 0 (73 / 100 * (∑ j, N.cds j i k) - N.debt k i)) ≤
          liabilities N (fun _ => 73 / 100) i) →
      let r := rate ((step N)^[6 * n] (fun _ => 0))
      ∀ i, r i ∈ Set.Icc (0 : ℚ) 1 ∧ |r i - recovery N r i| ≤ 27 / 100 := by sorry

end OMA.S_finance_cds_clearing_hardness_point
