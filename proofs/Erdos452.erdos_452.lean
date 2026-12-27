import FormalConjectures.ErdosProblems.«452»

/-!
# Erdős 452 的逐点精确公式

从左到右读取区间中的整数，用两个自然数分别记录当前权重和累计权重。
每个正数位 j 上的数字等于长度至少为 j 的连续合格段的个数，
因为每一段恰在第 j 步贡献一次该位。下面直接证明累计权重的上下界。
-/

open scoped ArithmeticFunction.omega

namespace OmegaDigits

/-- 以不同素因子个数给出的双指数阈值。 -/
def passes (n : ℕ) : Prop :=
  1 < n ∧ (n : ℝ) < Real.exp (Real.exp (n.primeFactors.card : ℝ))

/-- 取基数 B = x + 3。第一分量从 1 开始，每通过一个数就乘 B，
遇到未通过的数就重置为 1。第二分量累加第一分量的所有取值，含初值。 -/
noncomputable def encode (x : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => by
    classical
    let p := encode x k
    let w := if passes (x + k) then p.1 * (x + 3) else 1
    exact (w, p.2 + w)

end OmegaDigits

/-- 共 x + 2 项，每项都是基数的幂，求和无进位。取最高非零位的下标。 -/
noncomputable def OMA.answer (x : ℕ) : ℕ :=
  Nat.log (x + 3) (OmegaDigits.encode x (x + 1)).2

namespace OmegaDigits

theorem passes_iff (n : ℕ) :
    passes n ↔ Real.log (Real.log (n : ℝ)) < (ω n : ℝ) := by
  by_cases hn : 1 < n
  · have hr : 1 < (n : ℝ) := by exact_mod_cast hn
    rw [passes, and_iff_right hn, Real.log_lt_iff_lt_exp (Real.log_pos hr),
      Real.log_lt_iff_lt_exp (zero_lt_one.trans hr), ArithmeticFunction.cardDistinctFactors_apply,
      ← Nat.toFinset_factors, List.card_toFinset]
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp [passes]

theorem total_step (x k : ℕ) :
    (encode x (k + 1)).2 = (encode x k).2 + (encode x (k + 1)).1 := by
  rw [encode]

theorem weight_le_total (x k : ℕ) : (encode x k).1 ≤ (encode x k).2 := by
  cases k with
  | zero => exact le_rfl
  | succ k => rw [total_step]; exact Nat.le_add_left _ _

theorem total_mono (x : ℕ) : Monotone (fun k => (encode x k).2) := by
  apply monotone_nat_of_le_succ
  intro k
  exact (Nat.le_add_right _ _).trans_eq (total_step x k).symm

/-- 每个权重的指数都有一个以 x+k 为右开端点的区间作见证。 -/
theorem witness (x k : ℕ) :
    ∃ s d : ℕ, x ≤ s ∧ s + d = x + k ∧
      (∀ n ∈ Finset.Ico s (s + d), Real.log (Real.log (n : ℝ)) < (ω n : ℝ)) ∧
      (encode x k).1 = (x + 3) ^ d := by
  induction k with
  | zero => exact ⟨x, 0, le_rfl, rfl, by simp, by simp [encode]⟩
  | succ k ih =>
    by_cases h : passes (x + k)
    · obtain ⟨s, d, hs, he, hg, hw⟩ := ih
      refine ⟨s, d + 1, hs, by omega, ?_, ?_⟩
      · intro n hn
        rw [Finset.mem_Ico] at hn
        by_cases hn' : n = x + k
        · subst n
          exact (passes_iff _).mp h
        · exact hg n (Finset.mem_Ico.mpr (by omega))
      · simp only [encode, if_pos h, hw, pow_succ]
    · exact ⟨x + (k + 1), 0, by omega, rfl, by simp, by simp [encode, h]⟩

/-- 反向估计。连续 d 次通过阈值，权重至少乘上 B^d。 -/
theorem interval_bound (x s d : ℕ) (hs : x ≤ s)
    (hg : ∀ n ∈ Finset.Ico s (s + d), Real.log (Real.log (n : ℝ)) < (ω n : ℝ)) :
    (x + 3) ^ d ≤ (encode x (s - x + d)).1 := by
  induction d with
  | zero =>
    obtain ⟨_, j, _, _, _, hw⟩ := witness x (s - x + 0)
    rw [hw]
    exact Nat.pow_le_pow_right (by omega) (Nat.zero_le j)
  | succ d ih =>
    have h : passes (x + (s - x + d)) := by
      apply (passes_iff _).mpr
      exact hg _ (Finset.mem_Ico.mpr (by omega))
    have h' := ih (fun n hn => hg n (Finset.mem_Ico.mpr (by
      rw [Finset.mem_Ico] at hn
      omega)))
    rw [← Nat.add_assoc, pow_succ, encode]
    simpa only [if_pos h] using Nat.mul_le_mul_right (x + 3) h'

theorem decode (x : ℕ) : Erdos452.largeOmegaIntervalLength x = OMA.answer x := by
  classical
  let m := Erdos452.largeOmegaIntervalLength x
  let feasible := fun d : ℕ => ∃ s, x ≤ s ∧ s + d ≤ 2 * x + 1 ∧
      ∀ n ∈ Finset.Ico s (s + d), Real.log (Real.log (n : ℝ)) < (ω n : ℝ)
  have hm : feasible m := by
    refine Nat.findGreatest_spec (P := feasible) (Nat.zero_le (x + 1)) ?_
    exact ⟨x, le_rfl, by omega, by simp⟩
  suffices Nat.log (x + 3) (encode x (x + 1)).2 = m from this.symm
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · obtain ⟨s, hs, he, hg⟩ := hm
    exact (interval_bound x s m hs hg).trans
      ((weight_le_total _ _).trans (total_mono x (show s - x + m ≤ x + 1 by omega)))
  · have bound (k : ℕ) (hk : k ≤ x + 1) :
        (encode x k).1 ≤ (x + 3) ^ m := by
      obtain ⟨s, d, hs, he, hg, hw⟩ := witness x k
      rw [hw]
      apply Nat.pow_le_pow_right (by omega)
      unfold m Erdos452.largeOmegaIntervalLength
      exact Nat.le_findGreatest (by omega) ⟨s, hs, by omega, hg⟩
    have sum_bound (k : ℕ) (hk : k ≤ x + 1) :
        (encode x k).2 ≤ (x + 3) ^ m * (k + 1) := by
      induction k with
      | zero => simpa only [Nat.zero_add, Nat.mul_one, encode] using bound 0 hk
      | succ k ih =>
        rw [total_step, Nat.mul_succ]
        exact Nat.add_le_add (ih (by omega)) (bound _ hk)
    rw [pow_succ]
    exact lt_of_le_of_lt (sum_bound _ le_rfl)
      (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))

end OmegaDigits

theorem OMA.solution : Erdos452.erdos_452.answer = OMA.answer → type_of% @Erdos452.erdos_452 := by
  intro h
  rw [h]
  exact funext OmegaDigits.decode
