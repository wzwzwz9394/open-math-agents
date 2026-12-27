import OMAReductions.R_Erdos288_erdos_288_R3_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2Proof

open Finset Real Chebyshev
open ArithmeticFunction hiding log
open scoped Nat.Prime

/-! ### 1. Numerical bounds on `log 2`, `log 3`, `log 5`, and the Chebyshev constant -/

private lemma log_two_bounds : (0.6928 : ℝ) ≤ log 2 ∧ log 2 ≤ 0.6935 := by
  have h := abs_log_sub_add_sum_range_le (x := (1 / 2 : ℝ)) (by norm_num) 12
  have h1 : (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
  rw [h1, Real.log_inv] at h
  rw [abs_le] at h
  have hsum : ∑ i ∈ range 12, (1 / 2 : ℝ) ^ (i + 1) / (i + 1) =
      (1 / 2 : ℝ) ^ 1 / 1 + (1 / 2 : ℝ) ^ 2 / 2 + (1 / 2 : ℝ) ^ 3 / 3 +
      (1 / 2 : ℝ) ^ 4 / 4 + (1 / 2 : ℝ) ^ 5 / 5 + (1 / 2 : ℝ) ^ 6 / 6 +
      (1 / 2 : ℝ) ^ 7 / 7 + (1 / 2 : ℝ) ^ 8 / 8 + (1 / 2 : ℝ) ^ 9 / 9 +
      (1 / 2 : ℝ) ^ 10 / 10 + (1 / 2 : ℝ) ^ 11 / 11 + (1 / 2 : ℝ) ^ 12 / 12 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  norm_num at h
  constructor <;> linarith

private lemma log_three_bounds : (1.097 : ℝ) ≤ log 3 ∧ log 3 ≤ 1.100 := by
  have h2 := log_two_bounds
  have h := abs_log_sub_add_sum_range_le (x := (1 / 3 : ℝ)) (by norm_num) 7
  have h1 : (1 - (1 / 3 : ℝ)) = (2 : ℝ) / 3 := by norm_num
  rw [h1, Real.log_div (by norm_num) (by norm_num)] at h
  rw [abs_le] at h
  have hsum : ∑ i ∈ range 7, (1 / 3 : ℝ) ^ (i + 1) / (i + 1) =
      (1 / 3 : ℝ) ^ 1 / 1 + (1 / 3 : ℝ) ^ 2 / 2 + (1 / 3 : ℝ) ^ 3 / 3 +
      (1 / 3 : ℝ) ^ 4 / 4 + (1 / 3 : ℝ) ^ 5 / 5 + (1 / 3 : ℝ) ^ 6 / 6 +
      (1 / 3 : ℝ) ^ 7 / 7 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  norm_num at h
  constructor <;> linarith

private lemma log_five_bounds : (1.608 : ℝ) ≤ log 5 ∧ log 5 ≤ 1.611 := by
  have h2 := log_two_bounds
  have h := abs_log_sub_add_sum_range_le (x := (1 / 5 : ℝ)) (by norm_num) 5
  have h1 : (1 - (1 / 5 : ℝ)) = (4 : ℝ) / 5 := by norm_num
  rw [h1, Real.log_div (by norm_num) (by norm_num)] at h
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  rw [h4, abs_le] at h
  have hsum : ∑ i ∈ range 5, (1 / 5 : ℝ) ^ (i + 1) / (i + 1) =
      (1 / 5 : ℝ) ^ 1 / 1 + (1 / 5 : ℝ) ^ 2 / 2 + (1 / 5 : ℝ) ^ 3 / 3 +
      (1 / 5 : ℝ) ^ 4 / 4 + (1 / 5 : ℝ) ^ 5 / 5 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  norm_num at h
  constructor <;> linarith

private noncomputable def chebA : ℝ :=
  log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30

private lemma chebA_le : chebA ≤ 0.923 := by
  have h30 : log (30 : ℝ) = log 2 + log 3 + log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  unfold chebA
  rw [h30]
  linarith [log_two_bounds.2, log_three_bounds.2, log_five_bounds.2]

private lemma log_le_linear {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    log x ≤ x / c - 1 + log c := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hc)
  rw [Real.log_div hx.ne' hc.ne'] at h
  linarith

/-! ### 2. Log-factorial `T(n)` and elementary Stirling bounds -/

private noncomputable def T (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, log k

private lemma T_eq_log_factorial (n : ℕ) : T n = log (n.factorial : ℝ) := by
  induction n with
  | zero => simp [T]
  | succ m ih =>
    unfold T
    rw [sum_Icc_succ_top (by omega), show (∑ k ∈ Icc 1 m, log (k : ℝ)) = T m from rfl, ih,
      Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring

private noncomputable def stirlF (x : ℝ) : ℝ := x * log x - x

private lemma stirlF_sub_ge {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) * log a ≤ stirlF b - stirlF a := by
  unfold stirlF
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hlog
  have hmul : b * (log a - log b) ≤ b * (a / b - 1) :=
    mul_le_mul_of_nonneg_left hlog hb.le
  have hsimp : b * (a / b - 1) = a - b := by field_simp
  linarith

private lemma stirlF_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    stirlF b - stirlF a ≤ (b - a) * log b := by
  unfold stirlF
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hlog
  have hmul : a * (log b - log a) ≤ a * (b / a - 1) :=
    mul_le_mul_of_nonneg_left hlog ha.le
  have hsimp : a * (b / a - 1) = b - a := by field_simp
  linarith

private lemma stirlF_le_T {n : ℕ} (hn : 1 ≤ n) : stirlF n ≤ T n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp [stirlF, T]
    · have hm : 1 ≤ m + 1 := by omega
      have hT : T (m + 1 + 1) = T (m + 1) + log ((m + 1 : ℕ) + 1 : ℝ) := by
        unfold T
        rw [sum_Icc_succ_top (by omega)]
        push_cast; ring
      have hstep := stirlF_sub_le (a := (m + 1 : ℝ)) (b := (m + 1 : ℝ) + 1)
        (by positivity) (by linarith)
      have ih' := ih hm
      push_cast at ih' hT hstep ⊢
      linarith

private lemma T_le_stirlF {n : ℕ} (hn : 1 ≤ n) : T n ≤ stirlF n + log n + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp [stirlF, T]
    · have hm : 1 ≤ m + 1 := by omega
      have hT : T (m + 1 + 1) = T (m + 1) + log ((m + 1 : ℕ) + 1 : ℝ) := by
        unfold T
        rw [sum_Icc_succ_top (by omega)]
        push_cast; ring
      have hstep := stirlF_sub_ge (a := (m + 1 : ℝ)) (b := (m + 1 : ℝ) + 1)
        (by positivity) (by linarith)
      have ih' := ih hm
      push_cast at ih' hT hstep ⊢
      linarith

private lemma T_floor_bounds {x : ℝ} {d : ℕ} (hd : 1 ≤ d) (hx : (d : ℝ) ≤ x) :
    stirlF (x / d) - log x ≤ T ⌊x / d⌋₊ ∧ T ⌊x / d⌋₊ ≤ stirlF (x / d) + log x + 1 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hq_ge : (1 : ℝ) ≤ x / d := (one_le_div hd_pos).mpr hx
  have hq_le : x / d ≤ x := div_le_self (by linarith) (by exact_mod_cast hd)
  have hm_ge1 : 1 ≤ ⌊x / d⌋₊ := Nat.one_le_floor_iff _ |>.mpr hq_ge
  have hm_ge1R : (1 : ℝ) ≤ (⌊x / d⌋₊ : ℝ) := by exact_mod_cast hm_ge1
  have hm_le : (⌊x / d⌋₊ : ℝ) ≤ x / d := Nat.floor_le (by linarith)
  have hm_gt : x / d - (⌊x / d⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (x / d)]
  constructor
  · have h1 := stirlF_le_T hm_ge1
    have h2 := stirlF_sub_le (a := (⌊x / d⌋₊ : ℝ)) (b := x / d) (by linarith) hm_le
    have h3 : (x / d - (⌊x / d⌋₊ : ℝ)) * log (x / d) ≤ 1 * log x := by
      have hlog_le : log (x / d) ≤ log x := Real.log_le_log (by linarith) hq_le
      have hlog_nn : 0 ≤ log (x / d) := Real.log_nonneg hq_ge
      nlinarith
    linarith
  · have h1 := T_le_stirlF hm_ge1
    have h2 := stirlF_sub_ge (a := (⌊x / d⌋₊ : ℝ)) (b := x / d) (by linarith) hm_le
    have h3 : 0 ≤ (x / d - (⌊x / d⌋₊ : ℝ)) * log (⌊x / d⌋₊ : ℝ) :=
      mul_nonneg (by linarith) (Real.log_nonneg hm_ge1R)
    have h4 : log (⌊x / d⌋₊ : ℝ) ≤ log x :=
      Real.log_le_log (by linarith) (hm_le.trans hq_le)
    linarith

/-! ### 3. Connecting `T(n)` to `ψ(n / k)` and Chebyshev's `(2, 3, 5, 30)` upper bound -/

private lemma T_eq_sum_psi (n : ℕ) :
    T n = ∑ k ∈ Icc 1 n, ψ ((n / k : ℕ) : ℝ) := by
  unfold T
  calc ∑ m ∈ Icc 1 n, log (m : ℝ)
      = ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, Λ d := by
          refine sum_congr rfl fun m _ ↦ ?_
          rw [vonMangoldt_sum]
    _ = ∑ m ∈ Icc 1 n, ∑ d ∈ Icc 1 n, if d ∣ m then Λ d else 0 := by
          refine sum_congr rfl fun m hm ↦ ?_
          rw [← sum_filter]
          congr 1; ext d
          simp only [Nat.mem_divisors, mem_filter, mem_Icc] at hm ⊢
          constructor
          · rintro ⟨hd, _⟩
            exact ⟨⟨Nat.pos_of_dvd_of_pos hd hm.1,
              (Nat.le_of_dvd hm.1 hd).trans hm.2⟩, hd⟩
          · rintro ⟨_, hd⟩
            exact ⟨hd, by omega⟩
    _ = ∑ d ∈ Icc 1 n, ∑ m ∈ Icc 1 n, if d ∣ m then Λ d else 0 := sum_comm
    _ = ∑ d ∈ Icc 1 n, ∑ k ∈ Icc 1 (n / d), Λ d := by
          refine sum_congr rfl fun d hd ↦ ?_
          rw [← sum_filter]
          have hd_pos : 0 < d := (mem_Icc.mp hd).1
          symm
          refine sum_bij (fun k _ ↦ d * k) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [mem_filter, mem_Icc] at hk ⊢
            exact ⟨⟨Nat.mul_pos hd_pos hk.1,
              by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hk.2⟩, ⟨k, rfl⟩⟩
          · intro k₁ _ k₂ _ h; exact Nat.eq_of_mul_eq_mul_left hd_pos h
          · intro m hm
            simp only [mem_filter, mem_Icc] at hm
            obtain ⟨k, rfl⟩ := hm.2
            refine ⟨k, mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith [hm.1.2])⟩,
              rfl⟩
            by_contra hk
            simp [show k = 0 by omega] at hm
          · intro _ _; rfl
    _ = ∑ d ∈ Icc 1 n, ∑ k ∈ Icc 1 n, if k ≤ n / d then Λ d else 0 := by
          refine sum_congr rfl fun d hd ↦ ?_
          rw [← sum_filter]
          congr 1; ext k
          simp only [mem_filter, mem_Icc] at hd ⊢
          have : n / d ≤ n := Nat.div_le_self n d
          omega
    _ = ∑ k ∈ Icc 1 n, ∑ d ∈ Icc 1 n, if k ≤ n / d then Λ d else 0 := sum_comm
    _ = ∑ k ∈ Icc 1 n, ∑ d ∈ Icc 1 (n / k), Λ d := by
          refine sum_congr rfl fun k hk ↦ ?_
          rw [← sum_filter]
          congr 1; ext d
          simp only [mem_filter, mem_Icc] at hk ⊢
          constructor
          · rintro ⟨⟨hd1, _⟩, h⟩
            exact ⟨hd1, (Nat.le_div_iff_mul_le hk.1).mpr
              (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp h)⟩
          · rintro ⟨hd1, h⟩
            exact ⟨⟨hd1, h.trans (Nat.div_le_self n k)⟩,
              (Nat.le_div_iff_mul_le hd1).mpr
                (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk.1).mp h)⟩
    _ = ∑ k ∈ Icc 1 n, ψ ((n / k : ℕ) : ℝ) := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [psi_eq_sum_Icc, Nat.floor_natCast,
            ← Finset.sum_erase_add _ _ (by simp : 0 ∈ Icc 0 (n / k))]
          simp only [ArithmeticFunction.map_zero, add_zero]
          refine sum_congr ?_ fun _ _ ↦ rfl
          ext d; simp only [mem_Icc, mem_erase]; omega

private def chebC (k : ℕ) : ℝ :=
  1 - (if 2 ∣ k then 1 else 0) - (if 3 ∣ k then 1 else 0) -
    (if 5 ∣ k then 1 else 0) + (if 30 ∣ k then 1 else 0)

private def chebS (m : ℕ) : ℝ := ∑ k ∈ Icc 1 m, chebC k

private lemma chebC_add_30 (k : ℕ) : chebC (k + 30) = chebC k := by
  unfold chebC
  have h2 : 2 ∣ k + 30 ↔ 2 ∣ k := by omega
  have h3 : 3 ∣ k + 30 ↔ 3 ∣ k := by omega
  have h5 : 5 ∣ k + 30 ↔ 5 ∣ k := by omega
  have h30 : 30 ∣ k + 30 ↔ 30 ∣ k := by omega
  simp [h2, h3, h5, h30]

private lemma chebS_30 : chebS 30 = 0 := by
  have : chebS 30 = ∑ k ∈ range 30, chebC (k + 1) := by
    unfold chebS
    refine sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc, mem_range] at hk ⊢; omega
    · intro a ha b hb h; simp only [mem_Icc] at ha hb; omega
    · intro j hj; simp only [mem_range, mem_Icc] at hj ⊢; exact ⟨j + 1, by omega, by omega⟩
    · intro k hk; simp only [mem_Icc] at hk; congr 1; omega
  rw [this]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [chebC]

private lemma chebS_add_30 (m : ℕ) : chebS (m + 30) = chebS m := by
  induction m with
  | zero =>
    rw [zero_add, chebS_30]
    simp [chebS]
  | succ k ih =>
    have h1 : chebS (k + 1 + 30) = chebS (k + 30) + chebC (k + 30 + 1) := by
      unfold chebS
      rw [show k + 1 + 30 = (k + 30) + 1 by omega, sum_Icc_succ_top (by omega)]
    have h2 : chebS (k + 1) = chebS k + chebC (k + 1) := by
      unfold chebS
      rw [sum_Icc_succ_top (by omega)]
    have h3 : chebC (k + 30 + 1) = chebC (k + 1) := by
      rw [show k + 30 + 1 = (k + 1) + 30 by omega, chebC_add_30]
    linarith

private lemma chebS_mod_30 (m : ℕ) : chebS m = chebS (m % 30) := by
  have h := Nat.div_add_mod m 30
  have : ∀ q r, chebS (30 * q + r) = chebS r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 30 * (q + 1) + r = (30 * q + r) + 30 by ring, chebS_add_30, ih]
  conv_lhs => rw [← h]
  exact this (m / 30) (m % 30)

private lemma chebS_bounds (m : ℕ) : 0 ≤ chebS m ∧ chebS m ≤ 1 := by
  rw [chebS_mod_30]
  have hm : m % 30 < 30 := Nat.mod_lt m (by norm_num)
  interval_cases h : m % 30 <;>
    (unfold chebS; norm_num [Finset.sum_Icc_succ_top, chebC])

private lemma chebS_small :
    chebS 1 = 1 ∧ chebS 2 = 1 ∧ chebS 3 = 1 ∧ chebS 4 = 1 ∧ chebS 5 = 1 ∧ chebS 6 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold chebS; norm_num [Finset.sum_Icc_succ_top, chebC])

private lemma abel_sum (c a : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Icc 1 N, c k * a k =
      (∑ k ∈ Ico 1 N, (∑ j ∈ Icc 1 k, c j) * (a k - a (k + 1))) +
      (∑ j ∈ Icc 1 N, c j) * a N := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have hm : 1 ≤ m + 1 := by omega
      rw [sum_Icc_succ_top (by omega), ih hm,
        show Ico 1 (m + 1 + 1) = insert (m + 1) (Ico 1 (m + 1)) by
          ext x; simp only [mem_Ico, mem_insert]; omega,
        sum_insert (by simp),
        sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1),
        sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      ring

private noncomputable def Delta (n : ℕ) : ℝ :=
  T n - T (n / 2) - T (n / 3) - T (n / 5) + T (n / 30)

private lemma T_div_eq_sum_dvd (n d : ℕ) (hd : 1 ≤ d) :
    T (n / d) = ∑ k ∈ Icc 1 n, if d ∣ k then ψ ((n / k : ℕ) : ℝ) else 0 := by
  rw [T_eq_sum_psi, ← sum_filter]
  refine sum_bij (fun j _ ↦ d * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_Icc, mem_filter] at hj ⊢
    exact ⟨⟨Nat.mul_pos hd hj.1, by
      have := Nat.mul_le_mul_left d hj.2
      exact this.trans (Nat.mul_div_le n d)⟩, ⟨j, rfl⟩⟩
  · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hd h
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk
    obtain ⟨j, rfl⟩ := hk.2
    refine ⟨j, mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hd).mpr (by linarith [hk.1.2])⟩, rfl⟩
    by_contra hj
    simp [show j = 0 by omega] at hk
  · intro j _
    rw [Nat.div_div_eq_div_mul, mul_comm]

private lemma Delta_eq_sum (n : ℕ) :
    Delta n = ∑ k ∈ Icc 1 n, chebC k * ψ ((n / k : ℕ) : ℝ) := by
  unfold Delta chebC
  rw [T_eq_sum_psi n, T_div_eq_sum_dvd n 2 (by norm_num),
    T_div_eq_sum_dvd n 3 (by norm_num), T_div_eq_sum_dvd n 5 (by norm_num),
    T_div_eq_sum_dvd n 30 (by norm_num)]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

private lemma psi_sub_psi_div_six_le_Delta (n : ℕ) (hn : 6 ≤ n) :
    ψ n - ψ ((n / 6 : ℕ) : ℝ) ≤ Delta n := by
  rw [Delta_eq_sum, abel_sum chebC (fun k ↦ ψ ((n / k : ℕ) : ℝ)) n (by omega)]
  have hS : ∀ k, (∑ j ∈ Icc 1 k, chebC j) = chebS k := fun _ ↦ rfl
  simp_rw [hS]
  have hsplit : Ico 1 n = Ico 1 6 ∪ Ico 6 n := by
    ext k; simp only [mem_Ico, mem_union]; omega
  rw [hsplit, sum_union (by simp [disjoint_left]; omega)]
  have hhead : ∑ k ∈ Ico 1 6, chebS k * (ψ ((n / k : ℕ) : ℝ) - ψ ((n / (k + 1) : ℕ) : ℝ)) =
      ψ n - ψ ((n / 6 : ℕ) : ℝ) := by
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := chebS_small
    rw [show Ico 1 6 = {1, 2, 3, 4, 5} by decide]
    simp [h1, h2, h3, h4, h5]
  rw [hhead]
  have htail_nonneg : 0 ≤ ∑ k ∈ Ico 6 n,
      chebS k * (ψ ((n / k : ℕ) : ℝ) - ψ ((n / (k + 1) : ℕ) : ℝ)) := by
    refine sum_nonneg fun k hk ↦ mul_nonneg (chebS_bounds k).1 ?_
    have hk1 : 0 < k := by have := (mem_Ico.mp hk).1; omega
    have : n / (k + 1) ≤ n / k := Nat.div_le_div_left (by omega) hk1
    exact sub_nonneg.mpr (psi_mono (by exact_mod_cast this))
  have hlast_nonneg : 0 ≤ chebS n * ψ ((n / n : ℕ) : ℝ) :=
    mul_nonneg (chebS_bounds n).1 (psi_nonneg _)
  linarith

private lemma stirlF_comb {x : ℝ} (hx : 0 < x) :
    stirlF x - stirlF (x / 2) - stirlF (x / 3) - stirlF (x / 5) + stirlF (x / 30) = chebA * x := by
  unfold stirlF chebA
  rw [Real.log_div hx.ne' (by norm_num), Real.log_div hx.ne' (by norm_num),
    Real.log_div hx.ne' (by norm_num), Real.log_div hx.ne' (by norm_num)]
  ring

private lemma Delta_le {n : ℕ} (hn : 30 ≤ n) :
    Delta n ≤ chebA * n + 5 * log n + 2 := by
  have hx : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb1 := T_floor_bounds (x := (n : ℝ)) (d := 1) (by norm_num)
    (by exact_mod_cast (show 1 ≤ n by omega))
  have hb2 := T_floor_bounds (x := (n : ℝ)) (d := 2) (by norm_num)
    (by exact_mod_cast (show 2 ≤ n by omega))
  have hb3 := T_floor_bounds (x := (n : ℝ)) (d := 3) (by norm_num)
    (by exact_mod_cast (show 3 ≤ n by omega))
  have hb5 := T_floor_bounds (x := (n : ℝ)) (d := 5) (by norm_num)
    (by exact_mod_cast (show 5 ≤ n by omega))
  have hb30 := T_floor_bounds (x := (n : ℝ)) (d := 30) (by norm_num)
    (by exact_mod_cast hn)
  have hfl : ∀ d : ℕ, ⌊(n : ℝ) / d⌋₊ = n / d := fun d ↦ by
    simp [Nat.floor_div_natCast]
  rw [hfl 1, Nat.div_one, Nat.cast_one, div_one] at hb1
  rw [hfl 2, Nat.cast_ofNat] at hb2
  rw [hfl 3, Nat.cast_ofNat] at hb3
  rw [hfl 5, Nat.cast_ofNat] at hb5
  rw [hfl 30, Nat.cast_ofNat] at hb30
  have hcomb := stirlF_comb hx
  unfold Delta
  linarith

/-! ### 4. `lcmUpto`, `log (lcmUpto b) = ψ b`, and `ψ n ≤ 1.3 * n` -/

private def lcmUpto (b : ℕ) : ℕ := (Icc 1 b).lcm id

private lemma lcmUpto_ne_zero (b : ℕ) : lcmUpto b ≠ 0 := by
  unfold lcmUpto
  intro h
  have h0 : ∃ m ∈ Icc 1 b, id m = 0 := by
    rw [Finset.lcm_eq_zero_iff] at h
    exact h
  obtain ⟨m, hm, hm0⟩ := h0
  simp only [id, mem_Icc] at hm hm0
  omega

private lemma lcmUpto_pos (b : ℕ) : 0 < lcmUpto b := Nat.pos_of_ne_zero (lcmUpto_ne_zero b)

private lemma lcmUpto_succ (b : ℕ) : lcmUpto (b + 1) = Nat.lcm (lcmUpto b) (b + 1) := by
  unfold lcmUpto
  rw [show Icc 1 (b + 1) = insert (b + 1) (Icc 1 b) by
    ext x; simp only [mem_Icc, mem_insert]; omega,
    Finset.lcm_insert]
  exact Nat.lcm_comm _ _

private lemma padicValNat_lcm {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (Nat.lcm a b) = max (padicValNat p a) (padicValNat p b) := by
  have : Fact p.Prime := ⟨hp⟩
  have hlcm : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hdvd : p ^ padicValNat p (Nat.lcm a b) ∣ Nat.lcm a b := pow_padicValNat_dvd
    have : ∀ k, p ^ k ∣ Nat.lcm a b → p ^ k ∣ a ∨ p ^ k ∣ b := by
      intro k hk
      by_contra hnot
      push Not at hnot
      have hna : padicValNat p a < k := by
        by_contra h; push Not at h
        exact hnot.1 ((pow_dvd_pow p h).trans pow_padicValNat_dvd)
      have hnb : padicValNat p b < k := by
        by_contra h; push Not at h
        exact hnot.2 ((pow_dvd_pow p h).trans pow_padicValNat_dvd)
      have hmul : padicValNat p (Nat.gcd a b) + padicValNat p (Nat.lcm a b) =
          padicValNat p a + padicValNat p b := by
        rw [← padicValNat.mul (Nat.gcd_ne_zero_left ha) hlcm, Nat.gcd_mul_lcm,
          padicValNat.mul ha hb]
      have hgcd : padicValNat p (Nat.gcd a b) = min (padicValNat p a) (padicValNat p b) := by
        apply le_antisymm
        · exact le_min
            ((padicValNat_dvd_iff_le ha).mp (pow_padicValNat_dvd.trans (Nat.gcd_dvd_left a b)))
            ((padicValNat_dvd_iff_le hb).mp (pow_padicValNat_dvd.trans (Nat.gcd_dvd_right a b)))
        · exact (padicValNat_dvd_iff_le (Nat.gcd_ne_zero_left ha)).mp
            (Nat.dvd_gcd
              ((pow_dvd_pow p (min_le_left _ _)).trans pow_padicValNat_dvd)
              ((pow_dvd_pow p (min_le_right _ _)).trans pow_padicValNat_dvd))
      have hk_le : k ≤ padicValNat p (Nat.lcm a b) := (padicValNat_dvd_iff_le hlcm).mp hk
      omega
    rcases this _ hdvd with h1 | h2
    · have := (padicValNat_dvd_iff_le ha).mp h1; omega
    · have := (padicValNat_dvd_iff_le hb).mp h2; omega
  · refine max_le ?_ ?_
    · exact (padicValNat_dvd_iff_le hlcm).mp (pow_padicValNat_dvd.trans (Nat.dvd_lcm_left a b))
    · exact (padicValNat_dvd_iff_le hlcm).mp (pow_padicValNat_dvd.trans (Nat.dvd_lcm_right a b))

private lemma padicValNat_lcmUpto {p b : ℕ} (hp : p.Prime) :
    padicValNat p (lcmUpto b) = Nat.log p b := by
  have : Fact p.Prime := ⟨hp⟩
  induction b with
  | zero => simp [lcmUpto]
  | succ m ih =>
    rw [lcmUpto_succ, padicValNat_lcm hp (lcmUpto_ne_zero m) (by omega), ih]
    apply le_antisymm
    · refine max_le (Nat.log_mono_right (by omega)) ?_
      have hdvd : p ^ padicValNat p (m + 1) ∣ m + 1 := pow_padicValNat_dvd
      have hle : p ^ padicValNat p (m + 1) ≤ m + 1 := Nat.le_of_dvd (by omega) hdvd
      exact Nat.le_log_of_pow_le hp.one_lt hle
    · by_cases h : p ^ Nat.log p (m + 1) = m + 1
      · refine le_trans ?_ (le_max_right _ _)
        exact (padicValNat_dvd_iff_le (by omega)).mp (by rw [h])
      · refine le_trans ?_ (le_max_left _ _)
        have hle : p ^ Nat.log p (m + 1) ≤ m := by
          have := Nat.pow_log_le_self p (by omega : m + 1 ≠ 0)
          omega
        exact Nat.le_log_of_pow_le hp.one_lt hle

private lemma psi_eq_log_lcmUpto (b : ℕ) : ψ (b : ℝ) = log (lcmUpto b : ℝ) := by
  rw [psi_eq_sum_Icc, Nat.floor_natCast]
  have hfac : lcmUpto b = ∏ p ∈ (lcmUpto b).primeFactors, p ^ padicValNat p (lcmUpto b) := by
    have h := Nat.prod_factorization_pow_eq_self (lcmUpto_ne_zero b)
    rw [Finsupp.prod] at h
    rw [Nat.support_factorization] at h
    conv_lhs => rw [← h]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)]
  have hpf : (lcmUpto b).primeFactors = (Icc 1 b).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      have hpos : 1 ≤ padicValNat p (lcmUpto b) := by
        have : Fact p.Prime := ⟨hp⟩
        exact (padicValNat_dvd_iff_le (lcmUpto_ne_zero b)).mp (by simpa using hdvd)
      rw [padicValNat_lcmUpto hp] at hpos
      have hb_ne : b ≠ 0 := by
        intro hb0; subst hb0
        have : Nat.log p 0 = 0 := by simp
        omega
      have hple : p ≤ b := by
        have := Nat.pow_log_le_self p hb_ne
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ Nat.log p b := Nat.pow_le_pow_right hp.pos hpos
          _ ≤ b := this
      exact ⟨⟨hp.one_le, hple⟩, hp⟩
    · rintro ⟨⟨_, hpb⟩, hp⟩
      refine ⟨hp, ?_, lcmUpto_ne_zero b⟩
      have hmem : p ∈ Icc 1 b := mem_Icc.mpr ⟨hp.one_le, hpb⟩
      exact Finset.dvd_lcm hmem
  have hlog_lcm : log (lcmUpto b : ℝ) =
      ∑ p ∈ (Icc 1 b).filter Nat.Prime, (Nat.log p b : ℝ) * log (p : ℝ) := by
    conv_lhs => rw [hfac]
    rw [hpf, Nat.cast_prod, Real.log_prod]
    · refine sum_congr rfl fun p hp ↦ ?_
      have hpr : p.Prime := (mem_filter.mp hp).2
      rw [Nat.cast_pow, Real.log_pow, padicValNat_lcmUpto hpr]
    · intro p hp
      have hpr : p.Prime := (mem_filter.mp hp).2
      exact_mod_cast pow_ne_zero _ hpr.ne_zero
  rw [hlog_lcm]
  have hpsi_rewrite : ∑ m ∈ Icc 0 b, Λ m =
      ∑ p ∈ (Icc 1 b).filter Nat.Prime, ∑ k ∈ Icc 1 (Nat.log p b), log (p : ℝ) := by
    rw [← Finset.sum_erase_add _ _ (by simp : 0 ∈ Icc 0 b),
      ArithmeticFunction.map_zero, add_zero]
    have hI : (Icc 0 b).erase 0 = Icc 1 b := by
      ext m; simp only [mem_erase, mem_Icc]; omega
    rw [hI]
    symm
    calc ∑ p ∈ (Icc 1 b).filter Nat.Prime, ∑ k ∈ Icc 1 (Nat.log p b), log (p : ℝ)
        = ∑ x ∈ ((Icc 1 b).filter Nat.Prime).sigma (fun p ↦ Icc 1 (Nat.log p b)),
            log (x.1 : ℝ) := (Finset.sum_sigma ((Icc 1 b).filter Nat.Prime)
              (fun p ↦ Icc 1 (Nat.log p b)) (fun x ↦ log (x.1 : ℝ))).symm
      _ = ∑ m ∈ (Icc 1 b).filter IsPrimePow, log (m.minFac : ℝ) := by
          refine sum_bij (fun x _ ↦ x.1 ^ x.2) ?_ ?_ ?_ ?_
          · intro ⟨p, k⟩ hx
            simp only [mem_sigma, mem_filter, mem_Icc] at hx ⊢
            have hp : p.Prime := hx.1.2
            have hb_ne : b ≠ 0 := by have := hx.1.1.2; have := hp.one_lt; omega
            have hle : p ^ k ≤ b := (Nat.pow_le_pow_right hp.pos hx.2.2).trans
              (Nat.pow_log_le_self p hb_ne)
            exact ⟨⟨Nat.one_le_pow k p hp.pos, hle⟩, hp.isPrimePow.pow (by omega)⟩
          · intro ⟨p₁, k₁⟩ hx₁ ⟨p₂, k₂⟩ hx₂ h
            simp only [mem_sigma, mem_filter, mem_Icc] at hx₁ hx₂
            dsimp only at h
            have hp1 : p₁.Prime := hx₁.1.2
            have hp2 : p₂.Prime := hx₂.1.2
            have hpeq : p₁ = p₂ := by
              have h1 : p₁ ∣ p₂ ^ k₂ := by rw [← h]; exact dvd_pow_self p₁ (by omega)
              have h2 : p₁ ∣ p₂ := hp1.dvd_of_dvd_pow h1
              exact (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp h2
            subst hpeq
            have hkeq : k₁ = k₂ := Nat.pow_right_injective hp1.one_lt h
            exact Sigma.ext rfl (heq_of_eq hkeq)
          · intro m hm
            simp only [mem_filter, mem_Icc] at hm
            rw [isPrimePow_def] at hm
            obtain ⟨p, k, hp_ir, hk, rfl⟩ := hm.2
            have hp : p.Prime := Nat.prime_iff.mpr hp_ir
            have hpb : p ≤ b := (Nat.le_self_pow hk.ne' p).trans hm.1.2
            have hkl : k ≤ Nat.log p b := Nat.le_log_of_pow_le hp.one_lt hm.1.2
            exact ⟨⟨p, k⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, hpb⟩, hp⟩,
              mem_Icc.mpr ⟨hk, hkl⟩⟩, rfl⟩
          · intro ⟨p, k⟩ hx
            simp only [mem_sigma, mem_filter, mem_Icc] at hx
            dsimp only
            rw [Nat.Prime.pow_minFac hx.1.2 (by omega)]
      _ = ∑ m ∈ Icc 1 b, Λ m := by
          rw [sum_filter]
          refine sum_congr rfl fun m _ ↦ ?_
          by_cases hm : IsPrimePow m
          · rw [if_pos hm, vonMangoldt_apply, if_pos hm]
          · rw [if_neg hm, vonMangoldt_eq_zero_iff.mpr hm]
  rw [hpsi_rewrite]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_const, Nat.card_Icc, show Nat.log p b + 1 - 1 = Nat.log p b by omega, nsmul_eq_mul]

private def checkLcm (acc : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | n, k + 1 =>
    let acc' := Nat.lcm acc n
    decide (acc' ≤ 3 ^ n) && checkLcm acc' (n + 1) k

private lemma checkLcm_sound {acc n k : ℕ} (hacc : acc = lcmUpto (n - 1))
    (hn : 1 ≤ n) (h : checkLcm acc n k = true) :
    ∀ m, n ≤ m → m < n + k → lcmUpto m ≤ 3 ^ m := by
  induction k generalizing acc n with
  | zero => intro m h1 h2; omega
  | succ k ih =>
    simp only [checkLcm, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : Nat.lcm acc n = lcmUpto n := by
      rw [hacc]
      have : n = (n - 1) + 1 := by omega
      conv_rhs => rw [this, lcmUpto_succ]
      rw [← this]
    intro m h1 h2
    by_cases hm : m = n
    · subst hm; rw [← heq]; exact h.1
    · exact ih (acc := Nat.lcm acc n) (n := n + 1)
        (by simpa using heq) (by omega) h.2 m (by omega) (by omega)

private lemma lcmUpto_le_three_pow_small {n : ℕ} (hn : n < 190) : lcmUpto n ≤ 3 ^ n := by
  rcases n with _ | m
  · simp [lcmUpto]
  · have hcheck : checkLcm 1 1 189 = true := by decide
    have h1 : (1 : ℕ) = lcmUpto (1 - 1) := by simp [lcmUpto]
    exact checkLcm_sound h1 le_rfl hcheck (m + 1) (by omega) (by omega)

private lemma psi_le_linear (n : ℕ) : ψ (n : ℝ) ≤ 1.3 * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 190
    · rw [psi_eq_log_lcmUpto]
      have hle : (lcmUpto n : ℝ) ≤ (3 : ℝ) ^ n := by
        exact_mod_cast lcmUpto_le_three_pow_small h
      have hlog : log (lcmUpto n : ℝ) ≤ (n : ℝ) * log 3 := by
        calc log (lcmUpto n : ℝ) ≤ log ((3 : ℝ) ^ n) :=
              Real.log_le_log (by exact_mod_cast lcmUpto_pos n) hle
          _ = (n : ℝ) * log 3 := Real.log_pow 3 n
      have hn0 : (0 : ℝ) ≤ n := by positivity
      nlinarith [log_three_bounds.2]
    · have hn : 190 ≤ n := by omega
      have hstep := psi_sub_psi_div_six_le_Delta n (by omega)
      have hdel := Delta_le (show 30 ≤ n by omega)
      have hih := ih (n / 6) (Nat.div_lt_self (by omega) (by norm_num))
      have hdiv : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
        exact_mod_cast Nat.div_mul_le_self n 6
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hn_ge : (190 : ℝ) ≤ n := by exact_mod_cast hn
      have hlog190 : log (190 : ℝ) ≤ 5.261 := by
        have hle : log (190 : ℝ) ≤ log (192 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
        have h192 : log (192 : ℝ) = 6 * log 2 + log 3 := by
          rw [show (192 : ℝ) = 2 ^ 6 * 3 by norm_num,
            Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow]
          ring
        linarith [log_two_bounds.2, log_three_bounds.2]
      have hlogn : log (n : ℝ) ≤ (n : ℝ) / 190 - 1 + 5.261 := by
        linarith [log_le_linear hn_pos (by norm_num : (0 : ℝ) < 190)]
      have hA := chebA_le
      nlinarith

/-! ### 5. Erdős divisibility bound: `d.choose L ≤ lcmUpto b` -/

private lemma card_other_multiples_le {c d z₀ m : ℕ} (hm : 0 < m)
    (hz₀ : z₀ ∈ Icc c d) (hdiv : m ∣ z₀) :
    (((Icc c d).erase z₀).filter (fun z ↦ m ∣ z)).card ≤ (d - c) / m := by
  have hz_mem := mem_Icc.mp hz₀
  set S := ((Icc c d).erase z₀).filter (fun z ↦ m ∣ z)
  have hsub : S ⊆ (S.filter (fun z ↦ z < z₀)) ∪ (S.filter (fun z ↦ z₀ < z)) := by
    intro z hz
    have hne : z ≠ z₀ := (mem_erase.mp (mem_filter.mp hz).1).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mem_union_left _ (mem_filter.mpr ⟨hz, hlt⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz, hgt⟩)
  have hleft : (S.filter (fun z ↦ z < z₀)).card ≤ (z₀ - c) / m := by
    have hinj : (S.filter (fun z ↦ z < z₀)).card ≤ (Icc 1 ((z₀ - c) / m)).card := by
      refine Finset.card_le_card_of_injOn (fun z ↦ (z₀ - z) / m) ?_ ?_
      · intro z hz
        simp only [S, mem_coe, mem_filter, mem_erase, mem_Icc] at hz ⊢
        have hd : m ∣ z₀ - z := Nat.dvd_sub hdiv hz.1.2
        have hpos : 0 < (z₀ - z) / m := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hm
        have hle : (z₀ - z) / m ≤ (z₀ - c) / m := Nat.div_le_div_right (by omega)
        exact ⟨hpos, hle⟩
      · intro z₁ hz₁ z₂ hz₂ heq
        simp only [S, mem_coe, mem_filter, mem_erase, mem_Icc] at hz₁ hz₂
        dsimp only at heq
        have h1 : m * ((z₀ - z₁) / m) = z₀ - z₁ :=
          Nat.mul_div_cancel' (Nat.dvd_sub hdiv hz₁.1.2)
        have h2 : m * ((z₀ - z₂) / m) = z₀ - z₂ :=
          Nat.mul_div_cancel' (Nat.dvd_sub hdiv hz₂.1.2)
        have : z₀ - z₁ = z₀ - z₂ := by rw [← h1, heq, h2]
        omega
    simpa [Nat.card_Icc] using hinj
  have hright : (S.filter (fun z ↦ z₀ < z)).card ≤ (d - z₀) / m := by
    have hinj : (S.filter (fun z ↦ z₀ < z)).card ≤ (Icc 1 ((d - z₀) / m)).card := by
      refine Finset.card_le_card_of_injOn (fun z ↦ (z - z₀) / m) ?_ ?_
      · intro z hz
        simp only [S, mem_coe, mem_filter, mem_erase, mem_Icc] at hz ⊢
        have hd : m ∣ z - z₀ := Nat.dvd_sub hz.1.2 hdiv
        have hpos : 0 < (z - z₀) / m := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hm
        have hle : (z - z₀) / m ≤ (d - z₀) / m := Nat.div_le_div_right (by omega)
        exact ⟨hpos, hle⟩
      · intro z₁ hz₁ z₂ hz₂ heq
        simp only [S, mem_coe, mem_filter, mem_erase, mem_Icc] at hz₁ hz₂
        dsimp only at heq
        have h1 : m * ((z₁ - z₀) / m) = z₁ - z₀ :=
          Nat.mul_div_cancel' (Nat.dvd_sub hz₁.1.2 hdiv)
        have h2 : m * ((z₂ - z₀) / m) = z₂ - z₀ :=
          Nat.mul_div_cancel' (Nat.dvd_sub hz₂.1.2 hdiv)
        have : z₁ - z₀ = z₂ - z₀ := by rw [← h1, heq, h2]
        omega
    simpa [Nat.card_Icc] using hinj
  have hadd : (z₀ - c) / m + (d - z₀) / m ≤ (d - c) / m := by
    calc (z₀ - c) / m + (d - z₀) / m
        ≤ ((z₀ - c) + (d - z₀)) / m := Nat.div_add_div_le_add_div
      _ = (d - c) / m := by rw [show (z₀ - c) + (d - z₀) = d - c by omega]
  calc S.card
      ≤ ((S.filter (fun z ↦ z < z₀)) ∪ (S.filter (fun z ↦ z₀ < z))).card := card_le_card hsub
    _ ≤ (S.filter (fun z ↦ z < z₀)).card + (S.filter (fun z ↦ z₀ < z)).card := card_union_le _ _
    _ ≤ (z₀ - c) / m + (d - z₀) / m := Nat.add_le_add hleft hright
    _ ≤ (d - c) / m := hadd

private lemma padicValNat_eq_card_dvd {p z K : ℕ} (hp : p.Prime) (hz : z ≠ 0)
    (hK : padicValNat p z ≤ K) :
    padicValNat p z = ((Icc 1 K).filter (fun k ↦ p ^ k ∣ z)).card := by
  have : Fact p.Prime := ⟨hp⟩
  have heq : (Icc 1 K).filter (fun k ↦ p ^ k ∣ z) = Icc 1 (padicValNat p z) := by
    ext k
    simp only [mem_filter, mem_Icc, padicValNat_dvd_iff_le hz]
    omega
  rw [heq, Nat.card_Icc]
  omega

private lemma choose_mul_factorial_eq_prod_Icc {c d : ℕ} (hcd : c ≤ d) :
    d.choose (d - c + 1) * (d - c + 1).factorial = ∏ z ∈ Icc c d, z := by
  set L := d - c + 1
  have h1 : d.choose L * L.factorial = d.descFactorial L := by
    rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  rw [h1]
  have h2 : d.descFactorial L = ∏ i ∈ range L, (d - i) := Nat.descFactorial_eq_prod_range d L
  rw [h2]
  refine Finset.prod_bij (fun i _ ↦ d - i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_range, mem_Icc] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_range] at hi₁ hi₂; omega
  · intro z hz; simp only [mem_Icc] at hz; exact ⟨d - z, mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

private lemma padicValNat_choose_le_of_smooth {b c d p : ℕ}
    (hc : 0 < c) (hcd : c ≤ d) (hp : p.Prime)
    (smooth : ∀ z ∈ Icc c d, p ^ padicValNat p z ≤ b) :
    padicValNat p (d.choose (d - c + 1)) ≤ padicValNat p (lcmUpto b) := by
  have : Fact p.Prime := ⟨hp⟩
  set L := d - c + 1
  have hL : L ≤ d := by omega
  have hch_ne : d.choose L ≠ 0 := (Nat.choose_pos hL).ne'
  have hfac_ne : L.factorial ≠ 0 := Nat.factorial_ne_zero L
  have hprod_eq := choose_mul_factorial_eq_prod_Icc hcd
  have hne : (Icc c d).Nonempty := ⟨c, mem_Icc.mpr ⟨le_rfl, hcd⟩⟩
  obtain ⟨z₀, hz₀, hmax⟩ := Finset.exists_max_image (Icc c d) (fun z ↦ padicValNat p z) hne
  set K := padicValNat p z₀
  have hpadic_prod : ∀ s : Finset ℕ, (∀ z ∈ s, z ≠ 0) →
      padicValNat p (∏ z ∈ s, z) = ∑ z ∈ s, padicValNat p z := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons,
        padicValNat.mul (hs a (by simp))
          (Finset.prod_ne_zero_iff.mpr fun z hz ↦ hs z (by simp [hz])),
        ih (fun z hz ↦ hs z (by simp [hz]))]
  have hsum_val : padicValNat p (d.choose L) + padicValNat p L.factorial =
      ∑ z ∈ Icc c d, padicValNat p z := by
    rw [← padicValNat.mul hch_ne hfac_ne, hprod_eq, hpadic_prod]
    intro z hz
    have := (mem_Icc.mp hz).1
    omega
  have hrest_le : ∑ z ∈ (Icc c d).erase z₀, padicValNat p z ≤ padicValNat p L.factorial := by
    calc ∑ z ∈ (Icc c d).erase z₀, padicValNat p z
        = ∑ z ∈ (Icc c d).erase z₀, ((Icc 1 K).filter (fun k ↦ p ^ k ∣ z)).card := by
            refine sum_congr rfl fun z hz ↦ ?_
            have hz' := mem_Icc.mp (mem_erase.mp hz).2
            exact padicValNat_eq_card_dvd hp (by omega) (hmax z (mem_erase.mp hz).2)
      _ = ∑ z ∈ (Icc c d).erase z₀, ∑ k ∈ Icc 1 K, if p ^ k ∣ z then 1 else 0 := by
            refine sum_congr rfl fun z _ ↦ by rw [card_filter]
      _ = ∑ k ∈ Icc 1 K, ∑ z ∈ (Icc c d).erase z₀, if p ^ k ∣ z then 1 else 0 := sum_comm
      _ = ∑ k ∈ Icc 1 K, (((Icc c d).erase z₀).filter (fun z ↦ p ^ k ∣ z)).card := by
            refine sum_congr rfl fun k _ ↦ by rw [card_filter]
      _ ≤ ∑ k ∈ Icc 1 K, L / p ^ k := by
            refine sum_le_sum fun k hk ↦ ?_
            have hpk_dvd : p ^ k ∣ z₀ :=
              (padicValNat_dvd_iff_le (by have := (mem_Icc.mp hz₀).1; omega)).mpr (mem_Icc.mp hk).2
            have h1 := card_other_multiples_le (pow_pos hp.pos k) hz₀ hpk_dvd
            exact h1.trans (Nat.div_le_div_right (by omega))
      _ ≤ ∑ k ∈ Icc 1 (max K (Nat.log p L)), L / p ^ k := by
            refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (le_max_left _ _))
              (fun _ _ _ ↦ Nat.zero_le _)
      _ = ∑ k ∈ Ico 1 (Nat.log p L + 1), L / p ^ k := by
            symm
            refine sum_subset ?_ ?_
            · intro k hk; simp only [mem_Ico, mem_Icc] at hk ⊢; omega
            · intro k hk hnot
              simp only [mem_Ico, mem_Icc] at hk hnot
              have hgt : Nat.log p L < k := by omega
              exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hp.one_lt hgt)
      _ = padicValNat p L.factorial := by
            rw [padicValNat_factorial (b := Nat.log p L + 1) (by omega)]
  have hsplit : ∑ z ∈ Icc c d, padicValNat p z =
      K + ∑ z ∈ (Icc c d).erase z₀, padicValNat p z := by
    rw [← Finset.add_sum_erase _ _ hz₀]
  have hK_le : K ≤ padicValNat p (lcmUpto b) := by
    rw [padicValNat_lcmUpto hp]
    exact Nat.le_log_of_pow_le hp.one_lt (smooth z₀ hz₀)
  omega

private lemma choose_le_lcmUpto_of_smooth {b c d : ℕ}
    (hc : 0 < c) (hcd : c ≤ d)
    (smooth : ∀ z ∈ Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) :
    d.choose (d - c + 1) ≤ lcmUpto b := by
  have hdvd : d.choose (d - c + 1) ∣ lcmUpto b := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    have : Fact p.Prime := ⟨hp⟩
    have hch_ne : d.choose (d - c + 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hk_le : k ≤ padicValNat p (d.choose (d - c + 1)) :=
      (padicValNat_dvd_iff_le hch_ne).mp hpk
    have hv_le := padicValNat_choose_le_of_smooth hc hcd hp (fun z hz ↦ smooth z hz p hp)
    exact (padicValNat_dvd_iff_le (lcmUpto_ne_zero b)).mpr (hk_le.trans hv_le)
  exact Nat.le_of_dvd (lcmUpto_pos b) hdvd

/-! ### 6. Stirling lower bound on `log (d.choose L)` -/

private lemma choose_add_mono_left {a b k : ℕ} (hab : a ≤ b) :
    (a + k).choose k ≤ (b + k).choose k :=
  Nat.choose_le_choose k (by omega)

private lemma choose_add_mono_right {a k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (a + k₁).choose k₁ ≤ (a + k₂).choose k₂ := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    rw [show a + (m + 1) = (a + m) + 1 by omega, Nat.choose_succ_succ]
    exact Nat.le_add_right _ _

private lemma log_choose_lower {b c d : ℕ}
    (hb : 50 ≤ b) (hbc : 2 * b < c) (hcd : c ≤ d)
    (hshort : d - c < b) (hlong : 2 * b ≤ 3 * (d - c)) :
    1.3 * (b : ℝ) < log (d.choose (d - c + 1) : ℝ) := by
  set L := d - c + 1
  have hL_le_b : L ≤ b := by omega
  have hL_pos : 1 ≤ L := by omega
  have h2b_pos : 1 ≤ 2 * b := by omega
  -- Reduce d.choose L ≥ (2b + L).choose L
  have hch_ge : (2 * b + L).choose L ≤ d.choose L := by
    have hd_eq : d = (c - 1) + L := by omega
    rw [hd_eq]
    exact choose_add_mono_left (by omega)
  have hlog_ge : log ((2 * b + L).choose L : ℝ) ≤ log (d.choose L : ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.choose_pos (by omega)) (by exact_mod_cast hch_ge)
  -- Express log ((2b + L).choose L) via T
  have hch_fac : ((2 * b + L).choose L : ℝ) * (L.factorial : ℝ) * ((2 * b).factorial : ℝ) =
      ((2 * b + L).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show L ≤ 2 * b + L by omega)
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hlog_ch : log ((2 * b + L).choose L : ℝ) = T (2 * b + L) - T L - T (2 * b) := by
    rw [T_eq_log_factorial, T_eq_log_factorial, T_eq_log_factorial]
    have h1 : log (((2 * b + L).choose L : ℝ) * (L.factorial : ℝ) * ((2 * b).factorial : ℝ)) =
        log ((2 * b + L).factorial : ℝ) := congrArg log hch_fac
    have hc1 : (0 : ℝ) < ((2 * b + L).choose L : ℝ) := by
      exact_mod_cast Nat.choose_pos (show L ≤ 2 * b + L by omega)
    have hc2 : (0 : ℝ) < (L.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos L
    have hc3 : (0 : ℝ) < ((2 * b).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * b)
    rw [Real.log_mul (mul_ne_zero hc1.ne' hc2.ne') hc3.ne',
      Real.log_mul hc1.ne' hc2.ne'] at h1
    linarith
  -- Apply Stirling bounds
  have hS1 := stirlF_le_T (show 1 ≤ 2 * b + L by omega)
  have hS2 := T_le_stirlF hL_pos
  have hS3 := T_le_stirlF h2b_pos
  -- Real monotonicity: g(L) ≥ g(2b/3 + 1) ≥ g(2b/3) + log 3
  set br : ℝ := (b : ℝ)
  set x₀ : ℝ := 2 * br / 3
  set x₁ : ℝ := 2 * br / 3 + 1
  have hb_ge : (50 : ℝ) ≤ br := Nat.cast_le.mpr hb |>.trans_eq' (by norm_num)
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₁_pos : 0 < x₁ := by positivity
  have hx₁_le_L : x₁ ≤ (L : ℝ) := by
    have : 2 * br ≤ 3 * ((d - c : ℕ) : ℝ) := by
      show 2 * (b : ℝ) ≤ 3 * ((d - c : ℕ) : ℝ)
      exact_mod_cast hlong
    have hLcast : (L : ℝ) = ((d - c : ℕ) : ℝ) + 1 := by exact_mod_cast rfl
    show 2 * br / 3 + 1 ≤ (L : ℝ)
    linarith
  have hL_le_br : (L : ℝ) ≤ br := Nat.cast_le.mpr hL_le_b
  -- Step 1: g(x₁) ≤ g(L)
  have hstep1 : stirlF (2 * br + x₁) - stirlF x₁ ≤ stirlF (2 * br + L) - stirlF L := by
    have hA := stirlF_sub_ge (a := 2 * br + x₁) (b := 2 * br + L) (by linarith) (by linarith)
    have hB := stirlF_sub_le (a := x₁) (b := L) hx₁_pos hx₁_le_L
    have hlog_le : log (L : ℝ) ≤ log (2 * br + x₁) :=
      Real.log_le_log (by linarith) (by linarith)
    nlinarith
  -- Step 2: g(x₀) + log 3 ≤ g(x₁)
  have hstep2 : stirlF (2 * br + x₀) - stirlF x₀ + log 3 ≤ stirlF (2 * br + x₁) - stirlF x₁ := by
    have hA := stirlF_sub_ge (a := 2 * br + x₀) (b := 2 * br + x₁) (by linarith) (by linarith)
    have hB := stirlF_sub_le (a := x₀) (b := x₁) hx₀_pos (by linarith)
    have hratio : 3 * x₁ ≤ 2 * br + x₀ := by
      show 3 * (2 * br / 3 + 1) ≤ 2 * br + 2 * br / 3
      linarith
    have hlog_gap : log 3 ≤ log (2 * br + x₀) - log x₁ := by
      rw [← Real.log_div (by linarith) hx₁_pos.ne']
      exact Real.log_le_log (by norm_num) ((le_div_iff₀ hx₁_pos).mpr hratio)
    have hx_diff : x₁ - x₀ = 1 := by show (2 * br / 3 + 1) - 2 * br / 3 = 1; ring
    linarith
  -- Step 3: Exact value of g(x₀) - stirlF(2 * br)
  have hval : stirlF (2 * br + x₀) - stirlF x₀ - stirlF (2 * br) =
      br * ((16 / 3 : ℝ) * log 2 - 2 * log 3) := by
    unfold stirlF
    have h2bx0 : 2 * br + x₀ = 8 * br / 3 := by show 2 * br + 2 * br / 3 = 8 * br / 3; ring
    rw [h2bx0]
    have hx₀_def : x₀ = 2 * br / 3 := rfl
    rw [hx₀_def]
    rw [Real.log_div (by linarith) (by norm_num),
      Real.log_mul (by norm_num) (by linarith),
      Real.log_div (by linarith) (by norm_num),
      Real.log_mul (by norm_num) (by linarith)]
    have hlog8 : log (8 : ℝ) = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
    rw [hlog8]
    ring
  -- Step 4: Numeric bounds
  have h2b := log_two_bounds
  have h3b := log_three_bounds
  have h5b := log_five_bounds
  have hconst : (1.494 : ℝ) ≤ (16 / 3 : ℝ) * log 2 - 2 * log 3 := by linarith
  have hlogL : log (L : ℝ) ≤ log br := Real.log_le_log (by exact_mod_cast hL_pos) hL_le_br
  have hlog2b : log (2 * br) = log 2 + log br := Real.log_mul (by norm_num) (by linarith)
  have hlog50 : log (50 : ℝ) ≤ 3.9155 := by
    rw [show (50 : ℝ) = 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    linarith
  have hlogb : log br ≤ br / 50 - 1 + 3.9155 := by
    linarith [log_le_linear (by linarith : 0 < br) (by norm_num : (0 : ℝ) < 50)]
  push_cast at hS1 hS2 hS3
  nlinarith

/-! ### 7. Extension to  < c ≤ 2 * b ≤ d -/

private lemma psi_le_tight {n : ℕ} (hn : 700 ≤ n) : ψ (n : ℝ) ≤ 1.2 * n := by
  have hstep := psi_sub_psi_div_six_le_Delta n (by omega)
  have hdel := Delta_le (show 30 ≤ n by omega)
  have hih := psi_le_linear (n / 6)
  have hdiv : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
    exact_mod_cast Nat.div_mul_le_self n 6
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_ge : (700 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog700 : log (700 : ℝ) ≤ 6.585 := by
    have hle : log (700 : ℝ) ≤ log (720 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
    have h720 : log (720 : ℝ) = 4 * log 2 + 2 * log 3 + log 5 := by
      rw [show (720 : ℝ) = 2 ^ 4 * 3 ^ 2 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
      ring
    linarith [log_two_bounds.2, log_three_bounds.2, log_five_bounds.2]
  have hlogn : log (n : ℝ) ≤ (n : ℝ) / 700 - 1 + 6.585 := by
    linarith [log_le_linear hn_pos (by norm_num : (0 : ℝ) < 700)]
  have hA := chebA_le
  nlinarith

private lemma log_choose_lower_2b {b c d : ℕ}
    (hb : 700 ≤ b) (hbd : 2 * b ≤ d) (hcd : c ≤ d)
    (hshort : d - c < b) (hlong : 2 * b < 3 * (d - c)) :
    1.2 * (b : ℝ) < log (d.choose (d - c + 1) : ℝ) := by
  set L := d - c + 1
  have hL_le_b : L ≤ b := by omega
  have hL_pos : 1 ≤ L := by omega
  have hsub_pos : 1 ≤ 2 * b - L := by omega
  have hch_ge : (2 * b).choose L ≤ d.choose L :=
    Nat.choose_le_choose L hbd
  have hlog_ge : log ((2 * b).choose L : ℝ) ≤ log (d.choose L : ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.choose_pos (by omega)) (by exact_mod_cast hch_ge)
  have hch_fac : ((2 * b).choose L : ℝ) * (L.factorial : ℝ) * ((2 * b - L).factorial : ℝ) =
      ((2 * b).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show L ≤ 2 * b by omega)
  have hlog_ch : log ((2 * b).choose L : ℝ) = T (2 * b) - T L - T (2 * b - L) := by
    rw [T_eq_log_factorial, T_eq_log_factorial, T_eq_log_factorial]
    have h1 : log (((2 * b).choose L : ℝ) * (L.factorial : ℝ) * ((2 * b - L).factorial : ℝ)) =
        log ((2 * b).factorial : ℝ) := congrArg log hch_fac
    have hc1 : (0 : ℝ) < ((2 * b).choose L : ℝ) := by
      exact_mod_cast Nat.choose_pos (show L ≤ 2 * b by omega)
    have hc2 : (0 : ℝ) < (L.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos L
    have hc3 : (0 : ℝ) < ((2 * b - L).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * b - L)
    rw [Real.log_mul (mul_ne_zero hc1.ne' hc2.ne') hc3.ne',
      Real.log_mul hc1.ne' hc2.ne'] at h1
    linarith
  have hS1 := stirlF_le_T (show 1 ≤ 2 * b by omega)
  have hS2 := T_le_stirlF hL_pos
  have hS3 := T_le_stirlF hsub_pos
  set br : ℝ := (b : ℝ)
  set x₀ : ℝ := 2 * br / 3
  have hb_ge : (700 : ℝ) ≤ br := by show (700 : ℝ) ≤ (b : ℝ); exact_mod_cast hb
  have hx₀_pos : 0 < x₀ := by positivity
  have hL_ge_x₀ : x₀ ≤ (L : ℝ) := by
    have : 2 * br < 3 * ((d - c : ℕ) : ℝ) := by show 2 * (b : ℝ) < 3 * ((d - c : ℕ) : ℝ); exact_mod_cast hlong
    have hLcast : (L : ℝ) = ((d - c : ℕ) : ℝ) + 1 := by exact_mod_cast rfl
    show 2 * br / 3 ≤ (L : ℝ)
    linarith
  have hL_le_br : (L : ℝ) ≤ br := Nat.cast_le.mpr hL_le_b
  have hsub_cast : ((2 * b - L : ℕ) : ℝ) = 2 * br - (L : ℝ) := by
    have hle : L ≤ 2 * b := by omega
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  -- Monotonicity: stirlF L + stirlF (2b - L) ≤ stirlF x₀ + stirlF (2b - x₀)
  have hmono : stirlF (L : ℝ) + stirlF (2 * br - (L : ℝ)) ≤
      stirlF x₀ + stirlF (2 * br - x₀) := by
    have hA := stirlF_sub_le (a := x₀) (b := (L : ℝ)) hx₀_pos hL_ge_x₀
    have hB := stirlF_sub_ge (a := 2 * br - (L : ℝ)) (b := 2 * br - x₀) (by linarith) (by linarith)
    have hlog_le : log (L : ℝ) ≤ log (2 * br - (L : ℝ)) :=
      Real.log_le_log (by linarith) (by linarith)
    nlinarith
  -- Exact value at x₀ = 2b / 3
  have hval : stirlF (2 * br) - stirlF x₀ - stirlF (2 * br - x₀) =
      br * (2 * log 3 - (4 / 3 : ℝ) * log 2) := by
    unfold stirlF
    have h2bsub : 2 * br - x₀ = 4 * br / 3 := by show 2 * br - 2 * br / 3 = 4 * br / 3; ring
    rw [h2bsub]
    have hx₀_def : x₀ = 2 * br / 3 := rfl
    rw [hx₀_def]
    rw [Real.log_mul (by norm_num) (by linarith),
      Real.log_div (by linarith) (by norm_num),
      Real.log_mul (by norm_num) (by linarith),
      Real.log_div (by linarith) (by norm_num),
      Real.log_mul (by norm_num) (by linarith)]
    have hlog4 : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    rw [hlog4]
    ring
  have h2b := log_two_bounds
  have h3b := log_three_bounds
  have h5b := log_five_bounds
  have hconst : (1.269 : ℝ) ≤ 2 * log 3 - (4 / 3 : ℝ) * log 2 := by linarith
  have hlogL : log (L : ℝ) ≤ log br := Real.log_le_log (by exact_mod_cast hL_pos) hL_le_br
  have hlogsub : log (2 * br - (L : ℝ)) ≤ log (2 * br) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog2b : log (2 * br) = log 2 + log br := Real.log_mul (by norm_num) (by linarith)
  have hlog700 : log (700 : ℝ) ≤ 6.585 := by
    have hle : log (700 : ℝ) ≤ log (720 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
    have h720 : log (720 : ℝ) = 4 * log 2 + 2 * log 3 + log 5 := by
      rw [show (720 : ℝ) = 2 ^ 4 * 3 ^ 2 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
      ring
    linarith
  have hlogb : log br ≤ br / 700 - 1 + 6.585 := by
    linarith [log_le_linear (by linarith : 0 < br) (by norm_num : (0 : ℝ) < 700)]
  push_cast at hS1 hS2 hS3
  rw [hsub_cast] at hS3
  nlinarith

private lemma prime_witness {b c d p : ℕ} (hp : p.Prime) (hcp : c ≤ p) (hpd : p ≤ d)
    (hbp : b < p) :
    ∃ z ∈ Icc c d, ∃ q : ℕ, q.Prime ∧ b < q ^ padicValNat q z := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, mem_Icc.mpr ⟨hcp, hpd⟩, p, hp, ?_⟩
  rw [padicValNat.self hp.one_lt, pow_one]
  exact hbp

private lemma small_range_prime {b c d : ℕ}
    (hb : 50 ≤ b) (hb700 : b < 700) (hbc : b < c) (hc2b : c ≤ 2 * b)
    (hlong : 2 * b < 3 * (d - c)) :
    ∃ z ∈ Icc c d, ∃ p : ℕ, p.Prime ∧ b < p ^ padicValNat p z := by
  have h4c : 4 * c < 3 * d := by omega
  by_cases h1 : c ≤ 53
  · exact prime_witness (by norm_num) h1 (by omega) (by omega)
  by_cases h2 : c ≤ 67
  · exact prime_witness (by norm_num) h2 (by omega) (by omega)
  by_cases h3 : c ≤ 89
  · exact prime_witness (by norm_num) h3 (by omega) (by omega)
  by_cases h4 : c ≤ 113
  · exact prime_witness (by norm_num) h4 (by omega) (by omega)
  by_cases h5 : c ≤ 149
  · exact prime_witness (by norm_num) h5 (by omega) (by omega)
  by_cases h6 : c ≤ 197
  · exact prime_witness (by norm_num) h6 (by omega) (by omega)
  by_cases h7 : c ≤ 257
  · exact prime_witness (by norm_num) h7 (by omega) (by omega)
  by_cases h8 : c ≤ 337
  · exact prime_witness (by norm_num) h8 (by omega) (by omega)
  by_cases h9 : c ≤ 449
  · exact prime_witness (by norm_num) h9 (by omega) (by omega)
  by_cases h10 : c ≤ 593
  · exact prime_witness (by norm_num) h10 (by omega) (by omega)
  by_cases h11 : c ≤ 787
  · exact prime_witness (by norm_num) h11 (by omega) (by omega)
  by_cases h12 : c ≤ 1049
  · exact prime_witness (by norm_num) h12 (by omega) (by omega)
  by_cases h13 : c ≤ 1381
  · exact prime_witness (by norm_num) h13 (by omega) (by omega)
  exact prime_witness (p := 1831) (by norm_num) (by omega) (by omega) (by omega)

end OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2Proof

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2 := by
  intro a b c d ha hb hbc hbd hlong hshort _hden
  have hcd : c ≤ d := by omega
  have hshort' : d - c < b := by omega
  by_cases hgt : 2 * b < c
  · by_contra hno
    push Not at hno
    have hle : d.choose (d - c + 1) ≤
        OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2Proof.lcmUpto b :=
      OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2Proof.choose_le_lcmUpto_of_smooth
        (by omega) hcd hno
    have hlog_le : Real.log (d.choose (d - c + 1) : ℝ) ≤
        Real.log (OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2Proof.lcmUpto b : ℝ) :=
      Real.log_le_log (by exact_mod_cast Nat.choose_pos (by omega)) (by exact_mod_cast hle)
    have hpsi_eq := OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2Proof.psi_eq_log_lcmUpto b
    have hpsi_le := OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2Proof.psi_le_linear b
    have hlog_gt :=
      OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2Proof.log_choose_lower hb hgt hcd hshort'
        (by omega)
    linarith
  · by_cases h700 : b < 700
    · exact OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2Proof.small_range_prime
        hb h700 hbc (by omega) hlong
    · by_contra hno
      push Not at hno
      have hle : d.choose (d - c + 1) ≤
          OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2Proof.lcmUpto b :=
        OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2Proof.choose_le_lcmUpto_of_smooth
          (by omega) hcd hno
      have hlog_le : Real.log (d.choose (d - c + 1) : ℝ) ≤
          Real.log (OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2Proof.lcmUpto b : ℝ) :=
        Real.log_le_log (by exact_mod_cast Nat.choose_pos (by omega)) (by exact_mod_cast hle)
      have hpsi_eq := OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2Proof.psi_eq_log_lcmUpto b
      have hpsi_le := OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2Proof.psi_le_tight
        (show 700 ≤ b by omega)
      have hlog_gt :=
        OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1.H2Proof.log_choose_lower_2b
          (show 700 ≤ b by omega) hbd hcd hshort' hlong
      linarith
