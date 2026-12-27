import OMAReductions.R_Erdos288_erdos_288_R3_H2_R3_H2_R1
import Mathlib

namespace OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1.H1Proof

open Finset Real Chebyshev
open ArithmeticFunction hiding log
open scoped Nat.Prime

/-! ### 1. Numerical bounds on `log 2`, `log 3`, `log 5`, `log 4`, and the Chebyshev constant -/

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

private lemma log_four_le : log (4 : ℝ) ≤ 1.388 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  linarith [log_two_bounds.2]

private noncomputable def chebA : ℝ :=
  log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30

private lemma chebA_bounds : (0.92 : ℝ) ≤ chebA ∧ chebA ≤ 0.923 := by
  have h30 : log (30 : ℝ) = log 2 + log 3 + log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  unfold chebA
  rw [h30]
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have h5 := log_five_bounds
  constructor <;> linarith

/-! ### 2. Log-factorial `T(n)` and elementary Stirling bounds -/

private noncomputable def T (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, log k

private noncomputable def stirlF (x : ℝ) : ℝ := x * log x - x

private lemma stirlF_step_le {n : ℕ} (hn : 1 ≤ n) :
    stirlF (n + 1 : ℝ) - stirlF (n : ℝ) ≤ log (n + 1 : ℝ) := by
  unfold stirlF
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnp_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hnp_pos hn_pos)
  rw [Real.log_div hnp_pos.ne' hn_pos.ne'] at hlog
  have hmul : (n : ℝ) * (log (↑n + 1) - log ↑n) ≤ (n : ℝ) * ((↑n + 1) / ↑n - 1) :=
    mul_le_mul_of_nonneg_left hlog hn_pos.le
  have hsimp : (n : ℝ) * (((n : ℝ) + 1) / (n : ℝ) - 1) = 1 := by field_simp; ring
  linarith

private lemma stirlF_step_ge {n : ℕ} (hn : 1 ≤ n) :
    log (n : ℝ) ≤ stirlF (n + 1 : ℝ) - stirlF (n : ℝ) := by
  unfold stirlF
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnp_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos hnp_pos)
  rw [Real.log_div hn_pos.ne' hnp_pos.ne'] at hlog
  have hmul : ((n : ℝ) + 1) * (log ↑n - log (↑n + 1)) ≤ ((n : ℝ) + 1) * (↑n / (↑n + 1) - 1) :=
    mul_le_mul_of_nonneg_left hlog hnp_pos.le
  have hsimp : ((n : ℝ) + 1) * ((n : ℝ) / ((n : ℝ) + 1) - 1) = -1 := by field_simp; ring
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
      have hstep := stirlF_step_le hm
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
      have hstep := stirlF_step_ge hm
      have ih' := ih hm
      push_cast at ih' hT hstep ⊢
      linarith

private lemma stirlF_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : stirlF a ≤ stirlF b := by
  unfold stirlF
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
  rw [Real.log_div ha_pos.ne' hb_pos.ne'] at hlog
  have hmul : b * (log a - log b) ≤ b * (a / b - 1) :=
    mul_le_mul_of_nonneg_left hlog hb_pos.le
  have hsimp : b * (a / b - 1) = a - b := by field_simp
  have hloga : 0 ≤ (b - a) * log a := mul_nonneg (by linarith) (Real.log_nonneg ha)
  linarith

private lemma stirlF_sub_le_log {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hba : b - a ≤ 1) :
    stirlF b - stirlF a ≤ log b := by
  unfold stirlF
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
  rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hlog
  have hmul : a * (log b - log a) ≤ a * (b / a - 1) :=
    mul_le_mul_of_nonneg_left hlog ha_pos.le
  have hsimp : a * (b / a - 1) = b - a := by field_simp
  have hlogb : (b - a) * log b ≤ 1 * log b :=
    mul_le_mul_of_nonneg_right hba (Real.log_nonneg (by linarith))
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
    have h2 := stirlF_sub_le_log hm_ge1R hm_le hm_gt
    have h3 : log (x / d) ≤ log x := Real.log_le_log (by linarith) hq_le
    linarith
  · have h1 := T_le_stirlF hm_ge1
    have h2 := stirlF_mono hm_ge1R hm_le
    have h3 : log (⌊x / d⌋₊ : ℝ) ≤ log x :=
      Real.log_le_log (by linarith) (hm_le.trans hq_le)
    linarith

/-! ### 3. Connecting `T(n)` to `ψ(n / k)` -/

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
          rw [psi_eq_sum_Icc, Nat.floor_natCast, ← Finset.sum_erase_add _ _ (by simp : 0 ∈ Icc 0 (n / k))]
          simp only [ArithmeticFunction.map_zero, add_zero]
          refine sum_congr ?_ fun _ _ ↦ rfl
          ext d; simp only [mem_Icc, mem_erase]; omega

/-! ### 4. Chebyshev `(2, 3, 5, 30)` coefficients and Abel summation -/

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

private lemma Delta_le_psi (n : ℕ) (hn : 1 ≤ n) : Delta n ≤ ψ n := by
  rw [Delta_eq_sum, abel_sum chebC (fun k ↦ ψ ((n / k : ℕ) : ℝ)) n hn]
  have h1 : ∀ k ∈ Ico 1 n, chebS k * (ψ ((n / k : ℕ) : ℝ) - ψ ((n / (k + 1) : ℕ) : ℝ)) ≤
      ψ ((n / k : ℕ) : ℝ) - ψ ((n / (k + 1) : ℕ) : ℝ) := by
    intro k _
    have hdiff : 0 ≤ ψ ((n / k : ℕ) : ℝ) - ψ ((n / (k + 1) : ℕ) : ℝ) := by
      have : n / (k + 1) ≤ n / k := Nat.div_le_div_left (by omega) (by
        have := (mem_Ico.mp ‹k ∈ Ico 1 n›).1; omega)
      exact sub_nonneg.mpr (psi_mono (by exact_mod_cast this))
    exact mul_le_of_le_one_left hdiff (chebS_bounds k).2
  have h2 : chebS n * ψ ((n / n : ℕ) : ℝ) ≤ 1 * ψ ((n / n : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (chebS_bounds n).2 (psi_nonneg _)
  have htelescope :
      (∑ k ∈ Ico 1 n, (ψ ((n / k : ℕ) : ℝ) - ψ ((n / (k + 1) : ℕ) : ℝ))) +
      ψ ((n / n : ℕ) : ℝ) = ψ n := by
    have := abel_sum (fun k ↦ if k = 1 then (1 : ℝ) else 0) (fun k ↦ ψ ((n / k : ℕ) : ℝ)) n hn
    have hsum1 : ∀ k ∈ Icc 1 n, ∑ j ∈ Icc 1 k, (if j = 1 then (1 : ℝ) else 0) = 1 := by
      intro k hk
      have : 1 ∈ Icc 1 k := mem_Icc.mpr ⟨le_rfl, (mem_Icc.mp hk).1⟩
      simp [this]
    have hsumL : ∑ k ∈ Icc 1 n, (if k = 1 then (1 : ℝ) else 0) * ψ ((n / k : ℕ) : ℝ) = ψ n := by
      have : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl, hn⟩
      simp [this]
    rw [hsumL] at this
    have hsumR :
        ∑ k ∈ Ico 1 n, (∑ j ∈ Icc 1 k, if j = 1 then (1 : ℝ) else 0) *
          (ψ ((n / k : ℕ) : ℝ) - ψ ((n / (k + 1) : ℕ) : ℝ)) =
        ∑ k ∈ Ico 1 n, (ψ ((n / k : ℕ) : ℝ) - ψ ((n / (k + 1) : ℕ) : ℝ)) :=
      sum_congr rfl fun k hk ↦ by rw [hsum1 k (mem_Icc.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.le⟩), one_mul]
    rw [hsumR, hsum1 n (mem_Icc.mpr ⟨hn, le_rfl⟩), one_mul] at this
    exact this.symm
  have hS : ∀ k, (∑ j ∈ Icc 1 k, chebC j) = chebS k := fun _ ↦ rfl
  simp_rw [hS]
  calc (∑ k ∈ Ico 1 n, chebS k * (ψ ((n / k : ℕ) : ℝ) - ψ ((n / (k + 1) : ℕ) : ℝ))) +
        chebS n * ψ ((n / n : ℕ) : ℝ)
      ≤ (∑ k ∈ Ico 1 n, (ψ ((n / k : ℕ) : ℝ) - ψ ((n / (k + 1) : ℕ) : ℝ))) +
        1 * ψ ((n / n : ℕ) : ℝ) := add_le_add (sum_le_sum h1) h2
    _ = ψ n := by rw [one_mul]; exact htelescope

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

/-! ### 5. Bounds on `Delta(n)`, `ψ(n)`, and `θ(n)` -/

private lemma stirlF_comb {x : ℝ} (hx : 0 < x) :
    stirlF x - stirlF (x / 2) - stirlF (x / 3) - stirlF (x / 5) + stirlF (x / 30) = chebA * x := by
  unfold stirlF chebA
  rw [Real.log_div hx.ne' (by norm_num), Real.log_div hx.ne' (by norm_num),
    Real.log_div hx.ne' (by norm_num), Real.log_div hx.ne' (by norm_num)]
  ring

private lemma Delta_bounds {n : ℕ} (hn : 30 ≤ n) :
    chebA * n - 5 * log n - 3 ≤ Delta n ∧ Delta n ≤ chebA * n + 5 * log n + 2 := by
  have hx : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb1 := T_floor_bounds (x := (n : ℝ)) (d := 1) (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  have hb2 := T_floor_bounds (x := (n : ℝ)) (d := 2) (by norm_num) (by exact_mod_cast (show 2 ≤ n by omega))
  have hb3 := T_floor_bounds (x := (n : ℝ)) (d := 3) (by norm_num) (by exact_mod_cast (show 3 ≤ n by omega))
  have hb5 := T_floor_bounds (x := (n : ℝ)) (d := 5) (by norm_num) (by exact_mod_cast (show 5 ≤ n by omega))
  have hb30 := T_floor_bounds (x := (n : ℝ)) (d := 30) (by norm_num) (by exact_mod_cast hn)
  have hfl : ∀ d : ℕ, ⌊(n : ℝ) / d⌋₊ = n / d := fun d ↦ by
    simp [Nat.floor_div_natCast]
  rw [hfl 1, Nat.div_one, Nat.cast_one, div_one] at hb1
  rw [hfl 2, Nat.cast_ofNat] at hb2
  rw [hfl 3, Nat.cast_ofNat] at hb3
  rw [hfl 5, Nat.cast_ofNat] at hb5
  rw [hfl 30, Nat.cast_ofNat] at hb30
  have hcomb := stirlF_comb hx
  unfold Delta
  constructor <;> linarith

private lemma log_le_linear {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    log x ≤ x / c - 1 + log c := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hc)
  rw [Real.log_div hx.ne' hc.ne'] at h
  linarith

private lemma psi_lower {n : ℕ} (hn : 30 ≤ n) :
    0.92 * n - 5 * log n - 3 ≤ ψ n := by
  have h1 := (Delta_bounds hn).1
  have h2 := Delta_le_psi n (by omega)
  have hA := chebA_bounds.1
  have hn0 : (0 : ℝ) ≤ n := by positivity
  nlinarith

private lemma psi_upper_step {n : ℕ} (hn : 1300 ≤ n) :
    ψ n - ψ ((n / 6 : ℕ) : ℝ) ≤ 0.955 * n := by
  have h1 := (Delta_bounds (show 30 ≤ n by omega)).2
  have h2 := psi_sub_psi_div_six_le_Delta n (by omega)
  have hA := chebA_bounds.2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_ge : (1300 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog500 : log (500 : ℝ) ≤ 6.221 := by
    rw [show (500 : ℝ) = 2 ^ 2 * 5 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    linarith [log_two_bounds.2, log_five_bounds.2]
  have hlogn : log (n : ℝ) ≤ (n : ℝ) / 500 - 1 + 6.221 := by
    linarith [log_le_linear hn_pos (by norm_num : (0 : ℝ) < 500)]
  nlinarith

private lemma psi_upper_all (n : ℕ) : ψ n ≤ 1.146 * n + 2400 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 1300
    · have hmono : ψ (n : ℝ) ≤ ψ (1300 : ℝ) := psi_mono (by exact_mod_cast h.le)
      have hpsi : ψ (1300 : ℝ) ≤ log 4 * 1300 + 2 * √1300 * log 1300 :=
        Chebyshev.psi_le (by norm_num)
      have hsqrt : √(1300 : ℝ) ≤ 36.1 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hlog1300 : log (1300 : ℝ) ≤ 7.4 := by
        have hle : log (1300 : ℝ) ≤ log (1600 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
        have h1600 : log (1600 : ℝ) = 6 * log 2 + 2 * log 5 := by
          rw [show (1600 : ℝ) = 2 ^ 6 * 5 ^ 2 by norm_num,
            Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
          ring
        linarith [log_two_bounds.2, log_five_bounds.2]
      have hlog4 := log_four_le
      have hnonneg : (0 : ℝ) ≤ √(1300 : ℝ) := Real.sqrt_nonneg _
      have hlog_nn : (0 : ℝ) ≤ log (1300 : ℝ) := Real.log_nonneg (by norm_num)
      have hn_nn : (0 : ℝ) ≤ n := by positivity
      nlinarith
    · have hn : 1300 ≤ n := by omega
      have hstep := psi_upper_step hn
      have hih := ih (n / 6) (Nat.div_lt_self (by omega) (by norm_num))
      have hdiv : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
        exact_mod_cast Nat.div_mul_le_self n 6 |> fun h' ↦ (le_div_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr (by exact_mod_cast h')
      linarith

private lemma psi_sub_theta_bound {b : ℕ} (hb : 1 ≤ b) :
    ψ (b : ℝ) - θ (b : ℝ) ≤ 3 * log 4 * √(b : ℝ) + 3 * √(√(b : ℝ)) * log (b : ℝ) := by
  have hb_ge : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (b : ℝ)
  have h3 : ψ ((b : ℝ) ^ (3 : ℝ)⁻¹) ≤ ψ ((b : ℝ) ^ (2 : ℝ)⁻¹) :=
    psi_mono (Real.rpow_le_rpow_of_exponent_le hb_ge (by norm_num))
  have h5 : ψ ((b : ℝ) ^ (5 : ℝ)⁻¹) ≤ ψ ((b : ℝ) ^ (2 : ℝ)⁻¹) :=
    psi_mono (Real.rpow_le_rpow_of_exponent_le hb_ge (by norm_num))
  have hsqrt_eq : (b : ℝ) ^ (2 : ℝ)⁻¹ = √(b : ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div]
  have hpsi_sqrt : ψ √(b : ℝ) ≤ log 4 * √(b : ℝ) + 2 * √(√(b : ℝ)) * log √(b : ℝ) :=
    Chebyshev.psi_le (Real.one_le_sqrt.mpr hb_ge)
  rw [Real.log_sqrt (by linarith)] at hpsi_sqrt
  rw [hsqrt_eq] at h3 h5 hcp
  linarith

private lemma theta_lt_theta_of_ge {b : ℕ} (hb : 65789 ≤ b) :
    θ ((2 * b / 3 : ℕ) : ℝ) < θ (b : ℝ) := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb_ge : (65789 : ℝ) ≤ b := by exact_mod_cast hb
  -- Upper bound on θ(2b/3)
  have hup : θ ((2 * b / 3 : ℕ) : ℝ) ≤ 0.764 * b + 2400 := by
    have h1 := theta_le_psi ((2 * b / 3 : ℕ) : ℝ)
    have h2 := psi_upper_all (2 * b / 3)
    have hdiv : ((2 * b / 3 : ℕ) : ℝ) ≤ 2 * (b : ℝ) / 3 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
      exact_mod_cast Nat.div_mul_le_self (2 * b) 3
    linarith
  -- Lower bound on θ(b)
  have hlow_psi := psi_lower (show 30 ≤ b by omega)
  have hdiff := psi_sub_theta_bound (show 1 ≤ b by omega)
  -- Error term bounds for b ≥ 65789
  have hsqrt_le : √(b : ℝ) ≤ (b : ℝ) / 256 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h4th_le : √(√(b : ℝ)) ≤ √(b : ℝ) / 16 := by
    rw [Real.sqrt_le_left (by positivity)]
    have h16 : (16 : ℝ) ≤ √(b : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    have hsq : √(b : ℝ) ^ 2 = (b : ℝ) := Real.sq_sqrt hb_pos.le
    nlinarith
  have h4th_le_b : √(√(b : ℝ)) ≤ (b : ℝ) / 4096 := by linarith
  have ht_pos : 0 < √(√(b : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hb_pos)
  have hlog4_t : log (b : ℝ) = 4 * log √(√(b : ℝ)) := by
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hb_pos.le]
    ring
  have hlog16 : log (16 : ℝ) ≤ 2.776 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    linarith [log_two_bounds.2]
  have hlogt : log √(√(b : ℝ)) ≤ √(√(b : ℝ)) / 16 - 1 + 2.776 := by
    linarith [log_le_linear ht_pos (by norm_num : (0 : ℝ) < 16)]
  have hterm_4th : 3 * √(√(b : ℝ)) * log (b : ℝ) ≤ 0.0082 * b := by
    rw [hlog4_t]
    have hsq4 : √(√(b : ℝ)) ^ 2 = √(b : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    nlinarith
  have hterm_sqrt : 3 * log 4 * √(b : ℝ) ≤ 0.0163 * b := by
    have hlog4 := log_four_le
    have hs_nn : 0 ≤ √(b : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hlog10000 : log (10000 : ℝ) ≤ 9.22 := by
    rw [show (10000 : ℝ) = 2 ^ 4 * 5 ^ 4 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    linarith [log_two_bounds.2, log_five_bounds.2]
  have hlogb : log (b : ℝ) ≤ (b : ℝ) / 10000 - 1 + 9.22 := by
    linarith [log_le_linear hb_pos (by norm_num : (0 : ℝ) < 10000)]
  linarith

end OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1.H1Proof

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1.H1 := by
  intro b hb
  have hlt := OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1.H1Proof.theta_lt_theta_of_ge hb
  by_contra hno
  push Not at hno
  have heq : Chebyshev.theta ((2 * b / 3 : ℕ) : ℝ) = Chebyshev.theta (b : ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, Nat.floor_natCast]
    refine Finset.sum_subset ?_ ?_
    · refine Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right ?_)
      omega
    · intro p hp hnot
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp hnot
      have hp_gt : 2 * b / 3 < p := by
        by_contra hle
        exact hnot ⟨⟨hp.1.1, by omega⟩, hp.2⟩
      have := hno p hp.2 hp.1.2
      omega
  linarith
