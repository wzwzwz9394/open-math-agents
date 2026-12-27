import OMAStatements.S_oeis_a084950
import Mathlib

namespace OMA.P_oeis_a084950

open Polynomial Filter Topology OMA.S_oeis_a084950

private lemma T_cast (m r : ℕ) :
    (T (2 * m + r) m : ℚ) = ((m + r).factorial : ℚ) ^ 2 / ((m.factorial : ℚ) ^ 2 * r.factorial) := by
  have h1 : 2 * m + r - m = m + r := by omega
  unfold T
  rw [if_pos (by omega), h1, Nat.cast_mul,
    Nat.cast_div (Nat.factorial_dvd_factorial (by omega)) (by positivity),
    Nat.cast_choose ℚ (by omega : m ≤ m + r), Nat.add_sub_cancel_left]
  field_simp

private lemma T_rec (n m : ℕ) : T (n + 2) (m + 1) = (n + 2) * T (n + 1) (m + 1) + T n m := by
  by_cases h : 2 * (m + 1) ≤ n + 2
  · obtain ⟨r, hr⟩ : ∃ r, n + 2 = 2 * (m + 1) + r := ⟨n + 2 - 2 * (m + 1), by omega⟩
    cases r with
    | zero =>
      have : n = 2 * m := by omega
      subst this
      have hc (k : ℕ) : T (2 * k) k = 1 := by
        have := T_cast k 0; simp only [add_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at this
        rw [div_self (by positivity)] at this; exact_mod_cast this
      rw [show 2 * m + 2 = 2 * (m + 1) by ring, hc (m + 1), hc m,
        show T (2 * m + 1) (m + 1) = 0 by unfold T; rw [if_neg (by omega)]]; simp
    | succ r =>
      have c1 := T_cast (m + 1) (r + 1); rw [← hr] at c1
      have c2 := T_cast (m + 1) r; rw [show 2 * (m + 1) + r = n + 1 by omega] at c2
      have c3 := T_cast m (r + 1); rw [show 2 * m + (r + 1) = n by omega] at c3
      have hq : (T (n + 2) (m + 1) : ℚ) = ((n + 2) * T (n + 1) (m + 1) + T n m : ℕ) := by
        push_cast
        rw [c1, c2, c3, show (n : ℚ) = 2 * m + r + 1 by exact_mod_cast (by omega : n = 2 * m + r + 1),
          show m + 1 + (r + 1) = (m + r + 1) + 1 by omega,
          show m + 1 + r = m + r + 1 by omega,
          show m + (r + 1) = m + r + 1 by omega]
        simp only [Nat.factorial_succ]; push_cast; field_simp; ring
      exact_mod_cast hq
  · unfold T; simp only [if_neg h, if_neg (by omega : ¬ 2 * (m + 1) ≤ n + 1),
      if_neg (by omega : ¬ 2 * m ≤ n), mul_zero, add_zero]

private lemma Q_coeff_aux (n : ℕ) :
    (∀ m, (Q n).coeff m = (T n m : ℤ)) ∧ (∀ m, (Q (n + 1)).coeff m = (T (n + 1) m : ℤ)) := by
  induction n with
  | zero =>
    refine ⟨fun m => ?_, fun m => ?_⟩
    · cases m <;> simp [Q, B, coeff_one, T]
    · cases m <;> simp [Q, B, coeff_one, T]
  | succ n ih =>
    refine ⟨ih.2, fun m => ?_⟩
    change (B (n + 3)).coeff m = _
    rw [B]
    cases m with
    | zero =>
      rw [coeff_add, coeff_C_mul, mul_coeff_zero, coeff_X_zero, zero_mul, add_zero,
        show B (n + 2) = Q (n + 1) from rfl, ih.2 0]
      simp [T, Nat.factorial_succ]
    | succ m =>
      rw [coeff_add, coeff_C_mul, coeff_X_mul, show B (n + 2) = Q (n + 1) from rfl,
        show B (n + 1) = Q n from rfl, ih.2, ih.1, T_rec]
      push_cast; ring

private lemma Q_eq (n : ℕ) : Q n = ∑ m ∈ Finset.range (n / 2 + 1), C (T n m : ℤ) * X ^ m := by
  ext m
  rw [(Q_coeff_aux n).1 m, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h; unfold T; rw [if_neg (by omega)]; rfl

private lemma Q_five : Q 5 = 120 + 96 * X + 9 * X ^ 2 := by
  rw [Q_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  have : T 5 0 = 120 ∧ T 5 1 = 96 ∧ T 5 2 = 9 := by decide
  simp [this]

private noncomputable def av (k : ℕ) : ℤ := (A k).eval 1
private noncomputable def bv (k : ℕ) : ℤ := (B k).eval 1
private lemma av_rec (k : ℕ) : av (k + 2) = (k + 1) * av (k + 1) + av k := by simp [av, A]
private lemma bv_rec (k : ℕ) : bv (k + 2) = (k + 1) * bv (k + 1) + bv k := by simp [bv, B]

private lemma bv_bounds (k : ℕ) : 0 ≤ bv k ∧ (k : ℤ) ≤ bv (k + 1) ∧ 1 ≤ bv (k + 1) := by
  induction k with
  | zero => simp [bv, B]
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    exact ⟨by linarith, by rw [bv_rec]; push_cast; nlinarith, by rw [bv_rec]; nlinarith⟩

private noncomputable def t (v j : ℕ) : ℝ := 1 / ((j.factorial : ℝ) * ((j + v).factorial : ℝ))

private lemma t_pos (v j : ℕ) : 0 < t v j := by unfold t; positivity

private lemma t_summable (v : ℕ) : Summable (t v) := by
  have h := Real.summable_pow_div_factorial 1
  simp only [one_pow] at h
  refine Summable.of_nonneg_of_le (fun j => (t_pos v j).le) (fun j => ?_) h
  unfold t
  apply one_div_le_one_div_of_le (by positivity)
  have : (1 : ℝ) ≤ (j + v).factorial := by exact_mod_cast Nat.factorial_pos _
  nlinarith [show (0 : ℝ) < j.factorial by positivity]

private lemma f_pos (v : ℕ) : 0 < besselI2 v :=
  (t_summable v).tsum_pos (fun j => (t_pos v j).le) 0 (t_pos v 0)

private lemma f_le (v : ℕ) : besselI2 v ≤ besselI2 0 :=
  (t_summable v).tsum_le_tsum (fun j =>
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.factorial_le (by omega)) (by positivity))) (t_summable 0)

private lemma f_rec (v : ℕ) : besselI2 v = (v + 1) * besselI2 (v + 1) + besselI2 (v + 2) := by
  let g (j : ℕ) : ℝ := (j : ℝ) / ((j.factorial : ℝ) * ((j + v + 1).factorial : ℝ))
  have h1 (j : ℕ) : t v j = (v + 1) * t (v + 1) j + g j := by
    simp only [t, g, ← add_assoc, Nat.factorial_succ (j + v)]; push_cast; field_simp; ring
  have hgs : Summable g := by
    rw [show g = fun j => t v j - (v + 1) * t (v + 1) j by funext j; linarith [h1 j]]
    exact (t_summable v).sub ((t_summable (v + 1)).mul_left _)
  have h3 : ∑' j, g j = besselI2 (v + 2) := by
    rw [hgs.tsum_eq_zero_add]
    have h2 (j : ℕ) : g (j + 1) = t (v + 2) j := by
      simp only [t, g, show j + 1 + v + 1 = j + (v + 2) by omega, Nat.factorial_succ j]
      push_cast; field_simp
    simp only [h2, g, Nat.cast_zero, zero_div, zero_add]; rfl
  change ∑' j, t v j = (v + 1) * (∑' j, t (v + 1) j) + besselI2 (v + 2)
  rw [← h3, ← tsum_mul_left, ← ((t_summable (v + 1)).mul_left _).tsum_add hgs]
  exact tsum_congr h1

private lemma err (k : ℕ) :
    (besselI2 1 * bv k - besselI2 0 * av k = (-1) ^ (k + 1) * besselI2 k) ∧
    (besselI2 1 * bv (k + 1) - besselI2 0 * av (k + 1) = (-1) ^ (k + 2) * besselI2 (k + 1)) := by
  induction k with
  | zero => simp [bv, av, B, A]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [bv_rec, av_rec]; push_cast
    have hr := f_rec k
    have i2 := ih.2; rw [show (-1 : ℝ) ^ (k + 2) = -(-1) ^ (k + 1) by ring] at i2
    rw [show (-1 : ℝ) ^ (k + 1 + 2) = (-1) ^ (k + 1) by ring,
      show besselI2 (k + 1 + 1) = besselI2 k - (k + 1) * besselI2 (k + 1) by linarith]
    linear_combination ((k : ℝ) + 1) * i2 + ih.1

private lemma diff_eq (n : ℕ) :
    besselI2 1 / besselI2 0 - (av (n + 1) : ℝ) / bv (n + 1) =
      (-1) ^ n * (besselI2 (n + 1) / (besselI2 0 * bv (n + 1))) := by
  have h0 := f_pos 0
  have hb : (0 : ℝ) < bv (n + 1) := by exact_mod_cast (bv_bounds n).2.2
  have e := (err n).2; rw [show (-1 : ℝ) ^ (n + 2) = (-1) ^ n by ring] at e
  field_simp; linear_combination e

private lemma tendsto_conv :
    Tendsto (fun n : ℕ => (((P n).eval 1 : ℤ) : ℝ) / (((Q n).eval 1 : ℤ) : ℝ)) atTop
      (𝓝 (besselI2 1 / besselI2 0)) := by
  have hd (n : ℕ) (hn : 1 ≤ n) :
      |besselI2 1 / besselI2 0 - (av (n + 1) : ℝ) / bv (n + 1)| ≤ 1 / (n : ℝ) := by
    have h0 := f_pos 0
    have hb1 : (1 : ℝ) ≤ bv (n + 1) := by exact_mod_cast (bv_bounds n).2.2
    have hbn : (n : ℝ) ≤ bv (n + 1) := by exact_mod_cast (bv_bounds n).2.1
    rw [diff_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (div_pos (f_pos _) (by positivity)), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [f_le (n + 1), f_pos (n + 1)]
  have hlim : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := besselI2 1 / besselI2 0)).sub hlim)
    (by simpa using (tendsto_const_nhds (x := besselI2 1 / besselI2 0)).add hlim) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← one_div]
    show besselI2 1 / besselI2 0 - 1 / (n : ℝ) ≤ (av (n + 1) : ℝ) / bv (n + 1)
    linarith [(abs_le.1 (hd n hn)).2]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← one_div]
    show (av (n + 1) : ℝ) / bv (n + 1) ≤ besselI2 1 / besselI2 0 + 1 / (n : ℝ)
    linarith [(abs_le.1 (hd n hn)).1]

private def pr : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1, 0), (0, 1))
  | k + 1 =>
    let s := pr k
    ((s.1.2, ((k : ℤ) + 1) * s.1.2 + s.1.1), (s.2.2, ((k : ℤ) + 1) * s.2.2 + s.2.1))

private lemma pr_eq (k : ℕ) : pr k = ((av k, av (k + 1)), (bv k, bv (k + 1))) := by
  induction k with
  | zero => simp [pr, av, bv, A, B]
  | succ k ih => rw [pr, ih, av_rec, bv_rec]

private lemma decimal_bounds :
    (0.697774657964 : ℝ) < besselI2 1 / besselI2 0 ∧
    besselI2 1 / besselI2 0 < (0.697774657965 : ℝ) := by
  have hv : ((av 11, av 12), (bv 11, bv 12)) = ((5225670, 57999271), (7489051, 83120346)) := by
    rw [← pr_eq 11]; decide +kernel
  simp only [Prod.mk.injEq] at hv
  have p (n : ℕ) : 0 < besselI2 (n + 1) / (besselI2 0 * bv (n + 1)) :=
    div_pos (f_pos _) (mul_pos (f_pos 0) (by exact_mod_cast (bv_bounds n).2.2))
  constructor
  · have h := diff_eq 10; rw [show (-1 : ℝ) ^ 10 = 1 by norm_num, one_mul] at h
    have h2 : (av 11 : ℝ) / bv 11 < besselI2 1 / besselI2 0 := by linarith [p 10]
    rw [hv.1.1, hv.2.1] at h2; linarith [show (0.697774657964 : ℝ) < (5225670 : ℝ) / 7489051 by norm_num]
  · have h := diff_eq 11; rw [show (-1 : ℝ) ^ 11 = -1 by norm_num] at h
    have h2 : besselI2 1 / besselI2 0 < (av 12 : ℝ) / bv 12 := by linarith [p 11]
    rw [hv.1.2, hv.2.2] at h2; linarith [show (57999271 : ℝ) / 83120346 < (0.697774657965 : ℝ) by norm_num]

end OMA.P_oeis_a084950

theorem OMA.solution : type_of% @OMA.S_oeis_a084950.main :=
  ⟨OMA.P_oeis_a084950.Q_eq, OMA.P_oeis_a084950.tendsto_conv,
    OMA.P_oeis_a084950.decimal_bounds, OMA.P_oeis_a084950.Q_five⟩
