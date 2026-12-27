import OMAStatements.S_mo_331228
import Mathlib

-- Credit: @t1c1
-- Author: Thomas Ciszek

open OMA.S_mo_331228 Real Finset

private lemma h_sum (n : ℕ) : (harmonic n : ℝ) = ∑ i ∈ range n, 1 / ((i : ℝ) + 1) := by
  unfold harmonic; push_cast; simp [one_div]

private lemma h_mono {m n : ℕ} (h : m ≤ n) : (harmonic m : ℝ) ≤ harmonic n := by
  rw [h_sum, h_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => by positivity

private lemma lee_lb (n k : ℕ) (hk : k ≤ n) :
    (harmonic k : ℝ) + harmonic (n + 1 - k) - 1 ≤ leeHarmonic n := by
  unfold leeHarmonic
  rw [← sum_range_add_sum_Ico _ hk]
  have h1 : (harmonic k : ℝ) ≤ ∑ g ∈ range k, 1 / (((min g (n - g) : ℕ) : ℝ) + 1) := by
    rw [h_sum]
    refine sum_le_sum fun g _ => one_div_le_one_div_of_le (by positivity) ?_
    have : ((min g (n - g) : ℕ) : ℝ) ≤ g := by exact_mod_cast min_le_left _ _
    linarith
  have h2 : (harmonic (n + 1 - k) : ℝ) - 1 ≤ ∑ g ∈ Ico k n, 1 / (((min g (n - g) : ℕ) : ℝ) + 1) := by
    rw [sum_Ico_eq_sum_range]
    refine le_trans (b := ∑ t ∈ range (n - k), 1 / (((n - k - 1 - t : ℕ) : ℝ) + 2)) ?_ (sum_le_sum fun t ht => ?_)
    · rw [sum_range_reflect (fun t => 1 / ((t : ℝ) + 2)) (n - k),
        show n + 1 - k = n - k + 1 by omega, h_sum, sum_range_succ']
      rw [sum_congr rfl fun t _ => (show 1 / (((t + 1 : ℕ) : ℝ) + 1) = 1 / ((t : ℝ) + 2) by push_cast; ring_nf)]; simp
    · rw [mem_range] at ht
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hm : min (k + t) (n - (k + t)) ≤ n - k - 1 - t + 1 := by
        rw [show n - (k + t) = n - k - 1 - t + 1 by omega]; exact min_le_right _ _
      have : ((min (k + t) (n - (k + t)) : ℕ) : ℝ) ≤ ((n - k - 1 - t + 1 : ℕ) : ℝ) := by exact_mod_cast hm
      push_cast at this ⊢; linarith
  linarith

private lemma lag_of_log2 {h x : ℝ} (h1 : 1 ≤ h) (hx : h + log 2 ≤ x) :
    h + 2 * exp h * log h ≤ lagarias x := by
  unfold lagarias
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hlh : 0 ≤ log h := log_nonneg h1
  have hlx : log h ≤ log x := log_le_log (by linarith) (by linarith)
  have h2 : (2 : ℝ) ≤ exp (x - h) := by
    have := exp_le_exp.mpr (show log 2 ≤ x - h by linarith); rwa [exp_log (by norm_num)] at this
  have : 2 * exp h * log h ≤ exp x * log x := by
    rw [show exp x = exp h * exp (x - h) by rw [← exp_add]; ring_nf]
    exact (mul_le_mul_of_nonneg_right (by nlinarith [exp_pos h]) hlh).trans
      (mul_le_mul_of_nonneg_left hlx (by positivity))
  linarith

private lemma lag_small {h L x : ℝ} (h1 : 1 ≤ h) (hL : h ≤ L) (hLx : L ≤ x)
    (he : h ≤ 2.7182818283) (key : 2 ≤ exp (L - h) * log L) :
    h + 2 * exp h * log h ≤ lagarias x := by
  unfold lagarias
  have he1 : log h ≤ 1 := (log_le_iff_le_exp (by linarith)).2 (by linarith [exp_one_gt_d9])
  have hk2 : 2 ≤ exp (x - h) * log x :=
    key.trans (mul_le_mul (exp_le_exp.mpr (by linarith)) (log_le_log (by linarith) hLx)
      (log_nonneg (by linarith)) (exp_pos _).le)
  have : 2 * exp h * log h ≤ exp x * log x := by
    rw [show exp x = exp h * exp (x - h) by rw [← exp_add]; ring_nf]
    nlinarith [exp_pos h]
  linarith

private lemma exp_lt_y {d y : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hy : 2.7182818286 / (1 - d) ≤ y) :
    exp (1 + d) < y := by
  rw [exp_add]
  have h1 := exp_one_lt_d9; have h2 := exp_bound_div_one_sub_of_interval' hd0 hd1
  calc exp 1 * exp d < 2.7182818286 * (1 / (1 - d)) := mul_lt_mul'' h1 h2 (exp_pos _).le (exp_pos _).le
    _ = 2.7182818286 / (1 - d) := by ring
    _ ≤ y := hy

theorem OMA.solution : type_of% @OMA.S_mo_331228.main := fun n hn => by
  have h12 (m : ℕ) (hm : 9 ≤ m) (hk : (harmonic m : ℝ) + log 2 ≤
      (harmonic ((m + 1) / 2) : ℝ) + harmonic (m + 1 - (m + 1) / 2) - 1) :
      (harmonic m : ℝ) + 2 * exp (harmonic m) * log (harmonic m) ≤ lagarias (leeHarmonic m) :=
    lag_of_log2 (by have := h_mono (show 1 ≤ m by omega); rwa [show (harmonic 1 : ℝ) = 1 by norm_num [h_sum]] at this)
      (hk.trans (lee_lb m ((m + 1) / 2) (by omega)))
  rcases (show n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n by omega) with rfl | rfl | rfl | rfl | h11
  · have hL := lee_lb 7 4 (by norm_num)
    rw [show (harmonic 4 : ℝ) + harmonic (7 + 1 - 4) - 1 = 19 / 6 by norm_num [h_sum, sum_range_succ]] at hL
    rw [show (harmonic 7 : ℝ) = 363 / 140 by norm_num [h_sum, sum_range_succ]]
    refine lag_small (L := 19 / 6) (by norm_num) (by norm_num) hL (by norm_num) ?_
    have he : (1774 : ℝ) / 1000 ≤ exp (19 / 6 - 363 / 140) :=
      le_trans (by norm_num [sum_range_succ, Nat.factorial]) (sum_le_exp_of_nonneg (by norm_num) 5)
    have hl : (114 : ℝ) / 100 < log (19 / 6) := (lt_log_iff_exp_lt (by norm_num)).2
      (by convert exp_lt_y (d := 14 / 100) (y := 19 / 6) (by norm_num) (by norm_num) (by norm_num) using 2; norm_num)
    nlinarith [exp_pos (19 / 6 - 363 / 140 : ℝ)]
  · have hL := lee_lb 8 4 (by norm_num)
    rw [show (harmonic 4 : ℝ) + harmonic (8 + 1 - 4) - 1 = 101 / 30 by norm_num [h_sum, sum_range_succ]] at hL
    rw [show (harmonic 8 : ℝ) = 761 / 280 by norm_num [h_sum, sum_range_succ]]
    refine lag_small (L := 101 / 30) (by norm_num) (by norm_num) hL (by norm_num) ?_
    have he : (1859 : ℝ) / 1000 ≤ exp (101 / 30 - 761 / 280) :=
      le_trans (by norm_num) (quadratic_le_exp_of_nonneg (by norm_num))
    have hl : (11 : ℝ) / 10 < log (101 / 30) := (lt_log_iff_exp_lt (by norm_num)).2
      (by convert exp_lt_y (d := 1 / 10) (y := 101 / 30) (by norm_num) (by norm_num) (by norm_num) using 2; norm_num)
    nlinarith [exp_pos (101 / 30 - 761 / 280 : ℝ)]
  · exact h12 9 (by norm_num) (by norm_num [h_sum, sum_range_succ]; linarith [log_two_lt_d9])
  · exact h12 10 (by norm_num) (by norm_num [h_sum, sum_range_succ]; linarith [log_two_lt_d9])
  · refine h12 n (by omega) ?_
    set k := (n + 1) / 2; set a := n + 1 - k
    have hq3 (t : ℕ) : (harmonic (a + t) : ℝ) - harmonic a ≤ log ((a : ℝ) + t) - log a := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [← add_assoc, harmonic_succ]; push_cast
        have hj : (1 : ℝ) ≤ (a : ℝ) + t := by
          have : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
          have : (0 : ℝ) ≤ t := by positivity
          linarith
        have key := log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < a + t) (by linarith : (0 : ℝ) < a + t + 1))
        rw [log_div (by linarith) (by linarith)] at key
        have : ((a : ℝ) + t) / ((a : ℝ) + t + 1) - 1 = -((a : ℝ) + t + 1)⁻¹ := by field_simp; ring
        rw [show (a : ℝ) + ((t : ℝ) + 1) = a + t + 1 by ring]; linarith
    have hd : (harmonic (2 * a) : ℝ) ≤ harmonic a + log 2 := by
      have h := hq3 a; rw [show a + a = 2 * a by ring] at h
      have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      have : log ((a : ℝ) + a) - log a = log 2 := by
        rw [show (a : ℝ) + a = 2 * a by ring, log_mul (by norm_num) ha0.ne']; ring
      linarith
    have hH6 : (49 : ℝ) / 20 ≤ harmonic k := by
      have := h_mono (show 6 ≤ k by omega)
      rwa [show (harmonic 6 : ℝ) = 49 / 20 by norm_num [h_sum, sum_range_succ]] at this
    linarith [h_mono (show n ≤ 2 * a by omega), log_two_lt_d9]
