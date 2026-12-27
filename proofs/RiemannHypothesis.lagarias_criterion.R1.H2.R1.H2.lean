import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1
import Mathlib

/-! # Upper bound for the harmonic expression in Lagarias' criterion -/

open Real in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1.H2 := by
  intro n hn
  let x : ℝ := n
  let H : ℝ := harmonic n
  let L : ℝ := log x
  let γ : ℝ := eulerMascheroniConstant
  let δ : ℝ := 1 / x + γ
  change H + exp H * log H ≤ exp γ * x * log L + 24 * x / L
  have hx20 : 20 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  have hγ1 : 1 / 2 < γ := one_half_lt_eulerMascheroniConstant
  have hγ2 : γ < 2 / 3 := eulerMascheroniConstant_lt_two_thirds
  have hg2 : exp γ < 2 := by
    have := exp_lt_exp.mpr (show γ < log 2 by linarith [log_two_gt_d9])
    rwa [exp_log two_pos] at this
  have hL1 : 1 < L := (lt_log_iff_exp_lt hx0).mpr (by linarith [exp_one_lt_three])
  have hL0 : 0 < L := zero_lt_one.trans hL1
  have hHlow : L + γ < H := by
    have h := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
    rw [eulerMascheroniSeq', if_neg (by omega)] at h; linarith
  have hHup : H < log (x + 1) + γ := by
    have h := eulerMascheroniSeq_lt_eulerMascheroniConstant n
    rw [eulerMascheroniSeq] at h; linarith
  have hlog1 : log (x + 1) ≤ L + 1 / x := by
    have h := log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
    rw [log_div (by positivity) hx0.ne', show (x + 1) / x - 1 = 1 / x by field_simp; ring] at h
    linarith
  have hinv : 1 / x ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hx20
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ : δ ≤ 0.72 := by dsimp [δ]; norm_num at hinv ⊢; linarith
  have hexp : exp H ≤ (x + 1) * exp γ :=
    (exp_le_exp.mpr hHup.le).trans_eq (by rw [exp_add, exp_log (by positivity)])
  have hlogH : log H ≤ log L + δ / L := by
    have h1 : log H ≤ log (L + δ) := log_le_log (by linarith) (by dsimp [δ]; linarith)
    have h2 := log_le_sub_one_of_pos (show 0 < (L + δ) / L by positivity)
    rw [log_div (by positivity) hL0.ne', show (L + δ) / L - 1 = δ / L by field_simp; ring] at h2
    linarith
  have hsq : L ^ 2 ≤ 4 * x := by
    have h1 := log_le_sub_one_of_pos (sqrt_pos.mpr hx0)
    rw [log_sqrt hx0.le] at h1
    nlinarith [sq_sqrt hx0.le]
  have hprod : exp H * log H ≤ (x + 1) * exp γ * (log L + δ / L) :=
    mul_le_mul hexp hlogH (log_nonneg (by linarith)) (by positivity)
  have ha : H * L ≤ (L + 0.72) * L := mul_le_mul_of_nonneg_right (by linarith) hL0.le
  have hb : exp γ * log L * L ≤ 2 * (L - 1) * L :=
    mul_le_mul_of_nonneg_right (mul_le_mul hg2.le (log_le_sub_one_of_pos hL0) (log_nonneg hL1.le) (by norm_num)) hL0.le
  have hc : exp γ * (x + 1) * δ ≤ 2 * (x + 1) * 0.72 :=
    mul_le_mul (mul_le_mul_of_nonneg_right hg2.le (by positivity)) hδ hδ0.le (by positivity)
  have key : (H + exp γ * log L) * L + exp γ * (x + 1) * δ ≤ 24 * x := by
    nlinarith [ha, hb, hc, hsq, hL1, hx20]
  calc H + exp H * log H
      ≤ H + (x + 1) * exp γ * (log L + δ / L) := by linarith
    _ = exp γ * x * log L + ((H + exp γ * log L) * L + exp γ * (x + 1) * δ) / L := by
        field_simp; ring
    _ ≤ exp γ * x * log L + 24 * x / L := by linarith [div_le_div_of_nonneg_right key hL0.le]
