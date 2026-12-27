import OMAReductions.R_mo_363011_R1_H2_R1

-- Credit: @derek1403
-- Credit: @cenyejinxi
-- Credit: @xterLeVrai (shortening)

open Real

theorem OMA.solution : OMA.R_mo_363011_R1_H2_R1.H1 := by
  intro ω _ _ q _ _
  have lo (x y : ℝ) (a : 0 ≤ x) (b : x ≤ y) :=
    (sum_le_exp_of_nonneg a 5).trans (exp_le_exp.mpr b)
  have hi (x y : ℝ) (a : x ≤ y) (b : y ∈ Set.Icc 0 1) :=
    (exp_le_exp.mpr a).trans (exp_bound' b.1 b.2 (n := 5) (by simp))
  have farey {x : ℝ} (a b c d : ℕ) (h : x = q) (k : a < b * x ∧ d * x < c) :
      a * q.den < b * q.num ∧ d * q.num < c * q.den := by
    rw [h, Rat.cast_def, mul_div_assoc', lt_div_iff₀ (by positivity),
      mul_div_assoc', div_lt_iff₀ (by positivity)] at k
    exact_mod_cast k
  have : 0.567 < ω := by
    by_contra! h
    have t := hi _ _ h (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at t
    nlinarith
  have : ω < 0.57 := by
    by_contra! h
    have t := lo _ _ (by norm_num) h
    norm_num [Finset.sum_range_succ, Nat.factorial] at t
    nlinarith
  have a := lo 0.89 (π * ω / 2) (by norm_num) (by nlinarith [pi_gt_d2])
  have b := hi (π * ω / 2) 0.9 (by nlinarith [pi_lt_d2]) (by norm_num)
  have c := lo 0.39 (log 2 * ω) (by norm_num) (by nlinarith [log_two_gt_d9])
  have d := hi (log 2 * ω) 0.4 (by nlinarith [log_two_lt_d9]) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at a b c d
  rw [neg_div, exp_neg, rpow_eq_pow, rpow_def_of_pos two_pos]
  refine ⟨fun h => (farey 2 5 7 17 h ?_).elim (by omega),
    fun h => (farey 28 19 3 2 h ?_).elim (by omega)⟩ <;>
    push_cast <;> constructor <;> nlinarith [mul_inv_cancel₀ (exp_ne_zero (π * ω / 2))]
