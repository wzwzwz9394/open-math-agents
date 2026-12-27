import OMAReductions.R_mo_351120_R1
import Mathlib

-- Credit: @jmillertasirio
-- Compare the real Dirichlet series with the Basel sum.
private lemma realSeries (x : ℝ) (hx : 1 < x) :
    ((∑' m : ℕ, 1 / (m : ℝ) ^ x : ℝ) : ℂ) = riemannZeta (x : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hx), Complex.ofReal_tsum]
  apply tsum_congr
  intro m
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity),
    Complex.ofReal_natCast]

theorem OMA.solution : OMA.R_mo_351120_R1.H1 := by
  intro n hn x hx hz
  have h : 1 < x := by linarith
  have eq : (∑' m : ℕ, 1 / (m : ℝ) ^ x) = (n : ℝ) := by
    apply Complex.ofReal_injective
    rw [realSeries x h, hz, Complex.ofReal_natCast]
  have base : (∑' m : ℕ, 1 / (m : ℝ) ^ (2 : ℝ)) = Real.pi ^ 2 / 6 := by
    apply Complex.ofReal_injective
    rw [realSeries 2 (by norm_num)]
    norm_num [riemannZeta_two]
  have le : (n : ℝ) ≤ Real.pi ^ 2 / 6 := by
    rw [← eq, ← base]
    refine (Real.summable_one_div_nat_rpow.mpr h).tsum_le_tsum ?_
      (Real.summable_one_div_nat_rpow.mpr (by norm_num))
    intro m
    by_cases hm : m = 0
    · simp [hm, Real.zero_rpow (show x ≠ 0 by linarith)]
    have one : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    exact one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le one hx)
  have lower : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exfalso
  nlinarith [Real.pi_lt_d2, Real.pi_pos]
