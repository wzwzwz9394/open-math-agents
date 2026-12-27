import OMAReductions.R_mo_454107_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_454107_R1_H3_R1_H1

open Real

private noncomputable def laguerre (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)

private noncomputable def lagTerm (w : ℂ) (u : ℝ) (p : ℕ × ℕ) : ℂ :=
  ((-1 : ℂ) ^ p.1 * (u : ℂ) ^ p.1 / (Nat.factorial p.1 : ℂ)) *
    (((p.2 + p.1).choose p.1 : ℂ) * w ^ (p.2 + p.1))

private lemma one_sub_ne (w : ℂ) (hw : ‖w‖ < 1) : (1 : ℂ) - w ≠ 0 :=
  sub_ne_zero.2 (by rintro rfl; simp at hw)

private lemma lagTerm_row_norm (w : ℂ) (hw : ‖w‖ < 1) (u : ℝ) (j : ℕ) :
    HasSum (fun m : ℕ => ‖lagTerm w u (j, m)‖)
      (|u| ^ j / (Nat.factorial j : ℝ) * ‖w‖ ^ j * (1 / (1 - ‖w‖) ^ (j + 1))) :=
  ((hasSum_choose_mul_geometric_of_norm_lt_one j (by rwa [norm_norm] : ‖‖w‖‖ < 1)).mul_left
    _).congr_fun fun m => by
    simp [lagTerm, pow_add]
    ring

private lemma lagTerm_summable_norm (w : ℂ) (hw : ‖w‖ < 1) (u : ℝ) :
    Summable (fun p : ℕ × ℕ => ‖lagTerm w u p‖) := by
  rw [summable_prod_of_nonneg fun _ => norm_nonneg _]
  exact ⟨fun j => (lagTerm_row_norm w hw u j).summable,
    ((Real.summable_pow_div_factorial (|u| * ‖w‖ / (1 - ‖w‖))).mul_left (1 / (1 - ‖w‖))).congr
      fun j => by
        rw [(lagTerm_row_norm w hw u j).tsum_eq, pow_succ, div_pow, mul_pow]
        field_simp [(sub_pos.2 hw).ne']⟩

private lemma lagTerm_row_sum (w : ℂ) (hw : ‖w‖ < 1) (u : ℝ) (j : ℕ) :
    HasSum (fun m : ℕ => lagTerm w u (j, m))
      ((-1 : ℂ) ^ j * (u : ℂ) ^ j / (Nat.factorial j : ℂ) * w ^ j * (1 / (1 - w) ^ (j + 1))) :=
  ((hasSum_choose_mul_geometric_of_norm_lt_one j hw).mul_left _).congr_fun fun m => by
    simp only [lagTerm, pow_add]
    ring

private lemma lagTerm_hasSum_prod (w : ℂ) (hw : ‖w‖ < 1) (u : ℝ) :
    HasSum (lagTerm w u) ((1 / (1 - w)) * Complex.exp (-(w * (u : ℂ) / (1 - w)))) := by
  have h := (Summable.of_norm (lagTerm_summable_norm w hw u)).hasSum
  rwa [(h.prod_fiberwise (lagTerm_row_sum w hw u)).unique
    (((NormedSpace.expSeries_div_hasSum_exp (-(w * u / (1 - w)))).mul_left (1 / (1 - w))).congr_fun
      fun j => by
        rw [neg_pow (w * (u : ℂ) / (1 - w)), div_pow, mul_pow, pow_succ]
        field_simp [one_sub_ne w hw]),
    ← Complex.exp_eq_exp_ℂ] at h

private lemma lagTerm_diag_sum (w : ℂ) (u : ℝ) (k : ℕ) :
    ∑ c : Finset.HasAntidiagonal.antidiagonal k, lagTerm w u c = w ^ k * (laguerre k u : ℂ) := by
  rw [Finset.sum_coe_sort, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [lagTerm, laguerre]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => by
    rw [Nat.sub_add_cancel (by simp at hj; omega)]
    ring

private lemma laguerre_gen_and_summable (w : ℂ) (hw : ‖w‖ < 1) (u : ℝ) :
    Summable (fun k : ℕ => ‖w ^ k * (laguerre k u : ℂ)‖) ∧
    HasSum (fun k : ℕ => w ^ k * (laguerre k u : ℂ))
      ((1 / (1 - w)) * Complex.exp (-(w * (u : ℂ) / (1 - w)))) := by
  simp only [← lagTerm_diag_sum]
  exact ⟨.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sum_le _ _)
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2
      (lagTerm_summable_norm w hw u).hasSum).sigma fun _ => hasSum_fintype _).summable,
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2
      (lagTerm_hasSum_prod w hw u)).sigma fun _ => hasSum_fintype _⟩

private lemma cauchy_bound (k : ℕ) (u : ℝ) (hu : 0 ≤ u) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    r ^ k * (|laguerre k u| * Real.exp (-(u / 2))) ≤ 1 / (1 - r) := by
  let f : ℕ → C(ℝ, ℂ) := fun m =>
    ⟨fun θ => (r * Complex.exp (2 * π * Complex.I * θ)) ^ m * laguerre m u * Real.exp (-(u / 2)) *
      Complex.exp (-(k * (2 * π * Complex.I * θ))), by fun_prop⟩
  have hs : Summable fun m =>
      ‖(f m).restrict (⟨Set.uIcc 0 1, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => (ContinuousMap.norm_le _ (by positivity)).2 fun θ => by simp [f, Complex.norm_exp])
      ((laguerre_gen_and_summable r (by simp [abs_of_pos hr, hr1]) u).1.mul_right
        (Real.exp (-(u / 2))))
  have hc := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hs
  have hi : ∀ m, ∫ θ in (0 : ℝ)..1, f m θ =
      if m = k then (r : ℂ) ^ k * laguerre k u * Real.exp (-(u / 2)) else 0 := fun m => by
    have : ∀ θ : ℝ, f m θ = (r : ℂ) ^ m * laguerre m u * Real.exp (-(u / 2)) *
        Complex.exp ((m - k : ℂ) * (2 * π * Complex.I) * θ) := fun θ => by
      simp only [f, ContinuousMap.coe_mk, mul_pow, ← Complex.exp_nat_mul, sub_mul,
        Complex.exp_sub, Complex.exp_neg, mul_assoc]
      ring
    simp only [this, intervalIntegral.integral_const_mul]
    split_ifs with h
    · simp [h]
    · rw [integral_exp_mul_complex] <;> simp [h, sub_eq_zero, sub_mul, Complex.exp_sub]
  have hb : ∀ θ : ℝ, ‖∑' m, f m θ‖ ≤ 1 / (1 - r) := fun θ => by
    simp only [f, ContinuousMap.coe_mk]
    set w : ℂ := r * Complex.exp (2 * π * Complex.I * θ)
    have hw : ‖w‖ = r := by simp [w, Complex.norm_exp, abs_of_pos hr]
    have h2 : w.re * w.re + w.im * w.im < 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hw]
      nlinarith
    have h3 : -(u / 2) ≤ (w * u / (1 - w)).re := by
      rw [Complex.div_re, ← add_div, le_div_iff₀ (Complex.normSq_pos.2 (one_sub_ne w (hw ▸ hr1)))]
      simp [Complex.normSq_apply]
      nlinarith [mul_nonneg hu (sub_nonneg.2 h2.le)]
    have h4 : ‖1 / (1 - w)‖ ≤ 1 / (1 - r) := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le (by linarith) (by simpa [hw] using norm_sub_norm_le 1 w)
    have h5 : ‖Complex.exp (-(w * u / (1 - w)))‖ * Real.exp (-(u / 2)) ≤ 1 := by
      rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_one_iff, Complex.neg_re]
      linarith
    have hE : ‖Complex.exp (-(k * (2 * π * Complex.I * θ)))‖ = 1 := by simp [Complex.norm_exp]
    rw [tsum_mul_right, tsum_mul_right, (laguerre_gen_and_summable w (hw ▸ hr1) u).2.tsum_eq]
    simp only [norm_mul, hE, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    rw [mul_assoc]
    exact (mul_le_of_le_one_right (norm_nonneg _) h5).trans h4
  simp_rw [hi] at hc
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) fun θ _ => hb θ
  rw [hc.unique (hasSum_ite_eq k _)] at this
  simpa [abs_of_pos hr, Complex.norm_exp, mul_assoc] using this

theorem h1_proof : OMA.R_mo_454107_R1_H3_R1.H1 := by
  intro k u hu
  change |laguerre k u| * Real.exp (-(u / 2)) ≤ 3 * ((k : ℝ) + 1)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [laguerre]
    exact (Real.exp_le_one_iff.2 (by linarith)).trans (by norm_num)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h := cauchy_bound k u hu (1 + (k : ℝ)⁻¹)⁻¹ (by positivity)
    (inv_lt_one_of_one_lt₀ (by simpa using hk))
  rw [inv_pow, inv_mul_le_iff₀ (by positivity),
    show 1 / (1 - (1 + (k : ℝ)⁻¹)⁻¹) = k + 1 by field_simp; ring] at h
  calc _ ≤ (1 + (k : ℝ)⁻¹) ^ k * (k + 1) := h
    _ ≤ 3 * (k + 1) := by
      gcongr
      linarith [Real.one_add_inv_pow_le_exp (n := k), Real.exp_one_lt_d9]

end OMA.P_mo_454107_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_454107_R1_H3_R1.H1 :=
  OMA.P_mo_454107_R1_H3_R1_H1.h1_proof
