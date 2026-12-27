import OMAStatements.S_mo_78082
import Mathlib

/-! `1 / (π cosh (β - y))` is a probability density in `y`: substitute `x = sinh y` in `∫ 1 / (1 + x²) = π`. So integrating a
function bounded by `c` against it gives something bounded by `c` (`p`). With `B = 1 / (e^R - 1)`, the exponent is at most
`log (1 + B)`, and `e^(-R cosh β) (1 + B) ≤ B`. The Lipschitz bound uses `p` again, for the difference of the two logarithms. -/

open MeasureTheory Real OMA.S_mo_78082

theorem k (b : ℝ) : Integrable (fun y => 1 / (π * cosh (b - y))) ∧ ∫ y, 1 / (π * cosh (b - y)) = 1 := by
  have d (x : ℝ) (_ : x ∈ Set.univ) := (hasDerivAt_sinh x).hasDerivWithinAt (s := Set.univ)
  have e : (fun x => |cosh x| • (1 + sinh x ^ 2)⁻¹) = fun x => (cosh x)⁻¹ := by
    ext x
    rw [← cosh_sq', abs_of_pos (cosh_pos x), smul_eq_mul]
    field_simp
  have i := integrableOn_image_iff_integrableOn_abs_deriv_smul .univ d sinh_injective.injOn fun x => (1 + x ^ 2)⁻¹
  have j := integral_image_eq_integral_abs_deriv_smul .univ d sinh_injective.injOn fun x => (1 + x ^ 2)⁻¹
  simp only [Set.image_univ, sinh_surjective.range_eq, integrableOn_univ, setIntegral_univ, e, integral_univ_inv_one_add_sq] at i j
  simp only [one_div, mul_inv, integral_const_mul]
  refine ⟨((i.1 integrable_inv_one_add_sq).comp_sub_left b).const_mul _, ?_⟩
  rw [integral_sub_left_eq_self (fun x => (cosh x)⁻¹), ← j, inv_mul_cancel₀ pi_ne_zero]

theorem p {f : ℝ → ℝ} {c : ℝ} (a : Continuous f) (h : ∀ y, |f y| ≤ c) (r : ℝ) :
    Integrable (fun y => f y / (π * cosh (r - y))) ∧ |∫ y, f y / (π * cosh (r - y))| ≤ c := by
  have i := (k r).1.mul_const c
  have b : ∀ᵐ y, ‖f y / (π * cosh (r - y))‖ ≤ 1 / (π * cosh (r - y)) * c := .of_forall fun y => by
    rw [norm_div, norm_of_nonneg (by positivity : 0 ≤ π * cosh (r - y)), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (h y) (by positivity)
  refine ⟨i.mono' (Continuous.aestronglyMeasurable (by fun_prop (disch := intro; positivity))) b, (norm_integral_le_of_norm_le i b).trans_eq ?_⟩
  rw [integral_mul_const, (k r).2, one_mul]

theorem l {a b : ℝ} (h : 0 ≤ a) (i : 0 ≤ b) : log (1 + a) - log (1 + b) ≤ |a - b| := by
  rw [sub_le_iff_le_add, log_le_iff_le_exp (by linarith), exp_add, exp_log (by linarith)]
  nlinarith [add_one_le_exp |a - b|, le_abs_self (a - b), abs_nonneg (a - b)]

theorem x {a b c : ℝ} (h : a ≤ c) (i : b ≤ c) : |exp a - exp b| ≤ exp c * |a - b| := by
  have e {a b} (h : a ≤ c) : exp a - exp b ≤ exp c * |a - b| := by
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (b - a)) (exp_pos a).le
    rw [← exp_add, add_sub_cancel] at this
    grw [← h, ← le_abs_self]
    linarith
  exact abs_sub_le_iff.2 ⟨e h, abs_sub_comm a b ▸ e i⟩

theorem OMA.solution : type_of% @OMA.S_mo_78082.main := by
  intro R h
  have o := sub_pos.2 (one_lt_exp_iff.2 h)
  let B := (exp R - 1)⁻¹
  have b : 0 < B := inv_pos.2 o
  have g {u : ℝ → ℝ} (c : Continuous u) (d : ∀ b, 0 ≤ u b ∧ u b ≤ B) : Continuous fun y => log (1 + u y) :=
    .log (by fun_prop) fun y => by linarith [d y]
  have m {u : ℝ → ℝ} (c : Continuous u) (d : ∀ b, 0 ≤ u b ∧ u b ≤ B) := p (c := log (1 + B)) (g c d) fun y => by
    rw [abs_of_nonneg (log_nonneg (by linarith [d y]))]
    exact log_le_log (by linarith [d y]) (by linarith [d y])
  have q r : exp (-R * cosh r) * exp (log (1 + B)) ≤ B := by
    have := one_le_cosh r
    rw [exp_log (by positivity)]
    grw [show -R * cosh r ≤ -R by nlinarith, exp_neg]
    simp only [B]
    field_simp
    simp
  refine ⟨fun u c d r => ⟨by unfold tbaOp; positivity, (mul_le_mul_of_nonneg_left (exp_le_exp.2 (abs_le.1 (m c d r).2).2) (exp_pos _).le).trans (q r)⟩,
    fun u v c c' d d' C e r => ?_⟩
  have n := (p ((g c d).sub (g c' d')) (fun y => (abs_sub_le_iff.2 ⟨l (d y).1 (d' y).1, abs_sub_comm (u y) _ ▸ l (d' y).1 (d y).1⟩).trans (e y)) r).2
  simp only [Pi.sub_apply, sub_div] at n
  rw [integral_sub (m c d r).1 (m c' d' r).1] at n
  unfold tbaOp
  rw [← mul_sub, abs_mul, abs_exp]
  grw [x (abs_le.1 (m c d r).2).2 (abs_le.1 (m c' d' r).2).2, n, ← mul_assoc, q r]
  exact (abs_nonneg _).trans n
