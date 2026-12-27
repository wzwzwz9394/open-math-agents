import OMAReductions.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

-- Credit: @Pampasgras

/- Reduction of the uniform Cesaro-weighted von Mangoldt bound for primitive Dirichlet
    characters modulo q in {r, 5r} (primes r > 750, r = 1 mod 30) at exponential scale
    M in [2^((r+8)/10)/6, 15 * 2^((r+8)/10)].

    1. Separates real quadratic characters (chi^2 = 1, possible Siegel zero) and the finite
       range 750 < r <= 10^6 (H1) from the infinite asymptotic family of complex primitive
       characters (chi^2 != 1, r > 10^6, unconditionally Siegel-zero-free).
    2. For all r > 10^6 and all complex primitive characters mod q in {r, 5r}, uses
       Cauchy-Goursat on the closed rectangle [sigma_0(r), 1] x [-T(r), T(r)] with
       T(r) = 10^6 * r^2 and classical de la Vallee Poussin abscissa
       sigma_0(r) = 1 - 1 / (15 * log(5 * 10^6 * r^3)) to reduce the bound to:
       - H2: Cesaro-Perron integral representation on Re(s) = 1,
       - H3: classical de la Vallee Poussin zero-free box (unconditional, no Siegel zero),
       - H4: M-independent contour boundary and vertical tail bounds for L'/L. -/

namespace OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1

open Complex MeasureTheory Set

private noncomputable def perronIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (M : ℕ) (s : ℂ) :
    ℂ :=
  -(deriv χ.LFunction s / χ.LFunction s) * ((M : ℂ) ^ (s - 1) / (s * (s + 1)))

private theorem perronIntegrand_one_add_mul_I {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (M : ℕ)
    (t : ℝ) :
    perronIntegrand χ M (1 + (t : ℂ) * I) =
      -(deriv χ.LFunction (1 + (t : ℂ) * I) / χ.LFunction (1 + (t : ℂ) * I)) *
        ((M : ℂ) ^ ((t : ℂ) * I) / ((1 + (t : ℂ) * I) * (2 + (t : ℂ) * I))) := by
  unfold perronIntegrand
  have h1 : (1 + (t : ℂ) * I) - 1 = (t : ℂ) * I := by ring
  have h2 : (1 + (t : ℂ) * I) + 1 = 2 + (t : ℂ) * I := by ring
  rw [h1, h2]

private theorem norm_perronIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {M : ℕ} (hM : 0 < M)
    (s : ℂ) :
    ‖perronIntegrand χ M s‖ =
      (M : ℝ) ^ (s.re - 1) *
        (‖deriv χ.LFunction s / χ.LFunction s‖ / ‖s * (s + 1)‖) := by
  unfold perronIntegrand
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hcpow : ‖(M : ℂ) ^ (s - 1)‖ = (M : ℝ) ^ (s.re - 1) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hMpos]
    simp
  rw [norm_mul, norm_neg, norm_div, norm_div, hcpow]
  ring

private theorem primitive_ne_one {q : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  subst h
  have hcond : (1 : DirichletCharacter ℂ q).conductor = q := hprim
  have h1 : (1 : DirichletCharacter ℂ q).conductor = 1 := DirichletCharacter.conductor_one
  omega

private theorem log_box_gt_one {r : ℕ} (hr : 10 ^ 6 < r) :
    (1 : ℝ) < Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have h1 : (4 : ℝ) ≤ 5 * 10 ^ 6 * (r : ℝ) ^ 3 := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hr3 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ hr1
    nlinarith
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith
  exact lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num) h1)

private theorem M_rpow_neg_gap_le {r M : ℕ} (hr : 10 ^ 6 < r)
    (hMlo : 2 ^ ((r + 8) / 10) / 6 ≤ M) :
    (M : ℝ) ^ (-(1 / (15 * Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3)))) ≤
      1 / (10 ^ 10 * (r : ℝ) ^ 2) := by
  have hr_ge : (10 ^ 6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (le_of_lt hr)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hL_gt1 : (1 : ℝ) < Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3) := log_box_gt_one hr
  have hL_pos : (0 : ℝ) < Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3) := by linarith
  have hpow_ge : 42 ≤ 2 ^ ((r + 8) / 10) := by
    have h6 : 2 ^ 6 ≤ 2 ^ ((r + 8) / 10) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hM_ge_div7 : (2 ^ ((r + 8) / 10) : ℝ) / 7 ≤ (M : ℝ) := by
    have hnat : 2 ^ ((r + 8) / 10) ≤ 7 * M := by omega
    have hreal : (2 ^ ((r + 8) / 10) : ℝ) ≤ 7 * (M : ℝ) := by exact_mod_cast hnat
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_ge_div7
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlogM_ge : (r : ℝ) / 15 ≤ Real.log (M : ℝ) := by
    have h1 : Real.log ((2 ^ ((r + 8) / 10) : ℝ) / 7) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by positivity) hM_ge_div7
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at h1
    have hlog7 : Real.log 7 ≤ 6 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7)
      linarith
    have hdiv10 : (r : ℝ) - 1 ≤ 10 * (((r + 8) / 10 : ℕ) : ℝ) := by
      have : r - 1 ≤ 10 * ((r + 8) / 10) := by omega
      have hcast : ((r - 1 : ℕ) : ℝ) ≤ (10 * ((r + 8) / 10) : ℕ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_mul] at hcast
      push_cast at hcast
      exact hcast
    have hmul : (((r + 8) / 10 : ℕ) : ℝ) * (0.6931471803 : ℝ) ≤
        (((r + 8) / 10 : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2_lo.le (Nat.cast_nonneg _)
    linarith
  set w : ℝ := ((r : ℝ) / 10 ^ 6) ^ ((1 : ℝ) / 4)
  have hw_ge1 : (1 : ℝ) ≤ w :=
    Real.one_le_rpow (by rw [one_le_div (by positivity)]; exact hr_ge) (by norm_num)
  have hw_pos : (0 : ℝ) < w := by linarith
  have hw4 : w ^ 4 = (r : ℝ) / 10 ^ 6 := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hr_eq : (r : ℝ) = 10 ^ 6 * w ^ 4 := by linarith
  have hlog_1e6 : Real.log (10 ^ 6 : ℝ) ≤ 14 := by
    have hle : Real.log (10 ^ 6 : ℝ) ≤ Real.log ((2 : ℝ) ^ (20 : ℕ)) :=
      Real.log_le_log (by positivity) (by norm_num)
    have h2 : Real.log ((2 : ℝ) ^ (20 : ℕ)) = 20 * Real.log 2 := by
      rw [Real.log_pow]; push_cast; rfl
    linarith
  have hlog_5e6 : Real.log (5 * 10 ^ 6 : ℝ) ≤ 16 := by
    have hle : Real.log (5 * 10 ^ 6 : ℝ) ≤ Real.log ((2 : ℝ) ^ (23 : ℕ)) :=
      Real.log_le_log (by positivity) (by norm_num)
    have h2 : Real.log ((2 : ℝ) ^ (23 : ℕ)) = 23 * Real.log 2 := by
      rw [Real.log_pow]; push_cast; rfl
    linarith
  have hlog_1e10 : Real.log (10 ^ 10 : ℝ) ≤ 24 := by
    have hle : Real.log (10 ^ 10 : ℝ) ≤ Real.log ((2 : ℝ) ^ (34 : ℕ)) :=
      Real.log_le_log (by positivity) (by norm_num)
    have h2 : Real.log ((2 : ℝ) ^ (34 : ℕ)) = 34 * Real.log 2 := by
      rw [Real.log_pow]; push_cast; rfl
    linarith
  have hlog_r : Real.log (r : ℝ) ≤ 10 + 4 * w := by
    have hsplit : Real.log (r : ℝ) = Real.log (10 ^ 6 : ℝ) + Real.log ((r : ℝ) / 10 ^ 6) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; ring
    have hlog_w4 : Real.log ((r : ℝ) / 10 ^ 6) = 4 * Real.log w := by
      rw [← hw4, Real.log_pow]; push_cast; ring
    have hlog_w : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw_pos
    rw [hsplit, hlog_w4]
    linarith
  have hL_le : Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3) ≤ 58 * w := by
    have hr3 : Real.log ((r : ℝ) ^ 3) = 3 * Real.log (r : ℝ) := by
      rw [Real.log_pow]; push_cast; rfl
    rw [Real.log_mul (by positivity) (by positivity), hr3]
    linarith
  have hlogB_le : Real.log (10 ^ 10 * (r : ℝ) ^ 2) ≤ 52 * w := by
    have hr2 : Real.log ((r : ℝ) ^ 2) = 2 * Real.log (r : ℝ) := by
      rw [Real.log_pow]; push_cast; rfl
    rw [Real.log_mul (by positivity) (by positivity), hr2]
    linarith
  have hlogB_nn : 0 ≤ Real.log (10 ^ 10 * (r : ℝ) ^ 2) :=
    Real.log_nonneg (by nlinarith)
  have hprod_le :
      225 * Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3) * Real.log (10 ^ 10 * (r : ℝ) ^ 2) ≤ (r : ℝ) := by
    have hm1 :
        Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3) * Real.log (10 ^ 10 * (r : ℝ) ^ 2) ≤
          (58 * w) * (52 * w) :=
      mul_le_mul hL_le hlogB_le hlogB_nn (by positivity)
    have hw2_le_w4 : w ^ 2 ≤ w ^ 4 := by
      have h1 : 1 ≤ w ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hexp_arg :
      Real.log (10 ^ 10 * (r : ℝ) ^ 2) ≤
        Real.log (M : ℝ) / (15 * Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3)) := by
    rw [le_div_iff₀ (by positivity)]
    set X : ℝ := Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3) * Real.log (10 ^ 10 * (r : ℝ) ^ 2)
    have hprod_le' : 225 * X ≤ (r : ℝ) := by
      dsimp only [X]; rw [← mul_assoc]; exact hprod_le
    have h1 : 15 * X ≤ (r : ℝ) / 15 := by linarith
    calc
      Real.log (10 ^ 10 * (r : ℝ) ^ 2) * (15 * Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3))
        = 15 * X := by dsimp only [X]; ring
      _ ≤ (r : ℝ) / 15 := h1
      _ ≤ Real.log (M : ℝ) := hlogM_ge
  rw [Real.rpow_def_of_pos hM_pos]
  have heq_rhs : 1 / (10 ^ 10 * (r : ℝ) ^ 2) = Real.exp (-Real.log (10 ^ 10 * (r : ℝ) ^ 2)) := by
    rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  rw [heq_rhs]
  apply Real.exp_le_exp.mpr
  have harg_eq : Real.log (M : ℝ) * -(1 / (15 * Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3))) =
      -(Real.log (M : ℝ) / (15 * Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3))) := by ring
  linarith

private theorem differentiableOn_perronIntegrand
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {M : ℕ} (hM : 0 < M)
    {σ₀ T : ℝ} (hσ₀_pos : 0 < σ₀) (hσ₀_le : σ₀ ≤ 1) (hT_nn : 0 ≤ T)
    (hzero : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 1 → |s.im| ≤ T → χ.LFunction s ≠ 0) :
    DifferentiableOn ℂ (perronIntegrand χ M) (uIcc σ₀ 1 ×ℂ uIcc (-T) T) := by
  have hL_diff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  have hdL_diff : Differentiable ℂ (deriv χ.LFunction) := fun s =>
    (hL_diff.analyticAt s).deriv.differentiableAt
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  intro s hs
  have hre : s.re ∈ Icc σ₀ 1 := by
    simpa [Set.uIcc_of_le hσ₀_le] using hs.1
  have him : s.im ∈ Icc (-T) T := by
    simpa [Set.uIcc_of_le (by linarith : -T ≤ T)] using hs.2
  have hL_ne : χ.LFunction s ≠ 0 := hzero s hre.1 hre.2 (abs_le.mpr him)
  have hs_ne : s ≠ 0 := by
    intro h0
    have : s.re = 0 := by rw [h0]; simp
    linarith [hre.1]
  have hs1_ne : s + 1 ≠ 0 := by
    intro h0
    have : (s + 1).re = 0 := by rw [h0]; simp
    simp at this
    linarith [hre.1]
  have hdiff1 : DifferentiableAt ℂ (fun z => -(deriv χ.LFunction z / χ.LFunction z)) s :=
    ((hdL_diff s).div (hL_diff s) hL_ne).neg
  have hdiff2 : DifferentiableAt ℂ (fun z => (M : ℂ) ^ (z - 1)) s :=
    (differentiableAt_id.sub (differentiableAt_const 1)).const_cpow (Or.inl hM_ne)
  have hdiff3 : DifferentiableAt ℂ (fun z => z * (z + 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))
  exact (hdiff1.mul (hdiff2.div hdiff3 (mul_ne_zero hs_ne hs1_ne))).differentiableWithinAt

private theorem ae_compl_Ioc_eq_abs_ge {T : ℝ} (_hT : 0 < T) :
    ((Ioc (-T) T)ᶜ : Set ℝ) =ᵐ[volume] {t : ℝ | T ≤ |t|} := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · refine measure_mono_null (t := (∅ : Set ℝ)) ?_ measure_empty
    intro t ht
    simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_Ioc, Set.mem_ofPred_eq,
      not_and_or, not_lt, not_le, le_abs] at ht
    rcases ht.1 with hle | hgt
    · exact ht.2 (Or.inr (by linarith))
    · exact ht.2 (Or.inl (le_of_lt hgt))
  · refine measure_mono_null (t := ({T} : Set ℝ)) ?_ (measure_singleton _)
    intro t ht
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Ioc,
      not_not, le_abs, Set.mem_singleton_iff] at ht ⊢
    rcases ht.1 with hge | hle <;> linarith [ht.2.1, ht.2.2]

/-- Real quadratic primitive characters (chi^2 = 1, possible Siegel zero) or finite range
    750 < r <= 10^6 for q in {r, 5r}. -/
def H1 : Prop := ∀ r : ℕ, 750 < r → r.Prime → r % 30 = 1 →
  ∀ q : ℕ, (q = r ∨ q = 5 * r) →
  ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → (χ ^ 2 = 1 ∨ r ≤ 10 ^ 6) →
  ∀ M : ℕ, 2 ^ ((r + 8) / 10) / 6 ≤ M → M ≤ 15 * 2 ^ ((r + 8) / 10) →
    ‖∑ n ∈ Finset.Icc 1 M, χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / M) : ℝ) : ℂ)‖ ≤
      (1 / (10000 * (r : ℝ))) * M

/-- Cesaro-Perron integral representation on Re(s) = 1 for complex primitive characters
    with r > 10^6 and q in {r, 5r}. -/
def H2 : Prop := ∀ r : ℕ, 10 ^ 6 < r → r.Prime → r % 30 = 1 →
  ∀ q : ℕ, [NeZero q] → (q = r ∨ q = 5 * r) →
  ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ^ 2 ≠ 1 →
  ∀ M : ℕ, 2 ^ ((r + 8) / 10) / 6 ≤ M → M ≤ 15 * 2 ^ ((r + 8) / 10) →
    Integrable (fun t : ℝ =>
      -(deriv χ.LFunction (1 + (t : ℂ) * I) / χ.LFunction (1 + (t : ℂ) * I)) *
        ((M : ℂ) ^ ((t : ℂ) * I) / ((1 + (t : ℂ) * I) * (2 + (t : ℂ) * I)))) ∧
    (∑ n ∈ Finset.Icc 1 M,
      χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / M) : ℝ) : ℂ)) / (M : ℂ) =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
        ∫ t : ℝ, -(deriv χ.LFunction (1 + (t : ℂ) * I) / χ.LFunction (1 + (t : ℂ) * I)) *
          ((M : ℂ) ^ ((t : ℂ) * I) / ((1 + (t : ℂ) * I) * (2 + (t : ℂ) * I)))

/-- Classical de la Vallee Poussin zero-free box for complex primitive characters
    (chi^2 != 1, unconditionally Siegel-zero-free) with r > 10^6 and q in {r, 5r}. -/
def H3 : Prop := ∀ r : ℕ, 10 ^ 6 < r → r.Prime → r % 30 = 1 →
  ∀ q : ℕ, [NeZero q] → (q = r ∨ q = 5 * r) →
  ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ^ 2 ≠ 1 →
  ∀ s : ℂ, 1 - 1 / (15 * Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3)) ≤ s.re →
    s.re ≤ 1 → |s.im| ≤ 10 ^ 6 * (r : ℝ) ^ 2 → χ.LFunction s ≠ 0

/-- M-independent contour boundary and vertical tail bounds for L'/L on the shifted
    de la Vallee Poussin rectangle for complex primitive characters with r > 10^6. -/
def H4 : Prop := ∀ r : ℕ, 10 ^ 6 < r → r.Prime → r % 30 = 1 →
  ∀ q : ℕ, [NeZero q] → (q = r ∨ q = 5 * r) →
  ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ^ 2 ≠ 1 →
    (∫ t : ℝ in (-(10 ^ 6 * (r : ℝ) ^ 2))..(10 ^ 6 * (r : ℝ) ^ 2),
      ‖deriv χ.LFunction (((1 - 1 / (15 * Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3)) : ℝ) : ℂ) + (t : ℂ) * I) /
          χ.LFunction (((1 - 1 / (15 * Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3)) : ℝ) : ℂ) + (t : ℂ) * I)‖ /
        ‖(((1 - 1 / (15 * Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3)) : ℝ) : ℂ) + (t : ℂ) * I) *
          ((((1 - 1 / (15 * Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3)) : ℝ) : ℂ) + (t : ℂ) * I) + 1)‖ ≤
      10 ^ 5 * (r : ℝ)) ∧
    (∀ σ ∈ Icc (1 - 1 / (15 * Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3))) 1,
      ‖deriv χ.LFunction ((σ : ℂ) + (10 ^ 6 * (r : ℝ) ^ 2 : ℝ) * I) /
          χ.LFunction ((σ : ℂ) + (10 ^ 6 * (r : ℝ) ^ 2 : ℝ) * I)‖ ≤ 10 ^ 5 * (r : ℝ) ^ 2 ∧
      ‖deriv χ.LFunction ((σ : ℂ) - (10 ^ 6 * (r : ℝ) ^ 2 : ℝ) * I) /
          χ.LFunction ((σ : ℂ) - (10 ^ 6 * (r : ℝ) ^ 2 : ℝ) * I)‖ ≤ 10 ^ 5 * (r : ℝ) ^ 2) ∧
    (∫ t : ℝ in {t : ℝ | 10 ^ 6 * (r : ℝ) ^ 2 ≤ |t|},
      ‖deriv χ.LFunction (1 + (t : ℂ) * I) / χ.LFunction (1 + (t : ℂ) * I)‖ /
        ‖(1 + (t : ℂ) * I) * (2 + (t : ℂ) * I)‖ ≤ 3 / (5000 * (r : ℝ)))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 r hr750 hr hr30 q hq χ hprim M hMlo hMhi
  by_cases h1case : χ ^ 2 = 1 ∨ r ≤ 10 ^ 6
  · exact h1 r hr750 hr hr30 q hq χ hprim h1case M hMlo hMhi
  · push Not at h1case
    obtain ⟨hreal, hr_le⟩ := h1case
    have hq_gt1 : 1 < q := by rcases hq with rfl | rfl <;> omega
    have : NeZero q := ⟨by omega⟩
    have hχ_ne1 : χ ≠ 1 := primitive_ne_one hq_gt1 hprim
    have hr_rpos : (0 : ℝ) < (r : ℝ) := by positivity
    have hr_rge : (10 ^ 6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (le_of_lt hr_le)
    have hM_pos : 0 < M := by
      have h6 : 2 ^ 6 ≤ 2 ^ ((r + 8) / 10) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    set L : ℝ := Real.log (5 * 10 ^ 6 * (r : ℝ) ^ 3)
    set σ₀ : ℝ := 1 - 1 / (15 * L)
    set T : ℝ := 10 ^ 6 * (r : ℝ) ^ 2
    have hL_gt1 : (1 : ℝ) < L := log_box_gt_one hr_le
    have hgap_pos : 0 < 1 / (15 * L) := by positivity
    have hgap_le1 : 1 / (15 * L) ≤ 1 / 15 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hσ₀_pos : 0 < σ₀ := by dsimp [σ₀]; linarith
    have hσ₀_le : σ₀ ≤ 1 := by dsimp [σ₀]; linarith
    have hT_pos : 0 < T := by positivity
    obtain ⟨hInt_raw, hPerron_raw⟩ := h2 r hr_le hr hr30 q hq χ hprim hreal M hMlo hMhi
    obtain ⟨hV_hyp, hH_hyp, hTail_hyp⟩ := h4 r hr_le hr hr30 q hq χ hprim hreal
    have hF_eq : (fun t : ℝ => perronIntegrand χ M (1 + (t : ℂ) * I)) =
        (fun t : ℝ =>
          -(deriv χ.LFunction (1 + (t : ℂ) * I) / χ.LFunction (1 + (t : ℂ) * I)) *
            ((M : ℂ) ^ ((t : ℂ) * I) / ((1 + (t : ℂ) * I) * (2 + (t : ℂ) * I)))) := by
      funext t
      exact perronIntegrand_one_add_mul_I χ M t
    have hInt : Integrable (fun t : ℝ => perronIntegrand χ M (1 + (t : ℂ) * I)) := by
      rwa [hF_eq]
    have hPerron :
        (∑ n ∈ Finset.Icc 1 M,
          χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / M) : ℝ) : ℂ)) / (M : ℂ) =
        (((2 * Real.pi : ℝ) : ℂ)⁻¹) * ∫ t : ℝ, perronIntegrand χ M (1 + (t : ℂ) * I) := by
      rw [hF_eq]
      exact hPerron_raw
    have hdiff : DifferentiableOn ℂ (perronIntegrand χ M) (uIcc σ₀ 1 ×ℂ uIcc (-T) T) :=
      differentiableOn_perronIntegrand hχ_ne1 hM_pos hσ₀_pos hσ₀_le hT_pos.le
        (h3 r hr_le hr hr30 q hq χ hprim hreal)
    let z0 : ℂ := (σ₀ : ℂ) + (-T : ℝ) * I
    let w0 : ℂ := (1 : ℝ) + (T : ℝ) * I
    have hz0_re : z0.re = σ₀ := by simp [z0]
    have hz0_im : z0.im = -T := by simp [z0]
    have hw0_re : w0.re = 1 := by simp [w0]
    have hw0_im : w0.im = T := by simp [w0]
    have hcauchy :
        (∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + (-T : ℝ) * I)) -
        (∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + (T : ℝ) * I)) +
        I • (∫ y : ℝ in (-T)..T, perronIntegrand χ M ((1 : ℝ) + (y : ℂ) * I)) -
        I • (∫ y : ℝ in (-T)..T, perronIntegrand χ M ((σ₀ : ℂ) + (y : ℂ) * I)) = 0 := by
      have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (perronIntegrand χ M) z0 w0 (by simpa [hz0_re, hz0_im, hw0_re, hw0_im] using hdiff)
      simpa [hz0_re, hz0_im, hw0_re, hw0_im] using hrect
    have hshift :
        (∫ y : ℝ in (-T)..T, perronIntegrand χ M (1 + (y : ℂ) * I)) =
        (∫ y : ℝ in (-T)..T, perronIntegrand χ M ((σ₀ : ℂ) + (y : ℂ) * I)) +
        I * ((∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - (T : ℂ) * I)) -
             (∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + (T : ℂ) * I))) := by
      have hc2 :
          (∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - (T : ℂ) * I)) -
          (∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + (T : ℂ) * I)) +
          I * (∫ y : ℝ in (-T)..T, perronIntegrand χ M (1 + (y : ℂ) * I)) -
          I * (∫ y : ℝ in (-T)..T, perronIntegrand χ M ((σ₀ : ℂ) + (y : ℂ) * I)) = 0 := by
        convert hcauchy using 1
        simp only [smul_eq_mul, Complex.ofReal_one, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
      have hmulI :
          I * ((∫ y : ℝ in (-T)..T, perronIntegrand χ M (1 + (y : ℂ) * I)) -
            (∫ y : ℝ in (-T)..T, perronIntegrand χ M ((σ₀ : ℂ) + (y : ℂ) * I)) -
            I * ((∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - (T : ℂ) * I)) -
                 (∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + (T : ℂ) * I)))) = 0 := by
        calc
          I * ((∫ y : ℝ in (-T)..T, perronIntegrand χ M (1 + (y : ℂ) * I)) -
              (∫ y : ℝ in (-T)..T, perronIntegrand χ M ((σ₀ : ℂ) + (y : ℂ) * I)) -
              I * ((∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - (T : ℂ) * I)) -
                   (∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + (T : ℂ) * I))))
            = I * (∫ y : ℝ in (-T)..T, perronIntegrand χ M (1 + (y : ℂ) * I)) -
              I * (∫ y : ℝ in (-T)..T, perronIntegrand χ M ((σ₀ : ℂ) + (y : ℂ) * I)) -
              I ^ 2 * ((∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - (T : ℂ) * I)) -
                       (∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + (T : ℂ) * I))) := by ring
          _ = (∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - (T : ℂ) * I)) -
              (∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + (T : ℂ) * I)) +
              I * (∫ y : ℝ in (-T)..T, perronIntegrand χ M (1 + (y : ℂ) * I)) -
              I * (∫ y : ℝ in (-T)..T, perronIntegrand χ M ((σ₀ : ℂ) + (y : ℂ) * I)) := by
                rw [I_sq]; ring
          _ = 0 := hc2
      have hzero_sub := (mul_eq_zero.mp hmulI).resolve_left Complex.I_ne_zero
      linear_combination hzero_sub
    have hsplit_int :
        ∫ t : ℝ, perronIntegrand χ M (1 + (t : ℂ) * I) =
        (∫ y : ℝ in (-T)..T, perronIntegrand χ M (1 + (y : ℂ) * I)) +
        ∫ t : ℝ in {t : ℝ | T ≤ |t|}, perronIntegrand χ M (1 + (t : ℂ) * I) := by
      rw [← MeasureTheory.integral_add_compl measurableSet_Ioc hInt]
      rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
      rw [MeasureTheory.setIntegral_congr_set (ae_compl_Ioc_eq_abs_ge hT_pos)]
    have hVleft_bound :
        ‖∫ y : ℝ in (-T)..T, perronIntegrand χ M ((σ₀ : ℂ) + (y : ℂ) * I)‖ ≤
        1 / (10 ^ 5 * (r : ℝ)) := by
      have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
        (μ := volume)
        (f := fun y : ℝ => perronIntegrand χ M ((σ₀ : ℂ) + (y : ℂ) * I))
        (by linarith : -T ≤ T)
      have hpt :
          (fun y : ℝ => ‖perronIntegrand χ M ((σ₀ : ℂ) + (y : ℂ) * I)‖) =
          (fun y : ℝ => (M : ℝ) ^ (-(1 / (15 * L))) *
            (‖deriv χ.LFunction ((σ₀ : ℂ) + (y : ℂ) * I) /
                χ.LFunction ((σ₀ : ℂ) + (y : ℂ) * I)‖ /
              ‖((σ₀ : ℂ) + (y : ℂ) * I) * (((σ₀ : ℂ) + (y : ℂ) * I) + 1)‖)) := by
        funext y
        rw [norm_perronIntegrand χ hM_pos]
        have hre : ((σ₀ : ℂ) + (y : ℂ) * I).re - 1 = -(1 / (15 * L)) := by
          simp [σ₀]
        rw [hre]
      rw [hpt, intervalIntegral.integral_const_mul] at hnorm_le
      have hint_nn :
          0 ≤ ∫ y : ℝ in (-T)..T,
            ‖deriv χ.LFunction ((σ₀ : ℂ) + (y : ℂ) * I) /
                χ.LFunction ((σ₀ : ℂ) + (y : ℂ) * I)‖ /
              ‖((σ₀ : ℂ) + (y : ℂ) * I) * (((σ₀ : ℂ) + (y : ℂ) * I) + 1)‖ :=
        intervalIntegral.integral_nonneg (by linarith) fun y _ => by positivity
      have hMr := M_rpow_neg_gap_le hr_le hMlo
      have hmul := mul_le_mul hMr hV_hyp hint_nn (by positivity)
      have hsimp : 1 / (10 ^ 10 * (r : ℝ) ^ 2) * (10 ^ 5 * (r : ℝ)) = 1 / (10 ^ 5 * (r : ℝ)) := by
        field_simp
      exact le_trans hnorm_le (le_trans hmul (le_of_eq hsimp))
    have hH_bound : ∀ sgn : ℝ, sgn = T ∨ sgn = -T →
        ‖∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + (sgn : ℂ) * I)‖ ≤
        1 / (10 ^ 7 * (r : ℝ) ^ 2) := by
      intro sgn hsgn
      have hC := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x : ℝ => perronIntegrand χ M ((x : ℂ) + (sgn : ℂ) * I))
        (C := 1 / (10 ^ 7 * (r : ℝ) ^ 2)) (a := σ₀) (b := (1 : ℝ))
      have hpt : ∀ x ∈ uIoc σ₀ 1,
          ‖perronIntegrand χ M ((x : ℂ) + (sgn : ℂ) * I)‖ ≤ 1 / (10 ^ 7 * (r : ℝ) ^ 2) := by
        intro x hx
        rw [Set.uIoc_of_le hσ₀_le] at hx
        have hx_icc : x ∈ Icc σ₀ 1 := ⟨le_of_lt hx.1, hx.2⟩
        rw [norm_perronIntegrand χ hM_pos]
        have hre : ((x : ℂ) + (sgn : ℂ) * I).re - 1 = x - 1 := by simp
        rw [hre]
        have hMrpow : (M : ℝ) ^ (x - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hM_ge1 (by linarith [hx.2])
        have hnum : ‖deriv χ.LFunction ((x : ℂ) + (sgn : ℂ) * I) /
            χ.LFunction ((x : ℂ) + (sgn : ℂ) * I)‖ ≤ 10 ^ 5 * (r : ℝ) ^ 2 := by
          rcases hsgn with rfl | rfl
          · simpa [T] using (hH_hyp x hx_icc).1
          · simpa [T, sub_eq_add_neg] using (hH_hyp x hx_icc).2
        have habs_sgn : |sgn| = T := by
          rcases hsgn with rfl | rfl
          · exact abs_of_pos hT_pos
          · rw [abs_neg]; exact abs_of_pos hT_pos
        have hden1 : T ≤ ‖(x : ℂ) + (sgn : ℂ) * I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + (sgn : ℂ) * I)
          simpa [habs_sgn] using this
        have hden2 : T ≤ ‖((x : ℂ) + (sgn : ℂ) * I) + 1‖ := by
          have := Complex.abs_im_le_norm (((x : ℂ) + (sgn : ℂ) * I) + 1)
          simpa [habs_sgn] using this
        have hden : T * T ≤ ‖((x : ℂ) + (sgn : ℂ) * I) * (((x : ℂ) + (sgn : ℂ) * I) + 1)‖ := by
          rw [norm_mul]
          exact mul_le_mul hden1 hden2 hT_pos.le (norm_nonneg _)
        have hdiv :
            ‖deriv χ.LFunction ((x : ℂ) + (sgn : ℂ) * I) /
                χ.LFunction ((x : ℂ) + (sgn : ℂ) * I)‖ /
              ‖((x : ℂ) + (sgn : ℂ) * I) * (((x : ℂ) + (sgn : ℂ) * I) + 1)‖ ≤
            (10 ^ 5 * (r : ℝ) ^ 2) / (T * T) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
        have hsimp : (10 ^ 5 * (r : ℝ) ^ 2) / (T * T) = 1 / (10 ^ 7 * (r : ℝ) ^ 2) := by
          dsimp [T]; field_simp
        calc
          (M : ℝ) ^ (x - 1) *
              (‖deriv χ.LFunction ((x : ℂ) + (sgn : ℂ) * I) /
                  χ.LFunction ((x : ℂ) + (sgn : ℂ) * I)‖ /
                ‖((x : ℂ) + (sgn : ℂ) * I) * (((x : ℂ) + (sgn : ℂ) * I) + 1)‖)
            ≤ 1 * ((10 ^ 5 * (r : ℝ) ^ 2) / (T * T)) :=
              mul_le_mul hMrpow hdiv (by positivity) (by positivity)
          _ = 1 / (10 ^ 7 * (r : ℝ) ^ 2) := by rw [one_mul, hsimp]
      have hres := hC hpt
      have habs_le1 : |(1 : ℝ) - σ₀| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      calc
        ‖∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + (sgn : ℂ) * I)‖
          ≤ (1 / (10 ^ 7 * (r : ℝ) ^ 2)) * |(1 : ℝ) - σ₀| := hres
        _ ≤ (1 / (10 ^ 7 * (r : ℝ) ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left habs_le1 (by positivity)
        _ = 1 / (10 ^ 7 * (r : ℝ) ^ 2) := mul_one _
    have hH_top :
        ‖∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + (T : ℂ) * I)‖ ≤
        1 / (10 ^ 7 * (r : ℝ) ^ 2) := by
      simpa using hH_bound T (Or.inl rfl)
    have hH_bot :
        ‖∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - (T : ℂ) * I)‖ ≤
        1 / (10 ^ 7 * (r : ℝ) ^ 2) := by
      simpa [sub_eq_add_neg] using hH_bound (-T) (Or.inr rfl)
    have hTail_bound :
        ‖∫ t : ℝ in {t : ℝ | T ≤ |t|}, perronIntegrand χ M (1 + (t : ℂ) * I)‖ ≤
        3 / (5000 * (r : ℝ)) := by
      have hnorm_le := MeasureTheory.norm_integral_le_integral_norm
        (f := fun t : ℝ => perronIntegrand χ M (1 + (t : ℂ) * I))
        (μ := volume.restrict {t : ℝ | T ≤ |t|})
      have hpt :
          (fun t : ℝ => ‖perronIntegrand χ M (1 + (t : ℂ) * I)‖) =
          (fun t : ℝ =>
            ‖deriv χ.LFunction (1 + (t : ℂ) * I) / χ.LFunction (1 + (t : ℂ) * I)‖ /
              ‖(1 + (t : ℂ) * I) * (2 + (t : ℂ) * I)‖) := by
        funext t
        rw [norm_perronIntegrand χ hM_pos]
        have hre : (1 + (t : ℂ) * I).re - 1 = 0 := by simp
        have hadd1 : (1 + (t : ℂ) * I) + 1 = 2 + (t : ℂ) * I := by ring
        rw [hre, Real.rpow_zero, one_mul, hadd1]
      rw [hpt] at hnorm_le
      exact le_trans hnorm_le hTail_hyp
    have hH_le_r : 1 / (10 ^ 7 * (r : ℝ) ^ 2) ≤ 1 / (10 ^ 7 * (r : ℝ)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hInt_norm :
        ‖∫ t : ℝ, perronIntegrand χ M (1 + (t : ℂ) * I)‖ ≤
        (1 / 10 ^ 5 + 2 / 10 ^ 7 + 3 / 5000 : ℝ) / (r : ℝ) := by
      rw [hsplit_int, hshift]
      have h1' := norm_add_le
        ((∫ y : ℝ in (-T)..T, perronIntegrand χ M ((σ₀ : ℂ) + (y : ℂ) * I)) +
          I * ((∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - (T : ℂ) * I)) -
               (∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + (T : ℂ) * I))))
        (∫ t : ℝ in {t : ℝ | T ≤ |t|}, perronIntegrand χ M (1 + (t : ℂ) * I))
      have h2' := norm_add_le
        (∫ y : ℝ in (-T)..T, perronIntegrand χ M ((σ₀ : ℂ) + (y : ℂ) * I))
        (I * ((∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - (T : ℂ) * I)) -
              (∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + (T : ℂ) * I))))
      have h3' :
          ‖I * ((∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - (T : ℂ) * I)) -
                (∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + (T : ℂ) * I)))‖ ≤
          ‖∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) - (T : ℂ) * I)‖ +
          ‖∫ x : ℝ in σ₀..(1 : ℝ), perronIntegrand χ M ((x : ℂ) + (T : ℂ) * I)‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact norm_sub_le _ _
      have hsum_eq :
          1 / (10 ^ 5 * (r : ℝ)) + 1 / (10 ^ 7 * (r : ℝ)) + 1 / (10 ^ 7 * (r : ℝ)) +
            3 / (5000 * (r : ℝ)) =
          (1 / 10 ^ 5 + 2 / 10 ^ 7 + 3 / 5000 : ℝ) / (r : ℝ) := by
        field_simp; ring
      linarith
    have hdiv_norm :
        ‖(∑ n ∈ Finset.Icc 1 M,
          χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / M) : ℝ) : ℂ)) / (M : ℂ)‖ ≤
        1 / (10000 * (r : ℝ)) := by
      rw [hPerron, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hinv_le : (2 * Real.pi)⁻¹ ≤ (2 * 3.1415 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith)
      have hmul := mul_le_mul hinv_le hInt_norm (norm_nonneg _) (by positivity)
      have hcoeff :
          (2 * 3.1415 : ℝ)⁻¹ * (1 / 10 ^ 5 + 2 / 10 ^ 7 + 3 / 5000 : ℝ) ≤ (1 / 10000 : ℝ) := by
        norm_num
      calc
        (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, perronIntegrand χ M (1 + (t : ℂ) * I)‖
          ≤ (2 * 3.1415 : ℝ)⁻¹ * ((1 / 10 ^ 5 + 2 / 10 ^ 7 + 3 / 5000 : ℝ) / (r : ℝ)) := hmul
        _ = ((2 * 3.1415 : ℝ)⁻¹ * (1 / 10 ^ 5 + 2 / 10 ^ 7 + 3 / 5000 : ℝ)) / (r : ℝ) := by ring
        _ ≤ (1 / 10000 : ℝ) / (r : ℝ) := div_le_div_of_nonneg_right hcoeff hr_rpos.le
        _ = 1 / (10000 * (r : ℝ)) := by field_simp
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hM_rpos] at hdiv_norm
    exact hdiv_norm

end OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
