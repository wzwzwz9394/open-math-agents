import OMAStatements.S_mo_208083
import Mathlib

/-! Case `σ = 1` (for `σ = -1` replace `W` by `-W`). Put `φ = ψ' - W ψ` and let `x` maximise `|ψ|`. Over the period ending at `x`:
`(φ ψ)' = φ² - E ψ²`, so `∫ φ² = E ∫ ψ² ≤ a |E| ψ(x)²`; and with `P' = W`, `P x = 0`, `(ψ e^(-P))' = φ e^(-P)`, so
`∫ φ e^(-P) = ψ(x) (1 - e^w)`, where `w = ∫ W`. Integrate `2 m |φ| ≤ φ² + m²` with `m = |e^w - 1| |ψ(x)| / (a e^K)`, `K = ∫ |W|`:
this gives `a m² ≤ ∫ φ²`, which is the bound. For `E = 0` it forces `w = 0`, and then `e^(σ ∫ W)` is a solution. -/

open Real Set intervalIntegral OMA.S_mo_208083

noncomputable abbrev Q (a σ : ℝ) (W : ℝ → ℝ) := (exp (σ * ∫ x in (0 : ℝ)..a, W x) - 1) ^ 2 / (a ^ 2 * exp (2 * ∫ x in (0 : ℝ)..a, |W x|))

theorem k {a E : ℝ} {W ψ : ℝ → ℝ} (h : 0 < a) (i : ContDiff ℝ 1 W) (j : W.Periodic a) (e : IsPeriodicEigenpair a 1 W E ψ) :
    Q a 1 W ≤ |E| := by
  obtain ⟨b, c, ⟨z, d⟩, f⟩ := e
  have iW := i.continuous
  have iψ := b.continuous
  have iD : Continuous (deriv ψ) := b.continuous_deriv one_le_two
  obtain ⟨_, ⟨x, rfl⟩, M⟩ := ((c.comp abs).compact_of_continuous h.ne' iψ.abs).exists_isGreatest (range_nonempty _)
  replace M t : |ψ t| ≤ |ψ x| := M ⟨t, rfl⟩
  have x0 := (abs_pos.2 d).trans_le (M z)
  have s {g : ℝ → ℝ} (g0 : g.Periodic a) : ∫ t in (x - a)..x, g t = ∫ t in (0 : ℝ)..a, g t := by
    simpa using g0.intervalIntegral_add_eq (x - a) 0
  let P t := ∫ s in x..t, W s
  let φ t := deriv ψ t - W t * ψ t
  have hP t : HasDerivAt P (W t) t := (iW.integral_hasStrictDerivAt x t).hasDerivAt
  have hψ t : HasDerivAt ψ (deriv ψ t) t := (b.differentiable two_ne_zero t).hasDerivAt
  have hφ t : HasDerivAt φ (-(W t * φ t + E * ψ t)) t := by
    have := ((b.differentiable_deriv_two t).hasDerivAt).sub (((i.differentiable one_ne_zero t).hasDerivAt).mul (hψ t))
    convert! this using 1
    linear_combination f t
  have iφ : Continuous φ := iD.sub (iW.mul iψ)
  have iP : Continuous P := continuous_iff_continuousAt.2 fun t => (hP t).continuousAt
  have pφ : φ (x - a) = φ x := by
    have : (deriv ψ).Periodic a := fun t => by rw [← deriv_comp_add_const, funext c]
    simp only [φ, this.sub_eq, j.sub_eq, c.sub_eq]
  let K := ∫ x in (0 : ℝ)..a, |W x|
  let w := ∫ x in (0 : ℝ)..a, W x
  let m := |exp w - 1| * |ψ x| / (a * exp K)
  have ii {g : ℝ → ℝ} (h : Continuous g) : IntervalIntegrable g MeasureTheory.volume (x - a) x := h.intervalIntegrable _ _
  have l : x - a ≤ x := by linarith
  have A : ∫ t in (x - a)..x, φ t ^ 2 = ∫ t in (x - a)..x, E * ψ t ^ 2 := by
    have := integral_eq_sub_of_hasDerivAt (a := x - a) (b := x) (f := fun t => φ t * ψ t) (f' := fun t => φ t ^ 2 - E * ψ t ^ 2)
      (fun t _ => by convert! (hφ t).mul (hψ t) using 1; simp only [φ]; ring) (ii (by fun_prop))
    rw [integral_sub (ii (by fun_prop)) (ii (by fun_prop)), pφ, c.sub_eq, sub_self] at this
    linarith
  have B : ∫ t in (x - a)..x, φ t * exp (-P t) = ψ x * (1 - exp w) := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun t => ψ t * exp (-P t))
      (fun t _ => by convert! (hψ t).mul (hP t).neg.exp using 1; simp only [φ, Pi.neg_apply]; ring) (ii (by fun_prop))]
    have : P (x - a) = -w := by simp only [P, w]; rw [integral_symm, s j]
    simp only [c.sub_eq, this]
    simp [P]
    ring
  have D t (h : t ∈ Icc (x - a) x) : -P t ≤ K := by
    simp only [P, K]
    rw [← integral_symm, ← s (g := fun x => |W x|) (j.comp abs)]
    exact ((le_abs_self _).trans (abs_integral_le_integral_abs h.2)).trans
      (integral_mono_interval h.1 h.2 le_rfl (.of_forall fun _ => abs_nonneg _) (ii iW.abs))
  have G : ‖∫ t in (x - a)..x, 2 * m * (φ t * exp (-P t))‖ ≤ ∫ t in (x - a)..x, (φ t ^ 2 + m ^ 2) * exp K := by
    refine norm_integral_le_of_norm_le l (.of_forall fun t h => ?_) (ii (by fun_prop))
    have := D t ⟨h.1.le, h.2⟩
    have : 0 ≤ m := by positivity
    rw [norm_mul (2 * m), norm_of_nonneg (by positivity : 0 ≤ 2 * m), norm_mul, norm_of_nonneg (exp_pos _).le, ← mul_assoc]
    gcongr
    nlinarith [sq_abs (φ t), sq_nonneg (|φ t| - m), norm_eq_abs (φ t)]
  have I : ∫ t in (x - a)..x, E * ψ t ^ 2 ≤ a * (|E| * |ψ x| ^ 2) := by
    refine (integral_mono_on l (ii (by fun_prop)) (ii continuous_const) fun t _ => ?_).trans_eq (by rw [integral_const, sub_sub_cancel, smul_eq_mul])
    rw [← sq_abs (ψ t)]
    grw [le_abs_self E, M t]
  have J : m * (a * exp K) = |exp w - 1| * |ψ x| := div_mul_cancel₀ _ (by positivity)
  rw [integral_const_mul, B, integral_mul_const, integral_add (ii (by fun_prop)) (ii continuous_const), integral_const, A, sub_sub_cancel, smul_eq_mul,
    norm_mul (2 * m), norm_of_nonneg (by positivity : 0 ≤ 2 * m), norm_mul, norm_eq_abs, norm_eq_abs, abs_sub_comm 1] at G
  have N : m ^ 2 ≤ |E| * |ψ x| ^ 2 := by
    refine le_of_mul_le_mul_left (?_ : a * exp K * m ^ 2 ≤ a * exp K * _) (by positivity)
    linear_combination G + exp K * I + 2 * m * J
  rw [Q, one_mul, show exp (2 * K) = exp K ^ 2 by rw [← exp_nat_mul]; rfl, ← mul_pow, ← div_pow]
  refine le_of_mul_le_mul_right (?_ : _ * |ψ x| ^ 2 ≤ _) (by positivity)
  refine N.trans' (le_of_eq ?_)
  simp only [m]
  rw [← sq_abs, abs_div, abs_of_pos (by positivity : 0 < a * exp K)]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_208083.main := by
  intro a σ h s W i j
  have t E ψ (e : IsPeriodicEigenpair a σ W E ψ) : Q a σ W ≤ |E| := by
    obtain rfl | rfl := s
    · simpa using k h i j e
    · simpa [Q] using k (E := E) (ψ := ψ) h i.neg (fun x => by simp [j x]) (by simpa [IsPeriodicEigenpair, deriv.fun_neg] using e)
  have u (o : ∫ x in (0 : ℝ)..a, W x ≠ 0) : 0 < Q a σ W := by
    have : exp (σ * ∫ x in (0 : ℝ)..a, W x) - 1 ≠ 0 := by
      rw [sub_ne_zero, Ne, exp_eq_one_iff]
      obtain rfl | rfl := s <;> simpa using o
    positivity
  have v (n : ¬ ∃ ψ, IsPeriodicEigenpair a σ W 0 ψ) : ∫ x in (0 : ℝ)..a, W x ≠ 0 := fun o => by
    let P t := ∫ x in (0 : ℝ)..t, W x
    have p t : HasDerivAt P (W t) t := (i.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
    have q t : HasDerivAt (fun t => exp (σ * P t)) (σ * W t * exp (σ * P t)) t := by
      convert! ((p t).const_mul σ).exp using 1; ring
    refine n ⟨fun t => exp (σ * P t), ?_, fun t => ?_, ⟨0, (exp_pos _).ne'⟩, fun t => ?_⟩
    · refine (contDiff_const.mul ?_).exp
      rw [← one_add_one_eq_two, contDiff_succ_iff_deriv, funext fun t => (p t).deriv]
      exact ⟨fun t => (p t).differentiableAt, by simp, i⟩
    · have := j.intervalIntegral_add_eq t 0
      rw [zero_add, o] at this
      have : P (t + a) = P t := by
        simp only [P]
        rw [← integral_add_adjacent_intervals (i.continuous.intervalIntegrable 0 t) (i.continuous.intervalIntegrable t _), this, add_zero]
      simp only [this]
    · have r : HasDerivAt (fun t => σ * W t * exp (σ * P t)) _ t := ((i.differentiable one_ne_zero t).hasDerivAt.const_mul σ).mul (q t)
      rw [funext fun t => (q t).deriv, r.deriv]
      obtain rfl | rfl := s <;> ring
  exact ⟨⟨v, fun o ⟨ψ, e⟩ => (by simpa using t 0 ψ e : _ ≤ (0 : ℝ)).not_gt (u o)⟩, fun n E ψ e => ⟨u (v n), t E ψ e⟩⟩
