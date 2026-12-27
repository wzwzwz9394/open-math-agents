import OMAReductions.R_fewest_protons_nonconvex_electron_energies_R1_H2_R1_H2_R1

-- Step fewest-protons-nonconvex-electron-energies.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction fewest-protons-nonconvex-electron-energies.R1.H2.R1.H2.R1
-- Credit: @derek1403
-- 1/d <= 1/max(d, e) + e/(4 d^2), and Hardy's inequality bounds the integral of |f|^2/d^2 by four times
-- the squared gradient. Hardy is proved for the regularised weight 1/(d^2 + s) by integrating the field
-- u/(|u|^2 + s) by parts, then Fatou removes s. The first section repeats the Coulomb bounds from R1.H1.

open OMA.S_fewest_protons_nonconvex_electron_energies MeasureTheory Filter Topology

namespace FewestProtonsCap

variable {N : ℕ}

/-- Moving electron `i` in direction `a`. -/
noncomputable def dir (i : Fin N) (a : Fin 3) : Fin N → E3 :=
  Pi.single i (EuclideanSpace.single a (1 : ℝ))

noncomputable def w (i : Fin N) (c : (Fin N → E3) → E3) (d : ℝ) (x : Fin N → E3) : ℝ :=
  Real.sqrt (‖x i - c x‖ ^ 2 + d)

lemma w_pos (i : Fin N) (c : (Fin N → E3) → E3) {d : ℝ} (hd : 0 < d) (x : Fin N → E3) : 0 < w i c d x :=
  Real.sqrt_pos.mpr (by positivity)

lemma w_sq (i : Fin N) (c : (Fin N → E3) → E3) {d : ℝ} (hd : 0 < d) (x : Fin N → E3) :
    w i c d x ^ 2 = ‖x i - c x‖ ^ 2 + d := Real.sq_sqrt (by positivity)

lemma w_cont (i : Fin N) {c : (Fin N → E3) → E3} (cc : Continuous c) (d : ℝ) : Continuous (w i c d) := by
  unfold w; fun_prop

lemma sum_coord (i : Fin N) (c : (Fin N → E3) → E3) (x : Fin N → E3) :
    ∑ a : Fin 3, (x i a - c x a) ^ 2 = ‖x i - c x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

lemma line_field (i : Fin N) (a : Fin 3) (c : (Fin N → E3) → E3)
    (ci : ∀ x a (t : ℝ), c (x + t • dir i a) = c x) {d : ℝ} (hd : 0 < d) (x : Fin N → E3) :
    HasLineDerivAt ℝ (fun x : Fin N → E3 => (x i a - c x a) * (w i c d x)⁻¹)
      ((w i c d x)⁻¹ - (x i a - c x a) ^ 2 * (w i c d x)⁻¹ ^ 3) x (dir i a) := by
  have line (t : ℝ) : ‖(x + t • dir i a) i - c (x + t • dir i a)‖ ^ 2 =
      ‖x i - c x‖ ^ 2 + (2 * (x i a - c x a) * t + t ^ 2) := by
    rw [ci, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    fin_cases a <;> simp [dir, Fin.sum_univ_three] <;> ring
  have coord (t : ℝ) : (x + t • dir i a) i a - c (x + t • dir i a) a = (x i a - c x a) + t := by
    rw [ci]; simp [dir]; ring
  unfold HasLineDerivAt w
  simp only [line, coord]
  set p := x i a - c x a
  set q := ‖x i - c x‖ ^ 2
  have q0 : 0 < q + d := by positivity
  have h1 : HasDerivAt (fun t : ℝ => q + (2 * p * t + t ^ 2) + d) (2 * p) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * p)).add
      ((hasDerivAt_id (0 : ℝ)).pow 2)).const_add q).add_const d
    refine h.congr_deriv ?_
    simp
  have h2 := h1.sqrt (by simpa using q0.ne')
  have s0 : Real.sqrt (q + d) ≠ 0 := (Real.sqrt_pos.mpr q0).ne'
  have h3 := h2.inv (by simpa using s0)
  have h4 := ((hasDerivAt_id (0 : ℝ)).const_add p).mul h3
  refine h4.congr_deriv ?_
  simp only [Pi.inv_apply, id, mul_zero, zero_pow two_ne_zero, add_zero]
  field_simp
  ring

section
variable {f : (Fin N → E3) → ℂ}

lemma grad_cont (hf : ContDiff ℝ 1 f) (v : Fin N → E3) : Continuous fun x => fderiv ℝ f x v :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma int_sq (hf : Continuous f) (hc : HasCompactSupport f) : Integrable fun x => ‖f x‖ ^ 2 := by
  have h1 : Continuous fun x => ‖f x‖ ^ 2 := hf.norm.pow 2
  have h2 : HasCompactSupport fun x => ‖f x‖ ^ 2 :=
    hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  exact h1.integrable_of_hasCompactSupport h2

lemma int_grad (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin N) :
    Integrable fun x => ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2 :=
  integrable_finsetSum _ fun a _ => int_sq (grad_cont hf _) (hc.fderiv_apply (𝕜 := ℝ) _)

/-- The bound with regularised distance. -/
lemma regular (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin N) (c : (Fin N → E3) → E3)
    (cc : Continuous c) (ci : ∀ x a (t : ℝ), c (x + t • dir i a) = c x) {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    ∫ x, 2 * (‖f x‖ ^ 2 * (w i c d x)⁻¹) ≤
      e * (∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) + e⁻¹ * ∫ x, ‖f x‖ ^ 2 := by
  have wi : Continuous fun x => (w i c d x)⁻¹ :=
    (w_cont i cc d).inv₀ fun x => (w_pos i c hd x).ne'
  have xc (a : Fin 3) : Continuous fun x : Fin N → E3 => x i a - c x a := by fun_prop
  have gc : Continuous fun x => ‖f x‖ ^ 2 := hf.continuous.norm.pow 2
  have gs : HasCompactSupport fun x => ‖f x‖ ^ 2 :=
    hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  let G (a : Fin 3) (x : Fin N → E3) : ℝ := (x i a - c x a) * (w i c d x)⁻¹
  let G' (a : Fin 3) (x : Fin N → E3) : ℝ :=
    (w i c d x)⁻¹ - (x i a - c x a) ^ 2 * (w i c d x)⁻¹ ^ 3
  let g' (a : Fin 3) (x : Fin N → E3) : ℝ := 2 * inner ℝ (f x) (fderiv ℝ f x (dir i a))
  have Gc a : Continuous (G a) := (xc a).mul wi
  have Gc' a : Continuous (G' a) := wi.sub (((xc a).pow 2).mul (wi.pow 3))
  have gc' a : Continuous (g' a) :=
    continuous_const.mul (hf.continuous.inner (grad_cont hf _))
  have gs' a : HasCompactSupport (g' a) := by
    refine hc.mono fun x hx h => hx ?_
    simp [g', h]
  have I1 a : Integrable fun x => G' a x * ‖f x‖ ^ 2 :=
    ((Gc' a).mul gc).integrable_of_hasCompactSupport gs.mul_left
  have I2 a : Integrable fun x => G a x * g' a x :=
    ((Gc a).mul (gc' a)).integrable_of_hasCompactSupport (gs' a).mul_left
  have I2n a : Integrable fun x => -(G a x * g' a x) := (I2 a).neg
  have I3 a : Integrable fun x => G a x * ‖f x‖ ^ 2 :=
    ((Gc a).mul gc).integrable_of_hasCompactSupport gs.mul_left
  have parts a : ∫ x, G a x * g' a x = -∫ x, G' a x * ‖f x‖ ^ 2 := by
    refine integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (v := dir i a)
      (B := ContinuousLinearMap.mul ℝ ℝ) (I1 a) (I2 a) (I3 a)
      (fun x _ => line_field i a c ci hd x) (fun x _ => ?_)
    have h := ((hf.differentiable (by norm_num) x).hasFDerivAt.norm_sq).hasLineDerivAt (dir i a)
    convert h using 1
    simp [g']
    ring
  have Iw : Integrable fun x => 2 * (‖f x‖ ^ 2 * (w i c d x)⁻¹) :=
    ((gc.mul wi).integrable_of_hasCompactSupport gs.mul_right).const_mul 2
  calc ∫ x, 2 * (‖f x‖ ^ 2 * (w i c d x)⁻¹)
      ≤ ∫ x, ∑ a : Fin 3, G' a x * ‖f x‖ ^ 2 := by
        refine integral_mono Iw (integrable_finsetSum _ fun a _ => I1 a) fun x => ?_
        have wp := w_pos i c hd x
        have ws := w_sq i c hd x
        have sc := sum_coord i c x
        have key : 2 * (w i c d x)⁻¹ ≤ ∑ a : Fin 3, G' a x := by
          simp only [G', Finset.sum_sub_distrib, ← Finset.sum_mul, sc]
          have : ‖x i - c x‖ ^ 2 * (w i c d x)⁻¹ ^ 3 ≤ (w i c d x)⁻¹ := by
            have h : ‖x i - c x‖ ^ 2 ≤ w i c d x ^ 2 := by linarith
            calc _ ≤ w i c d x ^ 2 * (w i c d x)⁻¹ ^ 3 := by gcongr
              _ = _ := by field_simp
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          linarith
        dsimp only
        rw [← Finset.sum_mul]
        nlinarith [mul_le_mul_of_nonneg_right key (sq_nonneg ‖f x‖)]
    _ = ∫ x, ∑ a : Fin 3, -(G a x * g' a x) := by
        rw [integral_finsetSum _ fun a _ => I1 a, integral_finsetSum _ fun a _ => I2n a]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_neg, parts a, neg_neg]
    _ ≤ ∫ x, (e * (∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) + e⁻¹ * ‖f x‖ ^ 2) := by
        refine integral_mono (integrable_finsetSum _ fun a _ => I2n a)
          (((int_grad hf hc i).const_mul e).add ((int_sq hf.continuous hc).const_mul e⁻¹))
          fun x => ?_
        have wp := w_pos i c hd x
        have ws := w_sq i c hd x
        have sc := sum_coord i c x
        have each (a : Fin 3) : -(G a x * g' a x) ≤
            e * ‖fderiv ℝ f x (dir i a)‖ ^ 2 + e⁻¹ * ‖f x‖ ^ 2 * G a x ^ 2 := by
          have cs := abs_real_inner_le_norm (f x) (fderiv ℝ f x (dir i a))
          set A := ‖f x‖
          set B := ‖fderiv ℝ f x (dir i a)‖
          have h1 : -(G a x * g' a x) ≤ 2 * (|G a x| * (A * B)) := by
            calc _ ≤ |G a x * g' a x| := neg_le_abs _
              _ = 2 * (|G a x| * |inner ℝ (f x) (fderiv ℝ f x (dir i a))|) := by
                simp only [g', abs_mul, abs_two]; ring
              _ ≤ _ := by gcongr
          have h2 : 0 ≤ e⁻¹ * (e * B - |G a x| * A) ^ 2 := by positivity
          have h3 : e⁻¹ * (e * B - |G a x| * A) ^ 2 =
              e * B ^ 2 - 2 * (|G a x| * (A * B)) + e⁻¹ * A ^ 2 * |G a x| ^ 2 := by
            field_simp; ring
          rw [sq_abs] at h3
          linarith
        have total : ∑ a : Fin 3, G a x ^ 2 ≤ 1 := by
          simp only [G, mul_pow, ← Finset.sum_mul, sc]
          rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
          linarith
        calc _ ≤ ∑ a : Fin 3, (e * ‖fderiv ℝ f x (dir i a)‖ ^ 2 + e⁻¹ * ‖f x‖ ^ 2 * G a x ^ 2) :=
              Finset.sum_le_sum fun a _ => each a
          _ = e * (∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) +
              e⁻¹ * ‖f x‖ ^ 2 * ∑ a : Fin 3, G a x ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left total (show 0 ≤ e⁻¹ * ‖f x‖ ^ 2 by positivity)
            linarith
    _ = _ := by
        rw [integral_add ((int_grad hf hc i).const_mul e)
          ((int_sq hf.continuous hc).const_mul e⁻¹), integral_const_mul, integral_const_mul]

/-- The attraction to one nucleus is integrable and controlled by the kinetic energy. -/
lemma attraction (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin N) (c : (Fin N → E3) → E3)
    (cc : Continuous c) (ci : ∀ x a (t : ℝ), c (x + t • dir i a) = c x) {e : ℝ} (he : 0 < e) :
    (Integrable fun x => ‖f x‖ ^ 2 / dist (x i) (c x)) ∧
    2 * ∫ x, ‖f x‖ ^ 2 / dist (x i) (c x) ≤
      e * (∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) + e⁻¹ * ∫ x, ‖f x‖ ^ 2 := by
  set K := e * (∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) + e⁻¹ * ∫ x, ‖f x‖ ^ 2
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have dp n : 0 < d n := by positivity
  let F (n : ℕ) (x : Fin N → E3) : ℝ := 2 * (‖f x‖ ^ 2 * (w i c (d n) x)⁻¹)
  let L (x : Fin N → E3) : ℝ := 2 * (‖f x‖ ^ 2 / dist (x i) (c x))
  have Fn n x : 0 ≤ F n x := by
    have := w_pos i c (dp n) x
    positivity
  have Ln x : 0 ≤ L x := by positivity
  have Fc n : Continuous (F n) := continuous_const.mul ((hf.continuous.norm.pow 2).mul
    ((w_cont i cc (d n)).inv₀ fun x => (w_pos i c (dp n) x).ne'))
  have Fi n : Integrable (F n) := (Fc n).integrable_of_hasCompactSupport
    (hc.mono fun x hx h => hx (by simp [F, h]))
  have K0 : 0 ≤ K := (integral_nonneg (Fn 0)).trans (regular hf hc i c cc ci (dp 0) he)
  have Lm : Measurable L := by
    have h1 : Measurable fun x => ‖f x‖ ^ 2 := (hf.continuous.norm.pow 2).measurable
    have h2 : Measurable fun x : Fin N → E3 => dist (x i) (c x) :=
      ((continuous_apply i).dist cc).measurable
    exact (h1.div h2).const_mul 2
  have bound : ∫⁻ x, ENNReal.ofReal (L x) ≤ ENNReal.ofReal K := by
    calc _ ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal (F n x)) atTop := by
          refine lintegral_mono fun x => ?_
          by_cases h0 : dist (x i) (c x) = 0
          · simp [L, h0]
          · refine (Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)).ge
            have h1 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
            have h2 : Tendsto (fun n => w i c (d n) x) atTop (𝓝 (dist (x i) (c x))) := by
              have h3 := (h1.const_add (‖x i - c x‖ ^ 2)).sqrt
              rw [add_zero, Real.sqrt_sq (norm_nonneg _), ← dist_eq_norm] at h3
              exact h3
            exact ((h2.inv₀ h0).const_mul _).const_mul _
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x)) atTop :=
          lintegral_liminf_le fun n => (Fc n).measurable.ennreal_ofReal
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal K) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (Fi n) (Eventually.of_forall (Fn n))]
          exact ENNReal.ofReal_le_ofReal (regular hf hc i c cc ci (dp n) he)
      _ = _ := liminf_const _
  have Li : Integrable L := ⟨Lm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall Ln)).mpr
      (bound.trans_lt ENNReal.ofReal_lt_top)⟩
  constructor
  · have := Li.const_mul (1 / 2)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [L]; ring
  · rw [← integral_const_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal Li (Eventually.of_forall Ln)] at bound
    exact (ENNReal.ofReal_le_ofReal_iff K0).mp bound

/-- Hardy's inequality with regularised distance. -/
lemma hardy_regular (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin N) (c : E3)
    {d : ℝ} (hd : 0 < d) :
    ∫ x, ‖f x‖ ^ 2 * (‖x i - c‖ ^ 2 + d)⁻¹ ≤ 4 * ∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2 := by
  let ρ (x : Fin N → E3) : ℝ := (‖x i - c‖ ^ 2 + d)⁻¹
  have qp (x : Fin N → E3) : 0 < ‖x i - c‖ ^ 2 + d := by positivity
  have ρp x : 0 < ρ x := inv_pos.mpr (qp x)
  have wi : Continuous ρ := by
    refine Continuous.inv₀ (by fun_prop) fun x => (qp x).ne'
  have xc (a : Fin 3) : Continuous fun x : Fin N → E3 => x i a - c a := by fun_prop
  have gc : Continuous fun x => ‖f x‖ ^ 2 := hf.continuous.norm.pow 2
  have gs : HasCompactSupport fun x => ‖f x‖ ^ 2 :=
    hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  let G (a : Fin 3) (x : Fin N → E3) : ℝ := (x i a - c a) * ρ x
  let G' (a : Fin 3) (x : Fin N → E3) : ℝ := ρ x - 2 * (x i a - c a) ^ 2 * ρ x ^ 2
  let g' (a : Fin 3) (x : Fin N → E3) : ℝ := 2 * inner ℝ (f x) (fderiv ℝ f x (dir i a))
  have Gc a : Continuous (G a) := (xc a).mul wi
  have Gc' a : Continuous (G' a) := wi.sub ((continuous_const.mul ((xc a).pow 2)).mul (wi.pow 2))
  have gc' a : Continuous (g' a) :=
    continuous_const.mul (hf.continuous.inner (grad_cont hf _))
  have gs' a : HasCompactSupport (g' a) := by
    refine hc.mono fun x hx h => hx ?_
    simp [g', h]
  have I1 a : Integrable fun x => G' a x * ‖f x‖ ^ 2 :=
    ((Gc' a).mul gc).integrable_of_hasCompactSupport gs.mul_left
  have I2 a : Integrable fun x => G a x * g' a x :=
    ((Gc a).mul (gc' a)).integrable_of_hasCompactSupport (gs' a).mul_left
  have I2n a : Integrable fun x => -(G a x * g' a x) := (I2 a).neg
  have I3 a : Integrable fun x => G a x * ‖f x‖ ^ 2 :=
    ((Gc a).mul gc).integrable_of_hasCompactSupport gs.mul_left
  have field (a : Fin 3) (x : Fin N → E3) : HasLineDerivAt ℝ (G a) (G' a x) x (dir i a) := by
    have line (t : ℝ) : ‖(x + t • dir i a) i - c‖ ^ 2 =
        ‖x i - c‖ ^ 2 + (2 * (x i a - c a) * t + t ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      fin_cases a <;> simp [dir, Fin.sum_univ_three] <;> ring
    have coord (t : ℝ) : (x + t • dir i a) i a - c a = (x i a - c a) + t := by
      simp [dir]; ring
    unfold HasLineDerivAt
    simp only [G, G', ρ, line, coord]
    have q0 := qp x
    set p := x i a - c a
    set q := ‖x i - c‖ ^ 2
    have h1 : HasDerivAt (fun t : ℝ => q + (2 * p * t + t ^ 2) + d) (2 * p) 0 := by
      have h := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * p)).add
        ((hasDerivAt_id (0 : ℝ)).pow 2)).const_add q).add_const d
      refine h.congr_deriv ?_
      simp
    have h3 := h1.inv (by simpa using q0.ne')
    have h4 := ((hasDerivAt_id (0 : ℝ)).const_add p).mul h3
    refine h4.congr_deriv ?_
    simp only [Pi.inv_apply, id, mul_zero, zero_pow two_ne_zero, add_zero]
    field_simp
    ring
  have parts a : ∫ x, G a x * g' a x = -∫ x, G' a x * ‖f x‖ ^ 2 := by
    refine integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (v := dir i a)
      (B := ContinuousLinearMap.mul ℝ ℝ) (I1 a) (I2 a) (I3 a)
      (fun x _ => field a x) (fun x _ => ?_)
    have h := ((hf.differentiable (by norm_num) x).hasFDerivAt.norm_sq).hasLineDerivAt (dir i a)
    convert h using 1
    simp [g']
    ring
  have Iw : Integrable fun x => ‖f x‖ ^ 2 * ρ x :=
    (gc.mul wi).integrable_of_hasCompactSupport gs.mul_right
  have sc (x : Fin N → E3) : ∑ a : Fin 3, (x i a - c a) ^ 2 = ‖x i - c‖ ^ 2 :=
    sum_coord i (fun _ => c) x
  have qρ x : ‖x i - c‖ ^ 2 * ρ x ^ 2 ≤ ρ x := by
    have : ‖x i - c‖ ^ 2 * ρ x ≤ 1 := by
      simp only [ρ]
      rw [← div_eq_mul_inv, div_le_one (qp x)]
      linarith
    nlinarith [ρp x]
  have main : ∫ x, ‖f x‖ ^ 2 * ρ x ≤
      1 / 2 * (∫ x, ‖f x‖ ^ 2 * ρ x) + 2 * ∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2 := by
    calc ∫ x, ‖f x‖ ^ 2 * ρ x ≤ ∫ x, ∑ a : Fin 3, G' a x * ‖f x‖ ^ 2 := by
          refine integral_mono Iw (integrable_finsetSum _ fun a _ => I1 a) fun x => ?_
          have key : ρ x ≤ ∑ a : Fin 3, G' a x := by
            simp only [G', Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sc]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            have := qρ x
            linarith
          dsimp only
          rw [← Finset.sum_mul]
          linarith [mul_le_mul_of_nonneg_right key (sq_nonneg ‖f x‖)]
      _ = ∫ x, ∑ a : Fin 3, -(G a x * g' a x) := by
          rw [integral_finsetSum _ fun a _ => I1 a, integral_finsetSum _ fun a _ => I2n a]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [integral_neg, parts a, neg_neg]
      _ ≤ ∫ x, (1 / 2 * (‖f x‖ ^ 2 * ρ x) + 2 * ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) := by
          refine integral_mono (integrable_finsetSum _ fun a _ => I2n a)
            ((Iw.const_mul _).add ((int_grad hf hc i).const_mul 2)) fun x => ?_
          have each (a : Fin 3) : -(G a x * g' a x) ≤
              1 / 2 * ‖f x‖ ^ 2 * G a x ^ 2 + 2 * ‖fderiv ℝ f x (dir i a)‖ ^ 2 := by
            have cs := abs_real_inner_le_norm (f x) (fderiv ℝ f x (dir i a))
            set A := ‖f x‖
            set B := ‖fderiv ℝ f x (dir i a)‖
            have h1 : -(G a x * g' a x) ≤ 2 * (|G a x| * (A * B)) := by
              calc _ ≤ |G a x * g' a x| := neg_le_abs _
                _ = 2 * (|G a x| * |inner ℝ (f x) (fderiv ℝ f x (dir i a))|) := by
                  simp only [g', abs_mul, abs_two]; ring
                _ ≤ _ := by gcongr
            rw [← sq_abs (G a x)]
            nlinarith [sq_nonneg (|G a x| * A - 2 * B)]
          have total : ∑ a : Fin 3, G a x ^ 2 ≤ ρ x := by
            simp only [G, mul_pow, ← Finset.sum_mul, sc]
            exact qρ x
          calc _ ≤ ∑ a : Fin 3, (1 / 2 * ‖f x‖ ^ 2 * G a x ^ 2 + 2 * ‖fderiv ℝ f x (dir i a)‖ ^ 2) :=
                Finset.sum_le_sum fun a _ => each a
            _ = 1 / 2 * ‖f x‖ ^ 2 * (∑ a : Fin 3, G a x ^ 2) +
                2 * ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2 := by
                  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            _ ≤ _ := by
              have := mul_le_mul_of_nonneg_left total (show 0 ≤ 1 / 2 * ‖f x‖ ^ 2 by positivity)
              linarith
      _ = _ := by
          rw [integral_add (Iw.const_mul _) ((int_grad hf hc i).const_mul 2), integral_const_mul,
            integral_const_mul]
  change ∫ x, ‖f x‖ ^ 2 * ρ x ≤ _
  linarith

/-- Hardy's inequality. -/
lemma hardy (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin N) (c : E3) :
    (Integrable fun x => ‖f x‖ ^ 2 / dist (x i) c ^ 2) ∧
    ∫ x, ‖f x‖ ^ 2 / dist (x i) c ^ 2 ≤ 4 * ∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2 := by
  set K := 4 * ∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have dp n : 0 < d n := by positivity
  let F (n : ℕ) (x : Fin N → E3) : ℝ := ‖f x‖ ^ 2 * (‖x i - c‖ ^ 2 + d n)⁻¹
  let L (x : Fin N → E3) : ℝ := ‖f x‖ ^ 2 / dist (x i) c ^ 2
  have qp n (x : Fin N → E3) : 0 < ‖x i - c‖ ^ 2 + d n := by have := dp n; positivity
  have Fn n x : 0 ≤ F n x := by
    have := qp n x
    positivity
  have Ln x : 0 ≤ L x := by positivity
  have Fc n : Continuous (F n) := (hf.continuous.norm.pow 2).mul
    (Continuous.inv₀ (by fun_prop) fun x => (qp n x).ne')
  have Fi n : Integrable (F n) := (Fc n).integrable_of_hasCompactSupport
    (hc.mono fun x hx h => hx (by simp [F, h]))
  have K0 : 0 ≤ K := (integral_nonneg (Fn 0)).trans (hardy_regular hf hc i c (dp 0))
  have Lm : Measurable L := by
    have h1 : Measurable fun x => ‖f x‖ ^ 2 := (hf.continuous.norm.pow 2).measurable
    have h2 : Measurable fun x : Fin N → E3 => dist (x i) c ^ 2 :=
      (((continuous_apply i).dist continuous_const).pow 2).measurable
    exact h1.div h2
  have bound : ∫⁻ x, ENNReal.ofReal (L x) ≤ ENNReal.ofReal K := by
    calc _ ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal (F n x)) atTop := by
          refine lintegral_mono fun x => ?_
          by_cases h0 : dist (x i) c = 0
          · simp [L, h0]
          · refine (Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)).ge
            have h1 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
            have h2 : Tendsto (fun n => ‖x i - c‖ ^ 2 + d n) atTop (𝓝 (dist (x i) c ^ 2)) := by
              have h3 := h1.const_add (‖x i - c‖ ^ 2)
              rw [add_zero, ← dist_eq_norm] at h3
              exact h3
            exact (h2.inv₀ (pow_ne_zero 2 h0)).const_mul _
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x)) atTop :=
          lintegral_liminf_le fun n => (Fc n).measurable.ennreal_ofReal
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal K) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (Fi n) (Eventually.of_forall (Fn n))]
          exact ENNReal.ofReal_le_ofReal (hardy_regular hf hc i c (dp n))
      _ = _ := liminf_const _
  have Li : Integrable L := ⟨Lm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall Ln)).mpr
      (bound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨Li, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal Li (Eventually.of_forall Ln)] at bound
  exact (ENNReal.ofReal_le_ofReal_iff K0).mp bound

lemma coulomb_int (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {M n : ℕ} (R : Fin M → E3)
    (q : Fin n → Fin N) (hq : Function.Injective q) :
    Integrable fun x => coulomb (fun _ => (1 : ℝ)) R (fun j => x (q j)) * ‖f x‖ ^ 2 := by
  unfold coulomb
  simp only [add_mul, Finset.sum_mul]
  refine (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun m _ => ?_).add
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_)
  · refine (attraction hf hc (q i) (fun _ => R m) continuous_const (fun _ _ _ => rfl)
      one_pos).1.neg.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.neg_apply]; ring
  · by_cases h : i < j
    · simp only [if_pos h]
      have ne : q j ≠ q i := fun e => h.ne' (hq e)
      refine (attraction hf hc (q i) (fun x => x (q j)) (continuous_apply _) (fun x a t => ?_)
        one_pos).1.congr (Eventually.of_forall fun x => ?_)
      · simp [dir, ne]
      · dsimp only; ring
    · simp [if_neg h]

/-- The cell of side `h` that contains the electrons. -/
noncomputable def cell (h : ℝ) (x : Fin N → E3) : Fin N → Fin 3 → ℤ := fun i a => ⌊x i a / h⌋

lemma cell_meas (h : ℝ) : Measurable (cell (N := N) h) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun a => ?_
  refine Int.measurable_floor.comp (Continuous.measurable ?_)
  fun_prop

lemma cell_int (hf : Continuous f) (hc : HasCompactSupport f) (h : ℝ)
    (v : (Fin N → Fin 3 → ℤ) → ℝ) : Integrable fun x => v (cell h x) * ‖f x‖ ^ 2 := by
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall 0
  let m : ℤ := ⌈r / |h|⌉
  let box : Finset (Fin N → Fin 3 → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-m) m
  have inb x (hx : f x ≠ 0) : cell h x ∈ box := by
    have h1 := hr (subset_tsupport f hx)
    rw [mem_closedBall_zero_iff] at h1
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, cell]
    intro i a
    have h2 : |x i a / h| ≤ r / |h| := by
      rw [abs_div]
      have : |x i a| ≤ r := (PiLp.norm_apply_le (x i) a).trans ((norm_le_pi_norm x i).trans h1)
      gcongr
    have h3 := abs_le.mp (h2.trans (Int.le_ceil _))
    constructor
    · rw [Int.le_floor]; push_cast; exact h3.1
    · exact Int.cast_le.mp ((Int.floor_le (x i a / h)).trans h3.2)
  refine ((int_sq hf hc).const_mul (∑ k ∈ box, |v k|)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((Measurable.of_discrete (f := v)).comp (cell_meas h)).aestronglyMeasurable.mul
      (hf.norm.pow 2).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ ‖f x‖ ^ 2)]
    by_cases hx : f x = 0
    · simp [hx]
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact Finset.single_le_sum (f := fun k => |v k|) (fun _ _ => abs_nonneg _) (inb x hx)

lemma cap_point {d η : ℝ} (hd : 0 ≤ d) (hη : 0 < η) :
    -(1 / max d η) ≤ -(1 / d) + η / 2 * (1 / d ^ 2) := by
  rcases hd.eq_or_lt with h | h
  · subst h
    simp [hη.le]
  · rcases le_total η d with g | g
    · rw [max_eq_left g]
      have : 0 ≤ η / 2 * (1 / d ^ 2) := by positivity
      linarith
    · rw [max_eq_right g]
      have : -(1 / d) + η / 2 * (1 / d ^ 2) + 1 / η = (d ^ 2 + η ^ 2 / 2 - d * η) / (d ^ 2 * η) := by
        field_simp
        ring
      have h2 : 0 ≤ (d ^ 2 + η ^ 2 / 2 - d * η) / (d ^ 2 * η) := by
        refine div_nonneg ?_ (by positivity)
        nlinarith [sq_nonneg (d - η / 2), sq_nonneg η]
      linarith

lemma component {M : ℕ} (R : Fin M → E3) {η h : ℝ} (hη : 0 < η) (v : (Fin N → Fin 3 → ℤ) → ℝ)
    (hv : ∀ x : Fin N → E3, v (cell h x) ≤
      (∑ i, ∑ m, -(1 / max (dist (x i) (R m)) η)) +
        ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ x, v (cell h x) * ‖f x‖ ^ 2 ≤ (∫ x, coulomb (fun _ => (1 : ℝ)) R x * ‖f x‖ ^ 2) +
      4 * M * η * ∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2 := by
  have H i m := hardy hf hc i (R m)
  have Ic : Integrable fun x => coulomb (fun _ => (1 : ℝ)) R x * ‖f x‖ ^ 2 :=
    coulomb_int hf hc R id Function.injective_id
  have Ih : Integrable fun x => ∑ i, ∑ m, η / 2 * (‖f x‖ ^ 2 / dist (x i) (R m) ^ 2) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun m _ => (H i m).1.const_mul _
  have step : ∫ x, v (cell h x) * ‖f x‖ ^ 2 ≤ ∫ x, (coulomb (fun _ => (1 : ℝ)) R x * ‖f x‖ ^ 2 +
      ∑ i, ∑ m, η / 2 * (‖f x‖ ^ 2 / dist (x i) (R m) ^ 2)) := by
    refine integral_mono (cell_int hf.continuous hc h v) (Ic.add Ih) fun x => ?_
    have h1 : v (cell h x) ≤ coulomb (fun _ => (1 : ℝ)) R x +
        ∑ i, ∑ m, η / 2 * (1 / dist (x i) (R m) ^ 2) := by
      refine (hv x).trans ?_
      have : ∑ i, ∑ m, -(1 / max (dist (x i) (R m)) η) ≤ ∑ i, ∑ m, (-(1 / dist (x i) (R m)) +
          η / 2 * (1 / dist (x i) (R m) ^ 2)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun m _ => cap_point dist_nonneg hη
      simp only [Finset.sum_add_distrib] at this
      unfold coulomb
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖f x‖)
    refine h2.trans_eq ?_
    simp only [add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
  rw [integral_add Ic Ih] at step
  refine step.trans (add_le_add le_rfl ?_)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun m _ => (H i m).1.const_mul _,
    integral_const_mul, integral_finsetSum _ fun i _ => int_grad hf hc i, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun m _ => (H i m).1.const_mul _]
  calc _ ≤ ∑ _m : Fin M, η / 2 * (4 * ∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (H i m).2 (by positivity)
    _ = _ := by simp; ring

end

end FewestProtonsCap

open FewestProtonsCap in
theorem OMA.solution : OMA.R_fewest_protons_nonconvex_electron_energies_R1_H2_R1_H2_R1.H2 := by
  intro N M R η h v hη _ hv ψ hψ
  have key := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
    component R hη v hv (hψ.1 s).1 (hψ.1 s).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at key
  change ∑ s, ∫ x, v (cell h x) * ‖ψ s x‖ ^ 2 ≤ potential (fun _ => (1 : ℝ)) R ψ +
    4 * M * η * kinetic ψ at key
  change (1 - 4 * M * η) * kinetic ψ + ∑ s, ∫ x, v (cell h x) * ‖ψ s x‖ ^ 2 ≤ _
  linarith
