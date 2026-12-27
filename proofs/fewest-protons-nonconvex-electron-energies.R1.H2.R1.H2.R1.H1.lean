import OMAReductions.R_fewest_protons_nonconvex_electron_energies_R1_H2_R1_H2_R1

-- Step fewest-protons-nonconvex-electron-energies.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction fewest-protons-nonconvex-electron-energies.R1.H2.R1.H2.R1
-- Credit: @derek1403
-- Electrons are added one at a time. The new electron sits in a bump of radius r centred at distance rho + 2r,
-- where rho bounds the old support, and the product is antisymmetrized. Terms that put different electrons in
-- the bump have disjoint supports and the other terms coincide, so energy and norm are both multiplied by the
-- same constant. The first section repeats the Coulomb bounds from R1.H1 (integrability of the potential).

open OMA.S_fewest_protons_nonconvex_electron_energies MeasureTheory Filter Topology

namespace FewestProtonsPad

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

lemma coulomb_int (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {M : ℕ} (R : Fin M → E3) :
    Integrable fun x => coulomb (fun _ => (1 : ℝ)) R x * ‖f x‖ ^ 2 := by
  unfold coulomb
  simp only [add_mul, Finset.sum_mul]
  refine (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun m _ => ?_).add
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_)
  · refine (attraction hf hc i (fun _ => R m) continuous_const (fun _ _ _ => rfl)
      one_pos).1.neg.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.neg_apply]; ring
  · by_cases h : i < j
    · simp only [if_pos h]
      refine (attraction hf hc i (fun x => x j) (continuous_apply _) (fun x a t => ?_)
        one_pos).1.congr (Eventually.of_forall fun x => ?_)
      · simp [dir, h.ne']
      · dsimp only; ring
    · simp [if_neg h]

/-- The energy density of one spin component. -/
noncomputable def en {M : ℕ} (R : Fin M → E3) (f : (Fin N → E3) → ℂ) (x : Fin N → E3) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2 +
    coulomb (fun _ => (1 : ℝ)) R x * ‖f x‖ ^ 2

lemma kin_int (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable fun x => (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2 :=
  (integrable_finsetSum _ fun j _ => int_grad hf hc j).const_mul _

lemma en_int (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {M : ℕ} (R : Fin M → E3) :
    Integrable (en R f) := (kin_int hf hc).add (coulomb_int hf hc R)

lemma energy {M : ℕ} (R : Fin M → E3) {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ} (h : Admissible ψ) :
    kinetic ψ + potential (fun _ => (1 : ℝ)) R ψ = ∑ s, ∫ x, en R (ψ s) x := by
  unfold kinetic potential
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ =>
    (integral_add (kin_int (h.1 s).1 (h.1 s).2) (coulomb_int (h.1 s).1 (h.1 s).2 R)).symm

end

/-! ### The bump -/

lemma hasDerivAt_pos_sq (t : ℝ) : HasDerivAt (fun t : ℝ => (max t 0) ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    simp [max_eq_right (le_of_lt (Set.mem_Iio.mp hs))]
  · subst h
    have hO : (fun t : ℝ => (max t 0) ^ 2) =O[𝓝 0] fun t => ‖t - 0‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
      rw [sub_zero, one_mul, norm_pow, norm_pow, norm_norm]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self s) (abs_nonneg s)
    simpa using (hO.hasFDerivAt (by norm_num)).hasDerivAt
  · rw [max_eq_left h.le]
    refine ((hasDerivAt_pow 2 t).congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [Ioi_mem_nhds h] with s hs
    simp only [max_eq_left (le_of_lt (Set.mem_Ioi.mp hs))]

/-- `(1 - |y - c|² / r²)₊²`. -/
noncomputable def bump (c : E3) (r : ℝ) (y : E3) : ℝ := (max (1 - ‖y - c‖ ^ 2 / r ^ 2) 0) ^ 2

lemma bump_contDiff (c : E3) (r : ℝ) : ContDiff ℝ 1 (bump c r) := by
  have h1 : ContDiff ℝ 1 fun t : ℝ => (max t 0) ^ 2 := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hasDerivAt_pos_sq t).differentiableAt, ?_⟩
    rw [show deriv (fun t : ℝ => (max t 0) ^ 2) = fun t => 2 * max t 0 from
      funext fun t => (hasDerivAt_pos_sq t).deriv]
    fun_prop
  have h2 : ContDiff ℝ 1 fun y : E3 => 1 - ‖y - c‖ ^ 2 / r ^ 2 :=
    contDiff_const.sub (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _)
  exact h1.comp h2

lemma bump_deriv (c : E3) (r : ℝ) (y : E3) (a : Fin 3) :
    fderiv ℝ (bump c r) y (EuclideanSpace.single a 1) =
      2 * max (1 - ‖y - c‖ ^ 2 / r ^ 2) 0 * (-(2 * (y a - c a)) / r ^ 2) := by
  have h0 := (((bump_contDiff c r).differentiable (by norm_num) y).hasFDerivAt).hasLineDerivAt
    (EuclideanSpace.single a (1 : ℝ))
  refine h0.unique ?_
  have line (t : ℝ) : ‖y + t • EuclideanSpace.single a (1 : ℝ) - c‖ ^ 2 =
      ‖y - c‖ ^ 2 + (2 * (y a - c a) * t + t ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    fin_cases a <;> simp [Fin.sum_univ_three] <;> ring
  unfold HasLineDerivAt bump
  simp only [line]
  have h1 : HasDerivAt (fun t : ℝ => ‖y - c‖ ^ 2 + (2 * (y a - c a) * t + t ^ 2)) (2 * (y a - c a)) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * (y a - c a))).add
      ((hasDerivAt_id (0 : ℝ)).pow 2)).const_add (‖y - c‖ ^ 2)
    refine h.congr_deriv ?_
    simp
  have h2 := (h1.div_const (r ^ 2)).const_sub 1
  have h3 := (hasDerivAt_pos_sq (1 - (‖y - c‖ ^ 2 + (2 * (y a - c a) * 0 + 0 ^ 2)) / r ^ 2)).comp 0 h2
  refine h3.congr_deriv ?_
  simp
  ring

lemma bump_out {c : E3} {r : ℝ} (hr : 0 < r) {y : E3} (h : r ≤ ‖y - c‖) :
    max (1 - ‖y - c‖ ^ 2 / r ^ 2) 0 = 0 := by
  refine max_eq_right ?_
  have : 1 ≤ ‖y - c‖ ^ 2 / r ^ 2 := by
    rw [one_le_div (by positivity)]
    gcongr
  linarith

lemma bump_grad {c : E3} {r : ℝ} (hr : 0 < r) (y : E3) :
    1 / 2 * ∑ a : Fin 3, (fderiv ℝ (bump c r) y (EuclideanSpace.single a 1)) ^ 2 ≤
      Set.indicator (Metric.closedBall c r) (fun _ => 2 / r ^ 2) y := by
  have e : 1 / 2 * ∑ a : Fin 3, (fderiv ℝ (bump c r) y (EuclideanSpace.single a 1)) ^ 2 =
      8 * (max (1 - ‖y - c‖ ^ 2 / r ^ 2) 0) ^ 2 * (‖y - c‖ ^ 2 / r ^ 2) / r ^ 2 := by
    have n : ‖y - c‖ ^ 2 = ∑ a : Fin 3, (y a - c a) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    simp only [bump_deriv]
    set m := max (1 - ‖y - c‖ ^ 2 / r ^ 2) 0
    rw [n, Fin.sum_univ_three, Fin.sum_univ_three]
    field_simp
    ring
  rw [e]
  by_cases h : y ∈ Metric.closedBall c r
  · rw [Set.indicator_of_mem h]
    rw [Metric.mem_closedBall, dist_eq_norm] at h
    have t0 : 0 ≤ ‖y - c‖ ^ 2 / r ^ 2 := by positivity
    have t1 : ‖y - c‖ ^ 2 / r ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      gcongr
    rw [max_eq_left (by linarith)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    set t := ‖y - c‖ ^ 2 / r ^ 2
    have h1 : (1 - t) * t ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have h2 : 0 ≤ (1 - t) * t := mul_nonneg (by linarith) t0
    nlinarith
  · rw [Set.indicator_of_notMem h, bump_out hr (by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h; exact h.le)]
    simp

lemma bump_sq {c : E3} {r : ℝ} (hr : 0 < r) (y : E3) :
    Set.indicator (Metric.closedBall c (r / 2)) (fun _ => (1 / 4 : ℝ)) y ≤ bump c r y ^ 2 := by
  by_cases h : y ∈ Metric.closedBall c (r / 2)
  · rw [Set.indicator_of_mem h]
    rw [Metric.mem_closedBall, dist_eq_norm] at h
    have t1 : ‖y - c‖ ^ 2 / r ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (y - c)]
    unfold bump
    rw [max_eq_left (by linarith)]
    have h1 : (3 / 4 : ℝ) ≤ 1 - ‖y - c‖ ^ 2 / r ^ 2 := by linarith
    calc (1 / 4 : ℝ) ≤ ((3 / 4) ^ 2) ^ 2 := by norm_num
      _ ≤ _ := by gcongr
  · rw [Set.indicator_of_notMem h]
    positivity

lemma bump_compact (c : E3) {r : ℝ} (hr : 0 < r) : HasCompactSupport (bump c r) :=
  HasCompactSupport.intro (isCompact_closedBall c r) fun y hy => by
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
    simp [bump, bump_out hr hy.le]

lemma sq_int {u : E3 → ℝ} (hu : Continuous u) (hc : HasCompactSupport u) : Integrable fun y => u y ^ 2 := by
  have h1 : Continuous fun y => u y ^ 2 := hu.pow 2
  have h2 : HasCompactSupport fun y => u y ^ 2 := hc.comp_left (g := fun z : ℝ => z ^ 2) (by simp)
  exact h1.integrable_of_hasCompactSupport h2

/-- Kinetic energy and norm of the bump. -/
lemma bump_ratio (c : E3) {r : ℝ} (hr : 0 < r) : 0 < ∫ y, bump c r y ^ 2 ∧
    ∫ y, 1 / 2 * ∑ a : Fin 3, (fderiv ℝ (bump c r) y (EuclideanSpace.single a 1)) ^ 2 ≤
      100 / r ^ 2 * ∫ y, bump c r y ^ 2 := by
  set V := (volume (Metric.ball (0 : E3) 1)).toReal
  have V0 : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have vol {s : ℝ} (hs : 0 ≤ s) : volume.real (Metric.closedBall c s) = s ^ 3 * V := by
    rw [measureReal_def, Measure.addHaar_closedBall _ _ hs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [V]
  have cont := (bump_contDiff c r).continuous
  have dc a : Continuous fun y => fderiv ℝ (bump c r) y (EuclideanSpace.single a 1) :=
    ((bump_contDiff c r).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have ds a : HasCompactSupport fun y => fderiv ℝ (bump c r) y (EuclideanSpace.single a 1) :=
    (bump_compact c hr).fderiv_apply (𝕜 := ℝ) _
  have I1 : Integrable fun y => bump c r y ^ 2 := sq_int cont (bump_compact c hr)
  have ind (s d : ℝ) : Integrable (Set.indicator (Metric.closedBall c s) fun _ => d) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have low : 1 / 4 * ((r / 2) ^ 3 * V) ≤ ∫ y, bump c r y ^ 2 := by
    refine le_trans (le_of_eq ?_) (integral_mono (ind (r / 2) (1 / 4)) I1 fun y => bump_sq hr y)
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, vol (by positivity), smul_eq_mul]
    ring
  have up : ∫ y, 1 / 2 * ∑ a : Fin 3, (fderiv ℝ (bump c r) y (EuclideanSpace.single a 1)) ^ 2 ≤
      2 / r ^ 2 * (r ^ 3 * V) := by
    refine (integral_mono ?_ (ind r (2 / r ^ 2)) fun y => bump_grad hr y).trans (le_of_eq ?_)
    · refine (integrable_finsetSum _ fun a _ => ?_).const_mul _
      exact sq_int (dc a) (ds a)
    · rw [integral_indicator measurableSet_closedBall, setIntegral_const, vol hr.le, smul_eq_mul]
      ring
  refine ⟨lt_of_lt_of_le (by positivity) low, up.trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 100 / r ^ 2))
  have : 0 < r ^ 3 * V := by positivity
  have e : 100 / r ^ 2 * (1 / 4 * ((r / 2) ^ 3 * V)) = (100 / 32) / r ^ 2 * (r ^ 3 * V) := by ring
  rw [e]
  gcongr
  norm_num

/-! ### Adding one electron -/

section add
variable {m : ℕ}

def tl {α : Type*} (x : Fin (m + 1) → α) : Fin m → α := fun j => x j.succ

lemma split_int {G : E3 → ℝ} {H : (Fin m → E3) → ℝ} (hG : Integrable G) (hH : Integrable H) :
    Integrable (fun x : Fin (m + 1) → E3 => G (x 0) * H (tl x)) ∧
      ∫ x : Fin (m + 1) → E3, G (x 0) * H (tl x) = (∫ y, G y) * ∫ y, H y := by
  have mp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => E3) 0
  have e : (fun x : Fin (m + 1) → E3 => G (x 0) * H (tl x)) =
      (fun p : E3 × (Fin m → E3) => G p.1 * H p.2) ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E3) 0 := by
    funext x
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    exact Or.inl rfl
  rw [e]
  refine ⟨(mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr (hG.mul_prod hH), ?_⟩
  exact (mp.integral_comp (MeasurableEquiv.measurableEmbedding _) _).trans
    (integral_prod_mul G H)

/-- A new electron with spin `0` in the state `g`, next to the state `ψ`. -/
noncomputable def join (g : E3 → ℝ) (ψ : (Fin m → Fin 2) → (Fin m → E3) → ℂ)
    (s : Fin (m + 1) → Fin 2) (x : Fin (m + 1) → E3) : ℂ :=
  if s 0 = 0 then (g (x 0) : ℂ) * ψ (tl s) (tl x) else 0

variable {g : E3 → ℝ} {ψ : (Fin m → Fin 2) → (Fin m → E3) → ℂ}

lemma join_contDiff (hg : ContDiff ℝ 1 g) (hψ : Admissible ψ) (s) : ContDiff ℝ 1 (join g ψ s) := by
  unfold join
  by_cases h : s 0 = 0
  · simp only [h, if_true]
    have h1 : ContDiff ℝ 1 fun x : Fin (m + 1) → E3 => (g (x 0) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (hg.comp (contDiff_apply ℝ E3 0))
    have h2 : ContDiff ℝ 1 fun x : Fin (m + 1) → E3 => tl x :=
      contDiff_pi.mpr fun j => contDiff_apply ℝ E3 j.succ
    exact h1.mul ((hψ.1 _).1.comp h2)
  · simp only [h, if_false]
    exact contDiff_const

lemma join_grad0 (hg : ContDiff ℝ 1 g) (hψ : Admissible ψ) (s) (hs : s 0 = 0) (x) (a : Fin 3) :
    fderiv ℝ (join g ψ s) x (dir 0 a) =
      (fderiv ℝ g (x 0) (EuclideanSpace.single a 1) : ℂ) * ψ (tl s) (tl x) := by
  have h0 := (((join_contDiff hg hψ s).differentiable (by norm_num) x).hasFDerivAt).hasLineDerivAt (dir 0 a)
  refine h0.unique ?_
  have h1 := ((hg.differentiable (by norm_num) (x 0)).hasFDerivAt).hasLineDerivAt
    (EuclideanSpace.single a (1 : ℝ))
  have e (t : ℝ) : join g ψ s (x + t • dir 0 a) =
      (g (x 0 + t • EuclideanSpace.single a (1 : ℝ)) : ℂ) * ψ (tl s) (tl x) := by
    have e1 : (x + t • dir (0 : Fin (m + 1)) a) 0 = x 0 + t • EuclideanSpace.single a (1 : ℝ) := by
      simp [dir]
    have e2 : tl (x + t • dir (0 : Fin (m + 1)) a) = tl x := by
      funext j; simp [tl, dir]
    simp only [join, hs, if_true, e1, e2]
  unfold HasLineDerivAt at h1 ⊢
  simp only [e]
  exact h1.ofReal_comp.mul_const _

lemma join_grad (hg : ContDiff ℝ 1 g) (hψ : Admissible ψ) (s) (hs : s 0 = 0) (x) (j : Fin m) (a : Fin 3) :
    fderiv ℝ (join g ψ s) x (dir j.succ a) = (g (x 0) : ℂ) * fderiv ℝ (ψ (tl s)) (tl x) (dir j a) := by
  have h0 := (((join_contDiff hg hψ s).differentiable (by norm_num) x).hasFDerivAt).hasLineDerivAt
    (dir j.succ a)
  refine h0.unique ?_
  have h1 := (((hψ.1 (tl s)).1.differentiable (by norm_num) (tl x)).hasFDerivAt).hasLineDerivAt (dir j a)
  have e (t : ℝ) : join g ψ s (x + t • dir j.succ a) =
      (g (x 0) : ℂ) * ψ (tl s) (tl x + t • dir j a) := by
    have e1 : (x + t • dir j.succ a) 0 = x 0 := by
      simp [dir]
    have e2 : tl (x + t • dir j.succ a) = tl x + t • dir j a := by
      funext i
      by_cases h : i = j
      · subst h; simp [tl, dir]
      · simp [tl, dir, h]
    simp only [join, hs, if_true, e1, e2]
  unfold HasLineDerivAt at h1 ⊢
  simp only [e]
  exact h1.const_mul _

lemma join_perm (hψ : Admissible ψ) (e : Equiv.Perm (Fin m)) (s x) :
    join g ψ (s ∘ Equiv.Perm.decomposeFin.symm (0, e)) (x ∘ Equiv.Perm.decomposeFin.symm (0, e)) =
      ((Equiv.Perm.sign e : ℤ) : ℂ) * join g ψ s x := by
  have t {α : Type} (y : Fin (m + 1) → α) :
      tl (y ∘ Equiv.Perm.decomposeFin.symm (0, e)) = tl y ∘ e := by
    funext j; simp [tl]
  have z : Equiv.Perm.decomposeFin.symm (0, e) 0 = 0 := by simp
  unfold join
  simp only [Function.comp_apply, z, t, hψ.2]
  split_ifs <;> ring

lemma coulomb_add {M : ℕ} (R : Fin M → E3) {r : ℝ} (hr : 0 < r) (x : Fin (m + 1) → E3)
    (hx : ∀ j : Fin m, r ≤ dist (x 0) (x j.succ)) :
    coulomb (fun _ => (1 : ℝ)) R x ≤ coulomb (fun _ => (1 : ℝ)) R (tl x) + m / r := by
  unfold coulomb
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (n := m) (f := fun i => ∑ j, if i < j then 1 / dist (x i) (x j) else 0)]
  simp only [Fin.sum_univ_succ (n := m) (f := fun j => if _ < j then _ else _)]
  simp only [Fin.succ_lt_succ_iff, lt_irrefl, if_false, Fin.succ_pos, if_true, Fin.not_lt_zero, zero_add]
  have h1 : ∑ k : Fin M, -((1 : ℝ) / dist (x 0) (R k)) ≤ 0 :=
    Finset.sum_nonpos fun k _ => neg_nonpos.mpr (by positivity)
  have h2 : ∑ j : Fin m, 1 / dist (x 0) (x j.succ) ≤ m / r := by
    calc _ ≤ ∑ _j : Fin m, 1 / r := Finset.sum_le_sum fun j _ => by
          have := hx j
          gcongr
      _ = _ := by simp; ring
  unfold tl
  linarith

lemma sum_spin (G : (Fin (m + 1) → Fin 2) → ℝ) (h0 : ∀ s, s 0 ≠ 0 → G s = 0) :
    ∑ s, G s = ∑ t : Fin m → Fin 2, G (Fin.cons 0 t) := by
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin 2).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  have : ∑ t, G ((Fin.consEquiv fun _ : Fin (m + 1) => Fin 2) (1, t)) = 0 :=
    Finset.sum_eq_zero fun t _ => h0 _ (by simp [Fin.consEquiv])
  rw [this, add_zero]
  rfl

end add

/-! ### Antisymmetrization -/

section anti
variable {m : ℕ}

/-- Number of permutations that fix `0`. -/
def q (m : ℕ) : ℕ := (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) => σ 0 = 0).card

lemma q_pos : 0 < q m := Finset.card_pos.mpr ⟨1, by simp⟩

lemma q_eq (i : Fin (m + 1)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) => σ 0 = i).card = q m := by
  refine Finset.card_equiv (Equiv.mulLeft (Equiv.swap 0 i)) fun σ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft, Equiv.Perm.mul_apply]
  constructor
  · intro h; rw [h, Equiv.swap_apply_right]
  · intro h
    have := congrArg (Equiv.swap 0 i) h
    simpa using this

lemma fixed_rest {σ τ : Equiv.Perm (Fin (m + 1))} (h : σ 0 = τ 0) :
    ∃ e, τ = σ * Equiv.Perm.decomposeFin.symm (0, e) := by
  obtain ⟨⟨p, e⟩, hp⟩ := Equiv.Perm.decomposeFin.symm.surjective (σ⁻¹ * τ)
  have h0 : (σ⁻¹ * τ) 0 = 0 := by rw [Equiv.Perm.mul_apply, ← h]; simp
  rw [← hp, Equiv.Perm.decomposeFin_symm_apply_zero] at h0
  subst h0
  exact ⟨e, by rw [hp]; group⟩

lemma alg (b : Equiv.Perm (Fin (m + 1)) → ℂ)
    (h1 : ∀ σ τ, σ 0 = τ 0 → b σ = b τ) (h2 : ∀ σ τ, σ 0 ≠ τ 0 → b σ = 0 ∨ b τ = 0) :
    ‖∑ σ, b σ‖ ^ 2 = q m * ∑ σ, ‖b σ‖ ^ 2 := by
  by_cases h : ∀ σ, b σ = 0
  · simp [h]
  · push Not at h
    obtain ⟨σ₀, h0⟩ := h
    have e (σ) : b σ = if σ 0 = σ₀ 0 then b σ₀ else 0 := by
      split_ifs with h
      · exact h1 _ _ h
      · exact (h2 _ _ h).resolve_right h0
    have e1 : ∑ σ, b σ = q m * b σ₀ := by
      rw [Finset.sum_congr rfl fun σ _ => e σ, ← Finset.sum_filter, Finset.sum_const, q_eq, nsmul_eq_mul]
    have e2 : ∑ σ, ‖b σ‖ ^ 2 = q m * ‖b σ₀‖ ^ 2 := by
      have e3 (σ) : ‖b σ‖ ^ 2 = if σ 0 = σ₀ 0 then ‖b σ₀‖ ^ 2 else 0 := by
        rw [e σ]; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun σ _ => e3 σ, ← Finset.sum_filter, Finset.sum_const, q_eq, nsmul_eq_mul]
    rw [e1, e2, norm_mul, mul_pow, Complex.norm_natCast]
    ring

variable {n : ℕ}

lemma perm_mp (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → E3 => x ∘ σ) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin n => E3) σ.symm
  have e : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n => E3) σ.symm) = fun x : Fin n → E3 => x ∘ σ := ?_
  · rw [e] at h; exact h
  funext w i
  obtain ⟨j, rfl⟩ := σ.symm.surjective i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  simp

lemma perm_emb (σ : Equiv.Perm (Fin n)) : MeasurableEmbedding fun x : Fin n → E3 => x ∘ σ := by
  have : (fun x : Fin n → E3 => x ∘ σ) = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n => E3) σ.symm) := by
    funext w i
    obtain ⟨j, rfl⟩ := σ.symm.surjective i
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    simp
  rw [this]
  exact MeasurableEquiv.measurableEmbedding _

lemma sum_perm (σ : Equiv.Perm (Fin n)) (F : (Fin n → Fin 2) → (Fin n → E3) → ℝ) :
    ∑ s, ∫ x, F (s ∘ σ) (x ∘ σ) = ∑ s, ∫ x, F s x := by
  have e (s) : ∫ x : Fin n → E3, F (s ∘ σ) (x ∘ σ) = ∫ x, F (s ∘ σ) x :=
    (perm_mp σ).integral_comp (perm_emb σ) (F (s ∘ σ))
  simp only [e]
  exact (Equiv.arrowCongr σ.symm (Equiv.refl (Fin 2))).sum_comp fun s => ∫ x, F s x

lemma coulomb_perm {M : ℕ} (R : Fin M → E3) (σ : Equiv.Perm (Fin n)) (x : Fin n → E3) :
    coulomb (fun _ => (1 : ℝ)) R (x ∘ σ) = coulomb (fun _ => (1 : ℝ)) R x := by
  have two (y : Fin n → E3) : ∑ i, ∑ j, (if i ≠ j then 1 / dist (y i) (y j) else 0) =
      2 * ∑ i, ∑ j, if i < j then 1 / dist (y i) (y j) else 0 := by
    have h1 : ∑ i, ∑ j, (if j < i then 1 / dist (y i) (y j) else 0) =
        ∑ i, ∑ j, if i < j then 1 / dist (y i) (y j) else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [dist_comm]
    rw [two_mul]
    nth_rewrite 2 [← h1]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have inv : ∑ i, ∑ j, (if i ≠ j then 1 / dist ((x ∘ σ) i) ((x ∘ σ) j) else 0) =
      ∑ i, ∑ j, if i ≠ j then 1 / dist (x i) (x j) else 0 := by
    rw [← Equiv.sum_comp σ fun i => ∑ j, if i ≠ j then 1 / dist (x i) (x j) else 0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ fun j => if σ i ≠ j then 1 / dist (x (σ i)) (x j) else 0]
    exact Finset.sum_congr rfl fun j _ => by simp
  rw [two, two] at inv
  unfold coulomb
  have att : ∑ i, ∑ k, -((1 : ℝ) / dist ((x ∘ σ) i) (R k)) = ∑ i, ∑ k, -(1 / dist (x i) (R k)) :=
    Equiv.sum_comp σ fun i => ∑ k, -((1 : ℝ) / dist (x i) (R k))
  rw [att]
  linarith

/-- One term of the antisymmetrization. -/
noncomputable def term (Φ : (Fin n → Fin 2) → (Fin n → E3) → ℂ) (σ : Equiv.Perm (Fin n))
    (s : Fin n → Fin 2) (x : Fin n → E3) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) * Φ (s ∘ σ) (x ∘ σ)

lemma sign_norm (σ : Equiv.Perm (Fin n)) : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

variable {Φ : (Fin n → Fin 2) → (Fin n → E3) → ℂ}

lemma comp_contDiff (σ : Equiv.Perm (Fin n)) : ContDiff ℝ 1 fun x : Fin n → E3 => x ∘ σ :=
  contDiff_pi.mpr fun j => contDiff_apply ℝ E3 (σ j)

lemma term_contDiff (h : ∀ s, ContDiff ℝ 1 (Φ s)) (σ s) : ContDiff ℝ 1 (term Φ σ s) :=
  contDiff_const.mul ((h _).comp (comp_contDiff σ))

lemma term_compact (h : ∀ s, HasCompactSupport (Φ s)) (σ s) : HasCompactSupport (term Φ σ s) := by
  have h1 : HasCompactSupport fun x : Fin n → E3 => Φ (s ∘ σ) (x ∘ σ) :=
    (h (s ∘ σ)).comp_homeomorph (Homeomorph.piCongrLeft (Y := fun _ : Fin n => E3) σ.symm) |> fun k => by
      convert k using 1
      funext x
      simp only [Function.comp_apply]
      congr 1
      funext i
      obtain ⟨j, rfl⟩ := σ.symm.surjective i
      change _ = Equiv.piCongrLeft (fun _ : Fin n => E3) σ.symm x (σ.symm j)
      rw [Equiv.piCongrLeft_apply_apply]
      simp
  exact h1.mul_left

lemma term_grad (h : ∀ s, ContDiff ℝ 1 (Φ s)) (σ s) (x) (i : Fin n) (a : Fin 3) :
    fderiv ℝ (term Φ σ s) x (dir (σ i) a) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * fderiv ℝ (Φ (s ∘ σ)) (x ∘ σ) (dir i a) := by
  have h0 := (((term_contDiff h σ s).differentiable (by norm_num) x).hasFDerivAt).hasLineDerivAt (dir (σ i) a)
  refine h0.unique ?_
  have h1 := (((h (s ∘ σ)).differentiable (by norm_num) (x ∘ σ)).hasFDerivAt).hasLineDerivAt (dir i a)
  have e (t : ℝ) : term Φ σ s (x + t • dir (σ i) a) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * Φ (s ∘ σ) (x ∘ σ + t • dir i a) := by
    have : (x + t • dir (σ i) a) ∘ σ = x ∘ σ + t • dir i a := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [dir]
      · simp [dir, hj]
    simp only [term, this]
  unfold HasLineDerivAt at h1 ⊢
  simp only [e]
  exact h1.const_mul _

lemma term_en (h : ∀ s, ContDiff ℝ 1 (Φ s)) {M : ℕ} (R : Fin M → E3) (σ s x) :
    en R (term Φ σ s) x = en R (Φ (s ∘ σ)) (x ∘ σ) := by
  unfold en
  rw [← Equiv.sum_comp σ fun i => ∑ a : Fin 3, ‖fderiv ℝ (term Φ σ s) x (dir i a)‖ ^ 2]
  simp only [term_grad h, norm_mul, sign_norm, one_mul, coulomb_perm]
  simp only [term, norm_mul, sign_norm, one_mul]

/-- The antisymmetrization. -/
noncomputable def anti (Φ : (Fin n → Fin 2) → (Fin n → E3) → ℂ) (s : Fin n → Fin 2) (x : Fin n → E3) : ℂ :=
  ∑ σ, term Φ σ s x

lemma anti_admissible (h1 : ∀ s, ContDiff ℝ 1 (Φ s)) (h2 : ∀ s, HasCompactSupport (Φ s)) :
    Admissible (anti Φ) := by
  refine ⟨fun s => ⟨ContDiff.sum fun σ _ => term_contDiff h1 σ s, ?_⟩, fun π s x => ?_⟩
  · have : anti Φ s = ∑ σ, term Φ σ s := by funext x; simp [anti]
    rw [this]
    exact HasCompactSupport.finset_sum fun σ _ => term_compact h2 σ s
  · unfold anti
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => ?_
    simp only [term, Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Equiv.Perm.coe_mul, ← Function.comp_assoc]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

end anti

set_option maxHeartbeats 800000 in
/-- One more electron, far from the others, costs at most `100 / r² + m / r`. -/
lemma add_one {m M : ℕ} (R : Fin M → E3) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ)
    {ψ : (Fin m → Fin 2) → (Fin m → E3) → ℂ} (ha : Admissible ψ) (hn : normSq ψ ≠ 0)
    (hs : ∀ s x, (∃ i, ρ < ‖x i‖) → ψ s x = 0) :
    ∃ Ψ : (Fin (m + 1) → Fin 2) → (Fin (m + 1) → E3) → ℂ, Admissible Ψ ∧ normSq Ψ ≠ 0 ∧
      (∀ s x, (∃ i, ρ + 3 * r < ‖x i‖) → Ψ s x = 0) ∧
      (kinetic Ψ + potential (fun _ => (1 : ℝ)) R Ψ) / normSq Ψ ≤
        (kinetic ψ + potential (fun _ => (1 : ℝ)) R ψ) / normSq ψ + (100 / r ^ 2 + m / r) := by
  let c : E3 := EuclideanSpace.single 0 (ρ + 2 * r)
  have cn : ‖c‖ = ρ + 2 * r := by
    simp only [c, PiLp.norm_single]
    exact Real.norm_of_nonneg (by positivity)
  let g := bump c r
  have g1 : ContDiff ℝ 1 g := bump_contDiff c r
  have g2 : HasCompactSupport g := bump_compact c hr
  let Φ := join g ψ
  have f1 : ∀ s, ContDiff ℝ 1 (Φ s) := join_contDiff g1 ha
  -- where the joint state and its derivatives live
  let D : Set (Fin (m + 1) → E3) := {x | ‖x 0 - c‖ ≤ r ∧ ∀ j : Fin m, ‖x j.succ‖ ≤ ρ}
  have Dc : IsClosed D := by
    have e : D = {x | ‖x 0 - c‖ ≤ r} ∩ ⋂ j : Fin m, {x | ‖x j.succ‖ ≤ ρ} := by
      ext x; simp [D]
    rw [e]
    exact (isClosed_le (((continuous_apply (0 : Fin (m + 1))).sub continuous_const).norm)
      continuous_const).inter (isClosed_iInter fun j =>
        isClosed_le (continuous_apply (Fin.succ j)).norm continuous_const)
  have sup s x (h : Φ s x ≠ 0) : x ∈ D := by
    constructor
    · by_contra hlt
      refine h ?_
      have : g (x 0) = 0 := by simp [g, bump, bump_out hr (not_le.mp hlt).le]
      simp [Φ, join, this]
    · intro j
      by_contra hlt
      refine h ?_
      have : ψ (tl s) (tl x) = 0 := hs _ _ ⟨j, not_le.mp hlt⟩
      simp [Φ, join, this]
  have sup' s x v (h : fderiv ℝ (Φ s) x v ≠ 0) : x ∈ D := by
    have h1 : fderiv ℝ (Φ s) x ≠ 0 := fun e => h (by simp [e])
    exact closure_minimal (fun y hy => sup s y hy) Dc (support_fderiv_subset ℝ h1)
  have Dn {x} (hx : x ∈ D) (i) : ‖x i‖ ≤ ρ + 3 * r := by
    refine Fin.cases ?_ (fun j => (hx.2 j).trans (by linarith)) i
    have := norm_sub_norm_le (x 0) c
    linarith [hx.1]
  have Dd {x} (hx : x ∈ D) (j : Fin m) : r ≤ dist (x 0) (x j.succ) := by
    have h1 := norm_sub_norm_le c (x 0)
    have h2 := norm_sub_norm_le (x 0) (x j.succ)
    rw [norm_sub_rev] at h1
    rw [dist_eq_norm]
    linarith [hx.1, hx.2 j]
  have f2 s : HasCompactSupport (Φ s) := by
    refine HasCompactSupport.intro (isCompact_univ_pi fun _ : Fin (m + 1) =>
      isCompact_closedBall (0 : E3) (ρ + 3 * r)) fun x hx => ?_
    by_contra h
    exact hx fun i _ => by simpa using Dn (sup s x h) i
  -- terms with different positions of the new electron have disjoint supports
  have sep {σ τ : Equiv.Perm (Fin (m + 1))} (h : σ 0 ≠ τ 0) {x : Fin (m + 1) → E3}
      (h1 : x ∘ σ ∈ D) (h2 : x ∘ τ ∈ D) : False := by
    obtain ⟨j, hj⟩ : ∃ j : Fin m, σ j.succ = τ 0 := by
      have h3 : σ.symm (τ 0) ≠ 0 := fun e => h (σ.symm_apply_eq.mp e).symm
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr h3
      exact ⟨j, by rw [hj]; simp⟩
    have a1 := h1.2 j
    have a2 := h2.1
    simp only [Function.comp_apply, hj] at a1 a2
    have := norm_sub_norm_le c (x (τ 0))
    rw [norm_sub_rev] at this
    linarith
  have same {σ τ : Equiv.Perm (Fin (m + 1))} (h : σ 0 = τ 0) (s) : term Φ σ s = term Φ τ s := by
    obtain ⟨e, rfl⟩ := fixed_rest h
    funext x
    have h1 := join_perm (g := g) ha e (s ∘ σ) (x ∘ σ)
    simp only [term, Equiv.Perm.coe_mul, ← Function.comp_assoc, Φ, h1, Equiv.Perm.sign_mul]
    have h2 : Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (0, e)) = Equiv.Perm.sign e := by simp
    rw [h2]
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]
  have pn s x : ‖anti Φ s x‖ ^ 2 = q m * ∑ σ, ‖term Φ σ s x‖ ^ 2 := by
    refine alg _ (fun σ τ h => by rw [same h]) fun σ τ h => ?_
    by_contra hne
    push Not at hne
    exact sep h (sup _ _ (right_ne_zero_of_mul hne.1)) (sup _ _ (right_ne_zero_of_mul hne.2))
  have pg s x i a : ‖fderiv ℝ (anti Φ s) x (dir i a)‖ ^ 2 =
      q m * ∑ σ, ‖fderiv ℝ (term Φ σ s) x (dir i a)‖ ^ 2 := by
    have e : fderiv ℝ (anti Φ s) x (dir i a) = ∑ σ, fderiv ℝ (term Φ σ s) x (dir i a) := by
      have h := HasFDerivAt.fun_sum (u := Finset.univ) fun σ (_ : σ ∈ Finset.univ) =>
        ((term_contDiff f1 σ s).differentiable (by norm_num) x).hasFDerivAt
      have h2 : fderiv ℝ (anti Φ s) x = _ := h.fderiv
      rw [h2]; simp
    rw [e]
    refine alg _ (fun σ τ h => by rw [same h]) fun σ τ h => ?_
    by_contra hne
    push Not at hne
    have k (σ : Equiv.Perm (Fin (m + 1))) (h : fderiv ℝ (term Φ σ s) x (dir i a) ≠ 0) : x ∘ σ ∈ D := by
      obtain ⟨j, rfl⟩ := σ.surjective i
      rw [term_grad f1] at h
      exact sup' _ _ _ (right_ne_zero_of_mul h)
    exact sep h (k σ hne.1) (k τ hne.2)
  have pe s x : en R (anti Φ s) x = q m * ∑ σ, en R (term Φ σ s) x := by
    unfold en
    simp only [pn, pg]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have : ∑ σ, ∑ i, ∑ a : Fin 3, ‖fderiv ℝ (term Φ σ s) x (dir i a)‖ ^ 2 =
        ∑ i, ∑ a : Fin 3, ∑ σ, ‖fderiv ℝ (term Φ σ s) x (dir i a)‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [this]
    simp only [← Finset.mul_sum]
    ring
  set Q : ℝ := q m * Fintype.card (Equiv.Perm (Fin (m + 1)))
  have Q0 : 0 < Q := mul_pos (Nat.cast_pos.mpr q_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have A := anti_admissible f1 f2
  have total (F : ((Fin (m + 1) → E3) → ℂ) → (Fin (m + 1) → E3) → ℝ)
      (hi : ∀ σ s, Integrable (F (term Φ σ s)))
      (hp : ∀ s x, F (anti Φ s) x = q m * ∑ σ, F (term Φ σ s) x)
      (ht : ∀ σ s x, F (term Φ σ s) x = F (Φ (s ∘ σ)) (x ∘ σ)) :
      ∑ s, ∫ x, F (anti Φ s) x = Q * ∑ s, ∫ x, F (Φ s) x := by
    simp only [hp]
    have e (s) : ∫ x, (q m : ℝ) * ∑ σ, F (term Φ σ s) x = q m * ∑ σ, ∫ x, F (term Φ σ s) x := by
      rw [integral_const_mul, integral_finsetSum _ fun σ _ => hi σ s]
    simp only [e]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [ht, sum_perm _ fun s x => F (Φ s) x]
    simp [Q]
    ring
  have Ntot : normSq (anti Φ) = Q * normSq Φ :=
    total (fun f x => ‖f x‖ ^ 2) (fun σ s => int_sq (term_contDiff f1 σ s).continuous (term_compact f2 σ s))
      pn fun σ s x => by
        change ‖_ * _‖ ^ 2 = _
        rw [norm_mul, sign_norm, one_mul]
  have Etot : ∑ s, ∫ x, en R (anti Φ s) x = Q * ∑ s, ∫ x, en R (Φ s) x :=
    total (en R) (fun σ s => en_int (term_contDiff f1 σ s) (term_compact f2 σ s) R) pe
      fun σ s x => term_en f1 R σ s x
  -- the joint state
  obtain ⟨n0, kb⟩ := bump_ratio c hr
  set ng := ∫ y, g y ^ 2
  have Ig : Integrable fun y => g y ^ 2 := sq_int g1.continuous g2
  have Ik : Integrable fun y => 1 / 2 * ∑ a : Fin 3, (fderiv ℝ g y (EuclideanSpace.single a 1)) ^ 2 := by
    refine (integrable_finsetSum _ fun a _ => ?_).const_mul _
    exact sq_int ((g1.continuous_fderiv (by norm_num)).clm_apply continuous_const)
      (g2.fderiv_apply (𝕜 := ℝ) _)
  have In t : Integrable fun x => ‖ψ t x‖ ^ 2 := int_sq (ha.1 t).1.continuous (ha.1 t).2
  have Ie t : Integrable (en R (ψ t)) := en_int (ha.1 t).1 (ha.1 t).2 R
  have z0 (t : Fin m → Fin 2) : (Fin.cons 0 t : Fin (m + 1) → Fin 2) 0 = 0 := rfl
  have zt (t : Fin m → Fin 2) : tl (Fin.cons 0 t : Fin (m + 1) → Fin 2) = t := by funext j; simp [tl]
  have off (s : Fin (m + 1) → Fin 2) (h : s 0 ≠ 0) : Φ s = fun _ => 0 := by
    funext x; simp [Φ, join, h]
  have NΦ : normSq Φ = ng * normSq ψ := by
    unfold normSq
    rw [sum_spin _ fun s h => by simp [off s h], Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← (split_int Ig (In t)).2]
    congr 1
    funext x
    simp [Φ, join, z0, zt, mul_pow]
  have EΦ : ∑ s, ∫ x, en R (Φ s) x ≤ ng * ((∑ t, ∫ x, en R (ψ t) x) + (100 / r ^ 2 + m / r) * normSq ψ) := by
    rw [sum_spin _ fun s h => by simp [off s h, en]]
    unfold normSq
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have I3 : Integrable fun x => en R (ψ t) x + m / r * ‖ψ t x‖ ^ 2 := (Ie t).add ((In t).const_mul _)
    obtain ⟨a1, a2⟩ := split_int Ik (In t)
    obtain ⟨b1, b2⟩ := split_int Ig I3
    have pt (x) : en R (Φ (Fin.cons 0 t)) x ≤
        (1 / 2 * ∑ a : Fin 3, (fderiv ℝ g (x 0) (EuclideanSpace.single a 1)) ^ 2) * ‖ψ t (tl x)‖ ^ 2 +
          g (x 0) ^ 2 * (en R (ψ t) (tl x) + m / r * ‖ψ t (tl x)‖ ^ 2) := by
      have v : ‖Φ (Fin.cons 0 t) x‖ ^ 2 = g (x 0) ^ 2 * ‖ψ t (tl x)‖ ^ 2 := by
        simp [Φ, join, z0, zt, mul_pow]
      have d0 a : ‖fderiv ℝ (Φ (Fin.cons 0 t)) x (dir 0 a)‖ ^ 2 =
          (fderiv ℝ g (x 0) (EuclideanSpace.single a 1)) ^ 2 * ‖ψ t (tl x)‖ ^ 2 := by
        rw [join_grad0 g1 ha _ (z0 t), zt, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have d1 j a : ‖fderiv ℝ (Φ (Fin.cons 0 t)) x (dir (Fin.succ j) a)‖ ^ 2 =
          g (x 0) ^ 2 * ‖fderiv ℝ (ψ t) (tl x) (dir j a)‖ ^ 2 := by
        rw [join_grad g1 ha _ (z0 t), zt, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have pot : coulomb (fun _ => (1 : ℝ)) R x * ‖Φ (Fin.cons 0 t) x‖ ^ 2 ≤
          (coulomb (fun _ => (1 : ℝ)) R (tl x) + m / r) * ‖Φ (Fin.cons 0 t) x‖ ^ 2 := by
        by_cases h : Φ (Fin.cons 0 t) x = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_right (coulomb_add R hr x (Dd (sup _ _ h))) (by positivity)
      unfold en
      rw [Fin.sum_univ_succ]
      simp only [d0, d1, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [v] at pot ⊢
      linarith
    refine (integral_mono (en_int (f1 _) (f2 _) R) (a1.add b1) pt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add a1 b1, a2, b2, integral_add (Ie t) ((In t).const_mul _),
      integral_const_mul (m / r : ℝ)]
    have nn : 0 ≤ ∫ x, ‖ψ t x‖ ^ 2 := integral_nonneg fun x => by positivity
    have := mul_le_mul_of_nonneg_right kb nn
    change _ ≤ 100 / r ^ 2 * ng * _ at this
    linarith
  have N0 : 0 < normSq ψ := lt_of_le_of_ne
    (Finset.sum_nonneg fun t _ => integral_nonneg fun x => by positivity) hn.symm
  have N1 : 0 < normSq (anti Φ) := by
    rw [Ntot, NΦ]
    exact mul_pos Q0 (mul_pos n0 N0)
  refine ⟨anti Φ, A, N1.ne', fun s x ⟨i, hi⟩ => ?_, ?_⟩
  · refine Finset.sum_eq_zero fun σ _ => ?_
    have : Φ (s ∘ σ) (x ∘ σ) = 0 := by
      by_contra h
      have := Dn (sup _ _ h) (σ.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      linarith
    simp [term, this]
  · rw [energy R A, energy R ha, div_le_iff₀ N1, Etot, Ntot, NΦ]
    set E := ∑ t, ∫ x, en R (ψ t) x
    have e : (E / normSq ψ + (100 / r ^ 2 + m / r)) * (Q * (ng * normSq ψ)) =
        Q * (ng * (E + (100 / r ^ 2 + m / r) * normSq ψ)) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left EΦ Q0.le

end FewestProtonsPad

open FewestProtonsPad in
theorem OMA.solution : OMA.R_fewest_protons_nonconvex_electron_energies_R1_H2_R1_H2_R1.H1 := by
  intro N M R r k hr hyp
  have step (j : ℕ) : ∀ (m : ℕ) (ρ : ℝ) (ψ : (Fin m → Fin 2) → (Fin m → E3) → ℂ), m + j = N → 0 ≤ ρ →
      ρ + 3 * j * r ≤ (3 * N + 4) * r → Admissible ψ → normSq ψ ≠ 0 →
      (∀ s x, (∃ i, ρ < ‖x i‖) → ψ s x = 0) →
      k - j * (100 / r ^ 2 + N / r) ≤ (kinetic ψ + potential (fun _ => (1 : ℝ)) R ψ) / normSq ψ := by
    induction j with
    | zero =>
      intro m ρ ψ hm h0 hρ ha hn hs
      obtain rfl : m = N := by omega
      have := hyp ψ ha hn fun s x ⟨i, hi⟩ => hs s x ⟨i, by push_cast at hρ; linarith⟩
      push_cast
      linarith
    | succ j ih =>
      intro m ρ ψ hm h0 hρ ha hn hs
      obtain ⟨Ψ, A, N1, S, E⟩ := add_one R hr h0 ha hn hs
      push_cast at hρ
      have h1 := ih (m + 1) (ρ + 3 * r) Ψ (by omega) (by positivity) (by linarith) A N1 S
      have h2 : (m : ℝ) / r ≤ N / r := by
        have : (m : ℝ) ≤ N := by exact_mod_cast (by omega : m ≤ N)
        gcongr
      push_cast
      linarith
  intro n hn ψ ha h0 hs
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hn
  have jN : (j : ℝ) ≤ N := by exact_mod_cast (by omega : j ≤ N)
  have h1 := step j n r ψ hj.symm hr.le (by nlinarith) ha h0 hs
  have h2 : (j : ℝ) * (100 / r ^ 2 + N / r) ≤ N * (100 / r ^ 2 + N / r) :=
    mul_le_mul_of_nonneg_right jN (by positivity)
  linarith
