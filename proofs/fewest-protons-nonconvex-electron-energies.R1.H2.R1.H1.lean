import OMAReductions.R_fewest_protons_nonconvex_electron_energies_R1_H2_R1

-- Step fewest-protons-nonconvex-electron-energies.R1.H2.R1.H1: hypothesis H1 of reduction fewest-protons-nonconvex-electron-energies.R1.H2.R1
-- Credit: @derek1403
-- IMS localization. Every electron coordinate is split by cos T and sin T, where the angle T is 0 in the ball
-- of radius r / 2 and pi / 2 outside the ball of radius r. Summing over the 2 ^ N choices, the kinetic energy
-- changes exactly by the squared gradient of T. For one choice, freeze the positions and spins of the outer
-- electrons: the inner electrons then form a confined antisymmetric trial function, and Fubini applies.
-- The first section repeats the Coulomb bounds from the proof of R1.H1, for a centre that may move with the
-- other electrons.

open OMA.S_fewest_protons_nonconvex_electron_energies MeasureTheory Filter Topology

namespace FewestProtonsLocal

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

/-- The energy of one spin component is at least a constant times its norm. -/
lemma component (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {M : ℕ} (R : Fin M → E3) :
    -((N * M * (M + 1) : ℕ) / 2 : ℝ) * ∫ x, ‖f x‖ ^ 2 ≤
      (∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) +
        ∫ x, coulomb (fun _ => (1 : ℝ)) R x * ‖f x‖ ^ 2 := by
  let k (i : Fin N) := ∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2
  let n := ∫ x, ‖f x‖ ^ 2
  let e : ℝ := ((M : ℝ) + 1)⁻¹
  have he : 0 < e := by positivity
  have at' i m := attraction hf hc i (fun _ => R m) continuous_const (fun _ _ _ => rfl) he
  have k0 i : 0 ≤ k i := integral_nonneg fun x => by positivity
  have kin : (∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) =
      1 / 2 * ∑ i, k i := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => int_grad hf hc i]
  have Ia : Integrable fun x => -∑ i : Fin N, ∑ m : Fin M, ‖f x‖ ^ 2 / dist (x i) (R m) :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun m _ => (at' i m).1).neg
  have pot : -∑ i : Fin N, ∑ m : Fin M, ∫ x, ‖f x‖ ^ 2 / dist (x i) (R m) ≤
      ∫ x, coulomb (fun _ => (1 : ℝ)) R x * ‖f x‖ ^ 2 := by
    have eq : -∑ i : Fin N, ∑ m : Fin M, ∫ x, ‖f x‖ ^ 2 / dist (x i) (R m) =
        ∫ x, -∑ i : Fin N, ∑ m : Fin M, ‖f x‖ ^ 2 / dist (x i) (R m) := by
      rw [integral_neg, integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun m _ => (at' i m).1]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun m _ => (at' i m).1).symm
    rw [eq]
    by_cases hi : Integrable fun x => coulomb (fun _ => (1 : ℝ)) R x * ‖f x‖ ^ 2
    · refine integral_mono Ia hi fun x => ?_
      have rep : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, if i < j then 1 / dist (x i) (x j) else 0 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
      have att : (∑ i : Fin N, ∑ m : Fin M, -((1 : ℝ) / dist (x i) (R m))) * ‖f x‖ ^ 2 =
          -∑ i : Fin N, ∑ m : Fin M, ‖f x‖ ^ 2 / dist (x i) (R m) := by
        simp only [Finset.sum_neg_distrib, neg_mul, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
      dsimp only [coulomb]
      rw [add_mul, att]
      have := mul_nonneg rep (sq_nonneg ‖f x‖)
      linarith
    · rw [integral_undef hi]
      refine integral_nonpos fun x => neg_nonpos.mpr ?_
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => by positivity
  have sum : ∑ i : Fin N, ∑ m : Fin M, ∫ x, ‖f x‖ ^ 2 / dist (x i) (R m) ≤
      ∑ i : Fin N, (1 / 2 * k i + M * (M + 1) / 2 * n) := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc _ ≤ ∑ _m : Fin M, (e / 2 * k i + (M + 1) / 2 * n) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have h := (at' i m).2
          simp only [e, inv_inv] at h
          simp only [e, k, n]
          linarith
      _ = M * e / 2 * k i + M * (M + 1) / 2 * n := by simp; ring
      _ ≤ _ := by
          have : (M : ℝ) * e ≤ 1 := by
            simp only [e]
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            linarith
          have := mul_le_mul_of_nonneg_right this (k0 i)
          linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at sum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  rw [kin]
  change _ * n ≤ _
  push_cast
  linarith

end

/-! ### The angle -/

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

noncomputable def S (t : ℝ) : ℝ :=
  2 * (max t 0) ^ 2 - 4 * (max (t - 1 / 2) 0) ^ 2 + 2 * (max (t - 1) 0) ^ 2

noncomputable def S' (t : ℝ) : ℝ := 4 * max t 0 - 8 * max (t - 1 / 2) 0 + 4 * max (t - 1) 0

lemma S_deriv (t : ℝ) : HasDerivAt S (S' t) t := by
  have h (b : ℝ) : HasDerivAt (fun t : ℝ => (max (t - b) 0) ^ 2) (2 * max (t - b) 0) t := by
    have h := (hasDerivAt_pos_sq (t - b)).comp t ((hasDerivAt_id t).sub_const b)
    exact h.congr_deriv (by simp)
  refine ((((hasDerivAt_pos_sq t).const_mul 2).sub ((h (1 / 2)).const_mul 4)).add
    ((h 1).const_mul 2)).congr_deriv ?_
  unfold S'; ring

lemma S'_cont : Continuous S' := by unfold S'; fun_prop

lemma S_contDiff : ContDiff ℝ 1 S := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (S_deriv t).differentiableAt, ?_⟩
  rw [show deriv S = S' from funext fun t => (S_deriv t).deriv]
  exact S'_cont

lemma S_zero {t : ℝ} (h : t ≤ 0) : S t = 0 := by
  unfold S
  rw [max_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma S_one {t : ℝ} (h : 1 ≤ t) : S t = 1 := by
  unfold S
  rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring

lemma S'_sq {t : ℝ} : S' t ^ 2 ≤ 4 ∧ (1 ≤ t → S' t = 0) := by
  constructor
  · have h : 0 ≤ S' t ∧ S' t ≤ 2 := by
      unfold S'
      rcases max_cases t 0 with h | h <;> rcases max_cases (t - 1 / 2) 0 with g | g <;>
        rcases max_cases (t - 1) 0 with k | k <;> constructor <;> linarith [h.1, h.2, g.1, g.2, k.1, k.2]
    nlinarith [h.1, h.2]
  · intro h
    unfold S'
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring

noncomputable def arg (r : ℝ) (y : E3) : ℝ := (‖y‖ ^ 2 / r ^ 2 - 1 / 4) * (4 / 3)
noncomputable def T (r : ℝ) (y : E3) : ℝ := Real.pi / 2 * S (arg r y)
noncomputable def T' (r : ℝ) (a : Fin 3) (y : E3) : ℝ :=
  Real.pi / 2 * (S' (arg r y) * (2 * y a / r ^ 2 * (4 / 3)))

lemma T_contDiff (r : ℝ) : ContDiff ℝ 1 (T r) := by
  have h : ContDiff ℝ 1 (arg r) :=
    (((contDiff_norm_sq ℝ).div_const _).sub contDiff_const).mul contDiff_const
  exact contDiff_const.mul (S_contDiff.comp h)

lemma T_line (r : ℝ) (a : Fin 3) (y : E3) :
    HasDerivAt (fun t : ℝ => T r (y + t • EuclideanSpace.single a (1 : ℝ))) (T' r a y) 0 := by
  have line (t : ℝ) : ‖y + t • EuclideanSpace.single a (1 : ℝ)‖ ^ 2 =
      ‖y‖ ^ 2 + (2 * y a * t + t ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    fin_cases a <;> simp [Fin.sum_univ_three] <;> ring
  have h1 : HasDerivAt (fun t : ℝ => ‖y‖ ^ 2 + (2 * y a * t + t ^ 2)) (2 * y a) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * y a)).add
      ((hasDerivAt_id (0 : ℝ)).pow 2)).const_add (‖y‖ ^ 2)
    refine h.congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun t : ℝ => arg r (y + t • EuclideanSpace.single a (1 : ℝ)))
      (2 * y a / r ^ 2 * (4 / 3)) 0 := by
    unfold arg
    simp only [line]
    exact ((h1.div_const _).sub_const _).mul_const _
  have h3 : HasDerivAt S (S' (arg r y)) (arg r (y + (0 : ℝ) • EuclideanSpace.single a (1 : ℝ))) := by
    simpa using S_deriv (arg r y)
  exact (h3.comp 0 h2).const_mul _

lemma T'_sq {r : ℝ} (hr : 0 < r) (y : E3) : ∑ a : Fin 3, T' r a y ^ 2 ≤ 200 / r ^ 2 := by
  have e : ∑ a : Fin 3, T' r a y ^ 2 =
      Real.pi ^ 2 * (16 / 9) * S' (arg r y) ^ 2 * (‖y‖ ^ 2 / r ^ 2) / r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [T', Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  rw [e]
  have hp : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  by_cases h : 1 ≤ ‖y‖ ^ 2 / r ^ 2
  · rw [(S'_sq (t := arg r y)).2 (by unfold arg; linarith)]
    norm_num
  · have q0 : 0 ≤ ‖y‖ ^ 2 / r ^ 2 := by positivity
    have s4 := (S'_sq (t := arg r y)).1
    calc _ ≤ 10 * (16 / 9) * 4 * 1 := by
          gcongr
          exact (not_le.mp h).le
      _ ≤ (200 : ℝ) := by norm_num

/-- The two cutoffs and their derivatives in the angle. -/
noncomputable def J (r : ℝ) (b : Bool) (y : E3) : ℝ := if b then Real.cos (T r y) else Real.sin (T r y)
noncomputable def J' (r : ℝ) (b : Bool) (y : E3) : ℝ := if b then -Real.sin (T r y) else Real.cos (T r y)

lemma J_contDiff (r : ℝ) (b : Bool) : ContDiff ℝ 1 (J r b) := by
  cases b
  · exact (Real.contDiff_sin.of_le le_top).comp (T_contDiff r)
  · exact (Real.contDiff_cos.of_le le_top).comp (T_contDiff r)

lemma J_in {r : ℝ} (hr : 0 < r) {y : E3} (h : r < ‖y‖) : J r true y = 0 := by
  have : 1 ≤ ‖y‖ ^ 2 / r ^ 2 := by
    rw [one_le_div (by positivity)]
    gcongr
  simp [J, T, S_one (t := arg r y) (by unfold arg; linarith)]

lemma J_out {r : ℝ} (hr : 0 < r) {y : E3} (h : ‖y‖ ≤ r / 2) : J r false y = 0 := by
  have : ‖y‖ ^ 2 / r ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg y]
  simp [J, T, S_zero (t := arg r y) (by unfold arg; linarith)]

noncomputable def W (r : ℝ) (e : Fin N → Bool) (x : Fin N → E3) : ℝ := ∏ k, J r (e k) (x k)
noncomputable def W' (r : ℝ) (i : Fin N) (e : Fin N → Bool) (x : Fin N → E3) : ℝ :=
  ∏ k, if k = i then J' r (e k) (x k) else J r (e k) (x k)

lemma W_contDiff (r : ℝ) (e : Fin N → Bool) : ContDiff ℝ 1 (W r e) :=
  contDiff_prod fun k _ => (J_contDiff r (e k)).comp (contDiff_apply ℝ E3 k)

lemma W_line (r : ℝ) (e : Fin N → Bool) (i : Fin N) (a : Fin 3) (x : Fin N → E3) :
    fderiv ℝ (W r e) x (dir i a) = T' r a (x i) * W' r i e x := by
  have h1 := (((W_contDiff r e).differentiable (by norm_num) x).hasFDerivAt).hasLineDerivAt (dir i a)
  refine h1.unique ?_
  have split (t : ℝ) : W r e (x + t • dir i a) =
      J r (e i) (x i + t • EuclideanSpace.single a (1 : ℝ)) *
        ∏ k ∈ Finset.univ.erase i, J r (e k) (x k) := by
    unfold W
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [dir]
    · refine Finset.prod_congr rfl fun k hk => ?_
      simp [dir, Finset.ne_of_mem_erase hk]
  have hW : W' r i e x = J' r (e i) (x i) * ∏ k ∈ Finset.univ.erase i, J r (e k) (x k) := by
    unfold W'
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_pos rfl]
    congr 1
    exact Finset.prod_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
  unfold HasLineDerivAt
  simp only [split]
  have hT := T_line r a (x i)
  have hJ : HasDerivAt (fun t : ℝ => J r (e i) (x i + t • EuclideanSpace.single a (1 : ℝ)))
      (T' r a (x i) * J' r (e i) (x i)) 0 := by
    cases e i
    · refine (hT.sin).congr_deriv ?_
      simp [J']; ring
    · refine (hT.cos).congr_deriv ?_
      simp [J']; ring
  rw [hW, ← mul_assoc]
  exact hJ.mul_const _

lemma sum_choice (h : Fin N → Bool → ℝ) : ∑ e : Fin N → Bool, ∏ k, h k (e k) = ∏ k, (h k true + h k false) := by
  simp_rw [← Fintype.sum_bool]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma W_sq (r : ℝ) (x : Fin N → E3) : ∑ e, W r e x ^ 2 = 1 := by
  simp only [W, ← Finset.prod_pow]
  rw [sum_choice fun k b => J r b (x k) ^ 2]
  exact Finset.prod_eq_one fun k _ => by simp [J]

lemma W'_sq (r : ℝ) (i : Fin N) (x : Fin N → E3) : ∑ e, W' r i e x ^ 2 = 1 := by
  simp only [W', ← Finset.prod_pow]
  rw [sum_choice fun k b => (if k = i then J' r b (x k) else J r b (x k)) ^ 2]
  exact Finset.prod_eq_one fun k _ => by by_cases h : k = i <;> simp [J, J', h]

lemma W_mul (r : ℝ) (i : Fin N) (x : Fin N → E3) : ∑ e, W r e x * W' r i e x = 0 := by
  simp only [W, W', ← Finset.prod_mul_distrib]
  rw [sum_choice fun k b => J r b (x k) * (if k = i then J' r b (x k) else J r b (x k))]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [J, J']; ring

/-- The localized function. -/
noncomputable def cut (r : ℝ) (e : Fin N → Bool) (f : (Fin N → E3) → ℂ) (x : Fin N → E3) : ℂ :=
  (W r e x : ℂ) * f x

section
variable {f : (Fin N → E3) → ℂ}

lemma cut_contDiff (r : ℝ) (e : Fin N → Bool) (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (cut r e f) :=
  (Complex.ofRealCLM.contDiff.comp (W_contDiff r e)).mul hf

lemma cut_compact (r : ℝ) (e : Fin N → Bool) (hc : HasCompactSupport f) :
    HasCompactSupport (cut r e f) :=
  hc.mono fun x hx h => hx (by simp [cut, h])

lemma cut_line (r : ℝ) (e : Fin N → Bool) (hf : ContDiff ℝ 1 f) (i : Fin N) (a : Fin 3)
    (x : Fin N → E3) : fderiv ℝ (cut r e f) x (dir i a) =
      (W r e x : ℂ) * fderiv ℝ f x (dir i a) + ((T' r a (x i) * W' r i e x : ℝ) : ℂ) * f x := by
  have h1 := ((W_contDiff r e).differentiable (by norm_num) x).hasFDerivAt
  have h2 : HasFDerivAt (fun x => (W r e x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (W r e) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h1
  have h3 := h2.mul ((hf.differentiable (by norm_num) x).hasFDerivAt)
  have h4 : fderiv ℝ (cut r e f) x = _ := h3.fderiv
  rw [h4, ← W_line]
  simp
  ring

lemma cut_norm (r : ℝ) (x : Fin N → E3) : ∑ e, ‖cut r e f x‖ ^ 2 = ‖f x‖ ^ 2 := by
  simp only [cut, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_mul, W_sq, one_mul]

lemma cut_grad (r : ℝ) (hf : ContDiff ℝ 1 f) (i : Fin N) (a : Fin 3) (x : Fin N → E3) :
    ∑ e, ‖fderiv ℝ (cut r e f) x (dir i a)‖ ^ 2 =
      ‖fderiv ℝ f x (dir i a)‖ ^ 2 + T' r a (x i) ^ 2 * ‖f x‖ ^ 2 := by
  have key (p q : ℝ) (z u : ℂ) : ‖(p : ℂ) * z + (q : ℂ) * u‖ ^ 2 =
      p ^ 2 * ‖z‖ ^ 2 + 2 * (z.re * u.re + z.im * u.im) * (p * q) + q ^ 2 * ‖u‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  simp only [cut_line r _ hf, key, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, mul_pow,
    W_sq, W'_sq, mul_left_comm _ (T' r a (x i)), W_mul]
  ring

end

/-! ### Freezing the outer electrons -/

section glue
variable (A : Finset (Fin N))

noncomputable def sig : Fin A.card ⊕ {i // i ∉ A} ≃ Fin N :=
  (Equiv.sumCongr (A.orderIsoOfFin rfl).toEquiv (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ A))

noncomputable def emb (j : Fin A.card) : Fin N := sig A (Sum.inl j)

lemma emb_eq (j : Fin A.card) : emb A j = (A.orderIsoOfFin rfl j : Fin N) := by
  simp [emb, sig]

lemma emb_mem (j : Fin A.card) : emb A j ∈ A := by rw [emb_eq]; exact (A.orderIsoOfFin rfl j).2

lemma emb_lt {j k : Fin A.card} : emb A j < emb A k ↔ j < k := by
  rw [emb_eq, emb_eq, Subtype.coe_lt_coe]
  exact (A.orderIsoOfFin rfl).lt_iff_lt

lemma emb_inj : Function.Injective (emb A) := fun _ _ h => Sum.inl_injective ((sig A).injective h)

noncomputable def glue {α : Type*} (y : Fin A.card → α) (z : {i // i ∉ A} → α) : Fin N → α :=
  fun i => Sum.elim y z ((sig A).symm i)

lemma glue_in {α : Type*} (y : Fin A.card → α) (z : {i // i ∉ A} → α) (j : Fin A.card) :
    glue A y z (emb A j) = y j := by simp [glue, emb]

lemma glue_line (y : Fin A.card → E3) (z : {i // i ∉ A} → E3) (j : Fin A.card) (a : Fin 3) (t : ℝ) :
    glue A (y + t • dir j a) z = glue A y z + t • dir (emb A j) a := by
  funext i
  obtain ⟨q, rfl⟩ := (sig A).surjective i
  rcases q with k | k
  · by_cases h : k = j
    · subst h; simp [glue, dir, emb]
    · have : sig A (Sum.inl k) ≠ sig A (Sum.inl j) := fun e => h (emb_inj A e)
      simp [glue, dir, emb, h, this]
  · have : sig A (Sum.inr k) ≠ sig A (Sum.inl j) := fun e => by cases (sig A).injective e
    simp [glue, dir, emb, this]

lemma glue_contDiff (z : {i // i ∉ A} → E3) : ContDiff ℝ 1 fun y => glue A y z := by
  rw [contDiff_pi]
  intro i
  unfold glue
  rcases (sig A).symm i with k | k
  · exact contDiff_apply ℝ E3 k
  · exact contDiff_const

noncomputable def spinEquiv : ((Fin A.card → Fin 2) × ({i // i ∉ A} → Fin 2)) ≃ (Fin N → Fin 2) where
  toFun p := glue A p.1 p.2
  invFun s := (fun j => s (sig A (Sum.inl j)), fun j => s (sig A (Sum.inr j)))
  left_inv p := by ext <;> simp [glue]
  right_inv s := by
    funext i
    obtain ⟨q, rfl⟩ := (sig A).surjective i
    rcases q with k | k <;> simp [glue]

lemma sum_spin (G : (Fin N → Fin 2) → ℝ) :
    ∑ s, G s = ∑ u : {i // i ∉ A} → Fin 2, ∑ t : Fin A.card → Fin 2, G (glue A t u) := by
  rw [← (spinEquiv A).sum_comp, Fintype.sum_prod_type_right]
  rfl

noncomputable def glueM : ((Fin A.card → E3) × ({i // i ∉ A} → E3)) ≃ᵐ (Fin N → E3) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin A.card ⊕ {i // i ∉ A} => E3)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin N => E3) (sig A))

lemma glueM_apply (p : (Fin A.card → E3) × ({i // i ∉ A} → E3)) : glueM A p = glue A p.1 p.2 := by
  funext i
  obtain ⟨q, rfl⟩ := (sig A).surjective i
  have h : glueM A p (sig A q) = (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : Fin A.card ⊕ {i // i ∉ A} => E3)).symm p q :=
    Equiv.piCongrLeft_apply_apply (fun _ : Fin N => E3) (sig A) _ q
  rw [h]
  rcases q with k | k <;> simp [glue] <;> rfl

lemma glueM_mp : MeasurePreserving (glueM A) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin A.card ⊕ {i // i ∉ A} => E3)).trans
    (volume_measurePreserving_piCongrLeft (fun _ : Fin N => E3) (sig A))

lemma glue_int {F : (Fin N → E3) → ℝ} (hF : Integrable F) :
    Integrable (fun p : (Fin A.card → E3) × ({i // i ∉ A} → E3) => F (glue A p.1 p.2))
      (volume.prod volume) := by
  have h := ((glueM_mp A).integrable_comp_emb (glueM A).measurableEmbedding).mpr hF
  refine h.congr (Eventually.of_forall fun p => ?_)
  simp [glueM_apply]

lemma glue_integral {F : (Fin N → E3) → ℝ} (hF : Integrable F) :
    ∫ x, F x = ∫ z : {i // i ∉ A} → E3, ∫ y : Fin A.card → E3, F (glue A y z) := by
  rw [← (glueM_mp A).integral_comp (glueM A).measurableEmbedding F]
  simp only [glueM_apply]
  exact integral_prod_symm _ (glue_int A hF)

/-- A permutation of the inner electrons, extended by the identity. -/
noncomputable def ext (τ : Equiv.Perm (Fin A.card)) : Equiv.Perm (Fin N) :=
  (sig A).permCongr (Equiv.Perm.sumCongr τ 1)

lemma ext_sign (τ : Equiv.Perm (Fin A.card)) : Equiv.Perm.sign (ext A τ) = Equiv.Perm.sign τ := by
  simp [ext, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

lemma glue_ext {α : Type*} (τ : Equiv.Perm (Fin A.card)) (y : Fin A.card → α) (z : {i // i ∉ A} → α) :
    glue A (y ∘ τ) z = glue A y z ∘ ext A τ := by
  funext i
  obtain ⟨q, rfl⟩ := (sig A).surjective i
  rcases q with k | k <;> simp [glue, ext, Equiv.permCongr_apply]

lemma ext_mem (τ : Equiv.Perm (Fin A.card)) (i : Fin N) : ext A τ i ∈ A ↔ i ∈ A := by
  obtain ⟨q, rfl⟩ := (sig A).surjective i
  rcases q with k | k
  · have h1 : ext A τ (sig A (Sum.inl k)) = emb A (τ k) := by simp [ext, emb, Equiv.permCongr_apply]
    rw [h1]
    exact ⟨fun _ => emb_mem A k, fun _ => emb_mem A _⟩
  · simp [ext, Equiv.permCongr_apply]

/-- Energy density of the electrons in `A`. -/
noncomputable def dens {M : ℕ} (R : Fin M → E3) (f : (Fin N → E3) → ℂ) (x : Fin N → E3) : ℝ :=
  (1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ f x (dir (emb A j) a)‖ ^ 2 +
    coulomb (fun _ => (1 : ℝ)) R (fun j => x (emb A j)) * ‖f x‖ ^ 2

end glue

section
variable {f : (Fin N → E3) → ℂ}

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

lemma kin_int (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {n : ℕ} (q : Fin n → Fin N) :
    Integrable fun x => (1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ f x (dir (q j) a)‖ ^ 2 :=
  (integrable_finsetSum _ fun j _ => int_grad hf hc (q j)).const_mul _

lemma dens_int (A : Finset (Fin N)) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {M : ℕ}
    (R : Fin M → E3) : Integrable (dens A R f) :=
  (kin_int hf hc (emb A)).add (coulomb_int hf hc R (emb A) (emb_inj A))
end

/-- Confined lower bounds for the inner electrons give a lower bound for the localized function. -/
lemma inner_bound (A : Finset (Fin N)) {M : ℕ} (R : Fin M → E3) {r K : ℝ}
    (hK : ∀ ψ : (Fin A.card → Fin 2) → (Fin A.card → E3) → ℂ, Admissible ψ → normSq ψ ≠ 0 →
      (∀ s x, (∃ i, r < ‖x i‖) → ψ s x = 0) →
      K ≤ (kinetic ψ + potential (fun _ => (1 : ℝ)) R ψ) / normSq ψ)
    (Φ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) (h1 : ∀ s, ContDiff ℝ 1 (Φ s))
    (h2 : ∀ s, HasCompactSupport (Φ s))
    (h3 : ∀ π : Equiv.Perm (Fin N), (∀ i, π i ∈ A ↔ i ∈ A) → ∀ s x,
      Φ (s ∘ π) (x ∘ π) = (Equiv.Perm.sign π : ℤ) * Φ s x)
    (h4 : ∀ s x, (∃ i ∈ A, r < ‖x i‖) → Φ s x = 0) :
    K * ∑ s, ∫ x, ‖Φ s x‖ ^ 2 ≤ ∑ s, ∫ x, dens A R (Φ s) x := by
  have In s : Integrable fun x => ‖Φ s x‖ ^ 2 := int_sq (h1 s).continuous (h2 s)
  have Id s : Integrable (dens A R (Φ s)) := dens_int A (h1 s) (h2 s) R
  have slice (u : {i // i ∉ A} → Fin 2) (z : {i // i ∉ A} → E3) :
      K * ∑ t, ∫ y, ‖Φ (glue A t u) (glue A y z)‖ ^ 2 ≤
        ∑ t, ∫ y, dens A R (Φ (glue A t u)) (glue A y z) := by
    let ξ : (Fin A.card → Fin 2) → (Fin A.card → E3) → ℂ := fun t y => Φ (glue A t u) (glue A y z)
    have c1 t : ContDiff ℝ 1 (ξ t) := (h1 _).comp (glue_contDiff A z)
    have v t y (h : ∃ i, r < ‖y i‖) : ξ t y = 0 := by
      obtain ⟨j, hj⟩ := h
      exact h4 _ _ ⟨emb A j, emb_mem A j, by rwa [glue_in]⟩
    have c2 t : HasCompactSupport (ξ t) := by
      refine HasCompactSupport.intro
        (isCompact_univ_pi fun _ : Fin A.card => isCompact_closedBall (0 : E3) r) fun y hy => ?_
      simp only [Set.mem_univ_pi, not_forall, mem_closedBall_zero_iff, not_le] at hy
      exact v t y hy
    have adm : Admissible ξ := by
      refine ⟨fun t => ⟨c1 t, c2 t⟩, fun τ t y => ?_⟩
      change Φ (glue A (t ∘ τ) u) (glue A (y ∘ τ) z) = _
      rw [glue_ext, glue_ext, h3 _ (ext_mem A τ), ext_sign]
    have grad t y j a : fderiv ℝ (ξ t) y (dir j a) =
        fderiv ℝ (Φ (glue A t u)) (glue A y z) (dir (emb A j) a) := by
      rw [← ((c1 t).differentiable (by norm_num) y).lineDeriv_eq_fderiv,
        ← ((h1 (glue A t u)).differentiable (by norm_num) (glue A y z)).lineDeriv_eq_fderiv]
      unfold lineDeriv
      simp only [ξ, glue_line]
    have energy : kinetic ξ + potential (fun _ => (1 : ℝ)) R ξ =
        ∑ t, ∫ y, dens A R (Φ (glue A t u)) (glue A y z) := by
      unfold kinetic potential
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have i1 : Integrable fun y => (1 / 2 : ℝ) * ∑ j, ∑ a : Fin 3, ‖fderiv ℝ (ξ t) y (dir j a)‖ ^ 2 :=
        kin_int (c1 t) (c2 t) id
      have i2 : Integrable fun y => coulomb (fun _ => (1 : ℝ)) R y * ‖ξ t y‖ ^ 2 :=
        coulomb_int (c1 t) (c2 t) R id Function.injective_id
      refine (integral_add i1 i2).symm.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
      simp only [dens, grad, glue_in]
      rfl
    rw [← energy]
    change K * normSq ξ ≤ _
    by_cases hn : normSq ξ = 0
    · have low : -((A.card * M * (M + 1) : ℕ) / 2 : ℝ) * normSq ξ ≤
          kinetic ξ + potential (fun _ => (1 : ℝ)) R ξ := by
        unfold normSq kinetic potential
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun t _ => component (c1 t) (c2 t) R
      rw [hn, mul_zero] at low ⊢
      exact low
    · have pos : 0 < normSq ξ := lt_of_le_of_ne
        (Finset.sum_nonneg fun t _ => integral_nonneg fun x => by positivity) (Ne.symm hn)
      exact (le_div_iff₀ pos).mp (hK ξ adm hn v)
  have full (F : (Fin N → Fin 2) → (Fin N → E3) → ℝ) (hF : ∀ s, Integrable (F s)) :
      (∀ u, Integrable fun z => ∑ t, ∫ y, F (glue A t u) (glue A y z)) ∧
      ∑ s, ∫ x, F s x = ∑ u, ∫ z, ∑ t, ∫ y, F (glue A t u) (glue A y z) := by
    have each t u : Integrable fun z => ∫ y, F (glue A t u) (glue A y z) :=
      (glue_int A (hF _)).integral_prod_right
    refine ⟨fun u => integrable_finsetSum _ fun t _ => each t u, ?_⟩
    rw [sum_spin A]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum _ fun t _ => each t u]
    exact Finset.sum_congr rfl fun t _ => glue_integral A (hF _)
  obtain ⟨n1, n2⟩ := full (fun s x => ‖Φ s x‖ ^ 2) In
  obtain ⟨d1, d2⟩ := full (fun s => dens A R (Φ s)) Id
  rw [n2, d2, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← integral_const_mul]
  exact integral_mono ((n1 u).const_mul K) (d1 u) fun z => slice u z

/-! ### Summing over the choices -/

lemma sum_emb_le (A : Finset (Fin N)) (g : Fin N → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∑ j, g (emb A j) ≤ ∑ i, g i := by
  rw [← Finset.sum_image (f := g) (g := emb A) (s := Finset.univ) fun a _ b _ h => emb_inj A h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hg i

lemma sum_emb (A : Finset (Fin N)) (g : Fin N → ℝ) : ∑ j, g (emb A j) = ∑ i ∈ A, g i := by
  rw [← Finset.sum_coe_sort A g, ← (A.orderIsoOfFin rfl).toEquiv.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [emb_eq]; rfl

/-- Outer electrons can only lower the potential by their distant attraction. -/
lemma coulomb_split (A : Finset (Fin N)) {M : ℕ} (R : Fin M → E3) {r : ℝ} (hr : 0 < r)
    (hR : ∀ m, ‖R m‖ ≤ r / 4) (x : Fin N → E3) (hx : ∀ i ∉ A, r / 2 ≤ ‖x i‖) :
    coulomb (fun _ => (1 : ℝ)) R (fun j => x (emb A j)) ≤
      coulomb (fun _ => (1 : ℝ)) R x + N * (4 * M / r) := by
  let h (i : Fin N) : ℝ := ∑ m, 1 / dist (x i) (R m)
  let g (i j : Fin N) : ℝ := if i < j then 1 / dist (x i) (x j) else 0
  have g0 i j : 0 ≤ g i j := by simp only [g]; split_ifs <;> positivity
  have h0 i : 0 ≤ h i := Finset.sum_nonneg fun m _ => by positivity
  have hout i (hi : i ∉ A) : h i ≤ 4 * M / r := by
    calc h i ≤ ∑ _m : Fin M, 4 / r := by
          refine Finset.sum_le_sum fun m _ => ?_
          have h1 : r / 4 ≤ dist (x i) (R m) := by
            have := norm_sub_norm_le (x i) (R m)
            rw [dist_eq_norm]
            linarith [hx i hi, hR m]
          calc (1 : ℝ) / dist (x i) (R m) ≤ 1 / (r / 4) := by gcongr
            _ = 4 / r := by field_simp
      _ = _ := by simp; ring
  have att : ∑ i, h i ≤ ∑ j, h (emb A j) + N * (4 * M / r) := by
    rw [sum_emb]
    have : ∀ i, h i ≤ (if i ∈ A then h i else 0) + 4 * M / r := fun i => by
      by_cases hi : i ∈ A
      · rw [if_pos hi]; have : 0 ≤ 4 * M / r := by positivity
        linarith
      · rw [if_neg hi, zero_add]; exact hout i hi
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    simp
  have rep : ∑ j, ∑ k, g (emb A j) (emb A k) ≤ ∑ i, ∑ j, g i j :=
    (Finset.sum_le_sum fun j _ => sum_emb_le A (g (emb A j)) (g0 _)).trans
      (sum_emb_le A (fun i => ∑ j, g i j) fun i => Finset.sum_nonneg fun j _ => g0 i j)
  simp only [g, emb_lt] at rep
  unfold coulomb
  simp only [Finset.sum_neg_distrib]
  change -∑ j, h (emb A j) + _ ≤ -∑ i, h i + _ + _
  linarith

lemma density_bound (r : ℝ) (hr : 0 < r) {M : ℕ} (R : Fin M → E3) (hR : ∀ m, ‖R m‖ ≤ r / 4)
    {f : (Fin N → E3) → ℂ} (hf : ContDiff ℝ 1 f) (x : Fin N → E3) :
    ∑ e : Fin N → Bool, dens (Finset.univ.filter fun i => e i = true) R (cut r e f) x ≤
      (1 / 2 : ℝ) * (∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) +
        coulomb (fun _ => (1 : ℝ)) R x * ‖f x‖ ^ 2 + N * (100 / r ^ 2 + 4 * M / r) * ‖f x‖ ^ 2 := by
  have each (e : Fin N → Bool) : dens (Finset.univ.filter fun i => e i = true) R (cut r e f) x ≤
      (1 / 2 : ℝ) * (∑ i, ∑ a : Fin 3, ‖fderiv ℝ (cut r e f) x (dir i a)‖ ^ 2) +
        (coulomb (fun _ => (1 : ℝ)) R x + N * (4 * M / r)) * ‖cut r e f x‖ ^ 2 := by
    unfold dens
    have h1 := sum_emb_le (Finset.univ.filter fun i => e i = true)
      (fun i => ∑ a : Fin 3, ‖fderiv ℝ (cut r e f) x (dir i a)‖ ^ 2)
      fun i => Finset.sum_nonneg fun a _ => by positivity
    refine add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) ?_
    by_cases hz : cut r e f x = 0
    · simp [hz]
    · refine mul_le_mul_of_nonneg_right (coulomb_split _ R hr hR x fun i hi => ?_) (by positivity)
      by_contra hlt
      apply hz
      have he : e i = false := by simpa using hi
      have : W r e x = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [he]; exact J_out hr (not_le.mp hlt).le)
      simp [cut, this]
  refine (Finset.sum_le_sum fun e _ => each e).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, cut_norm, Finset.sum_comm]
  have g : ∑ i : Fin N, ∑ e, ∑ a : Fin 3, ‖fderiv ℝ (cut r e f) x (dir i a)‖ ^ 2 ≤
      ∑ i : Fin N, (∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2 + 200 / r ^ 2 * ‖f x‖ ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    simp only [cut_grad r hf, Finset.sum_add_distrib, ← Finset.sum_mul]
    have := mul_le_mul_of_nonneg_right (T'_sq hr (x i)) (sq_nonneg ‖f x‖)
    linarith
  rw [Finset.sum_add_distrib] at g
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at g
  have e200 : (200 : ℝ) / r ^ 2 = 2 * (100 / r ^ 2) := by ring
  rw [e200] at g
  linarith

end FewestProtonsLocal

open FewestProtonsLocal in
theorem OMA.solution : OMA.R_fewest_protons_nonconvex_electron_energies_R1_H2_R1.H1 := by
  intro N M R r c hr hR hyp ψ hψ hn
  have pos : 0 < normSq ψ :=
    lt_of_le_of_ne (Finset.sum_nonneg fun s _ => integral_nonneg fun x => by positivity) hn.symm
  rw [le_div_iff₀ pos]
  set q : ℝ := N * (100 / r ^ 2 + 4 * M / r) with hq
  let A (e : Fin N → Bool) : Finset (Fin N) := Finset.univ.filter fun i => e i = true
  have f1 s := (hψ.1 s).1
  have f2 s := (hψ.1 s).2
  have part (e : Fin N → Bool) : (c + q) * ∑ s, ∫ x, ‖cut r e (ψ s) x‖ ^ 2 ≤
      ∑ s, ∫ x, dens (A e) R (cut r e (ψ s)) x := by
    refine inner_bound (A e) R (r := r)
      (hyp (A e).card ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N)))
      (fun s => cut r e (ψ s)) (fun s => cut_contDiff r e (f1 s)) (fun s => cut_compact r e (f2 s)) ?_ ?_
    · intro π hπ s x
      have he i : e (π i) = e i := by
        have := hπ i
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at this
        cases h1 : e (π i) <;> cases h2 : e i <;> simp_all
      have hW : W r e (x ∘ π) = W r e x := by
        unfold W
        rw [← Equiv.prod_comp π fun k => J r (e k) (x k)]
        exact Finset.prod_congr rfl fun k _ => by rw [he]; rfl
      simp only [cut, hW, hψ.2]
      ring
    · rintro s x ⟨i, hi, hlt⟩
      have he : e i = true := by simpa [A] using hi
      have : W r e x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [he]; exact J_in hr hlt)
      simp [cut, this]
  have norm s : ∑ e, ∫ x, ‖cut r e (ψ s) x‖ ^ 2 = ∫ x, ‖ψ s x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun e _ => int_sq (cut_contDiff r e (f1 s)).continuous (cut_compact r e (f2 s))]
    simp only [cut_norm]
  have upper s : ∑ e, ∫ x, dens (A e) R (cut r e (ψ s)) x ≤
      (∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (dir i a)‖ ^ 2) +
        (∫ x, coulomb (fun _ => (1 : ℝ)) R x * ‖ψ s x‖ ^ 2) + q * ∫ x, ‖ψ s x‖ ^ 2 := by
    have i0 e : Integrable (dens (A e) R (cut r e (ψ s))) :=
      dens_int (A e) (cut_contDiff r e (f1 s)) (cut_compact r e (f2 s)) R
    have i1 : Integrable fun x => (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (dir i a)‖ ^ 2 :=
      kin_int (f1 s) (f2 s) id
    have i2 : Integrable fun x => coulomb (fun _ => (1 : ℝ)) R x * ‖ψ s x‖ ^ 2 :=
      coulomb_int (f1 s) (f2 s) R id Function.injective_id
    have i3 := (int_sq (f1 s).continuous (f2 s)).const_mul q
    have i12 : Integrable fun x => (1 / 2 : ℝ) * (∑ i, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (dir i a)‖ ^ 2) +
        coulomb (fun _ => (1 : ℝ)) R x * ‖ψ s x‖ ^ 2 := i1.add i2
    rw [← integral_const_mul, ← integral_add i1 i2, ← integral_add i12 i3,
      ← integral_finsetSum _ fun e _ => i0 e]
    exact integral_mono (integrable_finsetSum _ fun e _ => i0 e) (i12.add i3)
      fun x => density_bound r hr R hR (f1 s) x
  have low := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => part e
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (f := fun e s => ∫ x, dens (A e) R (cut r e (ψ s)) x)] at low
  simp only [norm] at low
  have up := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => upper s
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at up
  have total := low.trans up
  change (c + q) * normSq ψ ≤ kinetic ψ + potential (fun _ => (1 : ℝ)) R ψ + q * normSq ψ at total
  linarith
