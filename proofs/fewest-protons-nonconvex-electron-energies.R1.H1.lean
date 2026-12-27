import OMAReductions.R_fewest_protons_nonconvex_electron_energies_R1

-- Step fewest-protons-nonconvex-electron-energies.R1.H1: hypothesis H1 of reduction fewest-protons-nonconvex-electron-energies.R1
-- Credit: @derek1403
-- Stability of the Coulomb energy for fixed nuclei. The field u / sqrt (|u|^2 + d) has divergence at least
-- 2 / sqrt (|u|^2 + d) in dimension three; integrating by parts against |f|^2 and letting d tend to 0 bounds
-- the integral of |f|^2 / |u| by a small multiple of the kinetic energy plus a multiple of the norm.

open OMA.S_fewest_protons_nonconvex_electron_energies MeasureTheory Filter Topology

namespace FewestProtonsStability

variable {N : ℕ}

/-- Moving electron `i` in direction `a`. -/
noncomputable def dir (i : Fin N) (a : Fin 3) : Fin N → E3 :=
  Pi.single i (EuclideanSpace.single a (1 : ℝ))

noncomputable def w (i : Fin N) (c : E3) (d : ℝ) (x : Fin N → E3) : ℝ :=
  Real.sqrt (‖x i - c‖ ^ 2 + d)

lemma w_pos (i : Fin N) (c : E3) {d : ℝ} (hd : 0 < d) (x : Fin N → E3) : 0 < w i c d x :=
  Real.sqrt_pos.mpr (by positivity)

lemma w_sq (i : Fin N) (c : E3) {d : ℝ} (hd : 0 < d) (x : Fin N → E3) :
    w i c d x ^ 2 = ‖x i - c‖ ^ 2 + d := Real.sq_sqrt (by positivity)

lemma w_cont (i : Fin N) (c : E3) (d : ℝ) : Continuous (w i c d) := by
  unfold w; fun_prop

lemma sum_coord (i : Fin N) (c : E3) (x : Fin N → E3) :
    ∑ a : Fin 3, (x i a - c a) ^ 2 = ‖x i - c‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

lemma line_field (i : Fin N) (a : Fin 3) (c : E3) {d : ℝ} (hd : 0 < d) (x : Fin N → E3) :
    HasLineDerivAt ℝ (fun x : Fin N → E3 => (x i a - c a) * (w i c d x)⁻¹)
      ((w i c d x)⁻¹ - (x i a - c a) ^ 2 * (w i c d x)⁻¹ ^ 3) x (dir i a) := by
  have line (t : ℝ) : ‖(x + t • dir i a) i - c‖ ^ 2 =
      ‖x i - c‖ ^ 2 + (2 * (x i a - c a) * t + t ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    fin_cases a <;> simp [dir, Fin.sum_univ_three] <;> ring
  have coord (t : ℝ) : (x + t • dir i a) i a - c a = (x i a - c a) + t := by
    simp [dir]; ring
  unfold HasLineDerivAt w
  simp only [line, coord]
  set p := x i a - c a
  set q := ‖x i - c‖ ^ 2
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
lemma regular (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin N) (c : E3)
    {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    ∫ x, 2 * (‖f x‖ ^ 2 * (w i c d x)⁻¹) ≤
      e * (∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) + e⁻¹ * ∫ x, ‖f x‖ ^ 2 := by
  have wi : Continuous fun x => (w i c d x)⁻¹ :=
    (w_cont i c d).inv₀ fun x => (w_pos i c hd x).ne'
  have xc (a : Fin 3) : Continuous fun x : Fin N → E3 => x i a - c a := by fun_prop
  have gc : Continuous fun x => ‖f x‖ ^ 2 := hf.continuous.norm.pow 2
  have gs : HasCompactSupport fun x => ‖f x‖ ^ 2 :=
    hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  let G (a : Fin 3) (x : Fin N → E3) : ℝ := (x i a - c a) * (w i c d x)⁻¹
  let G' (a : Fin 3) (x : Fin N → E3) : ℝ :=
    (w i c d x)⁻¹ - (x i a - c a) ^ 2 * (w i c d x)⁻¹ ^ 3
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
      (fun x _ => line_field i a c hd x) (fun x _ => ?_)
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
          have : ‖x i - c‖ ^ 2 * (w i c d x)⁻¹ ^ 3 ≤ (w i c d x)⁻¹ := by
            have h : ‖x i - c‖ ^ 2 ≤ w i c d x ^ 2 := by linarith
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
lemma attraction (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin N) (c : E3)
    {e : ℝ} (he : 0 < e) :
    (Integrable fun x => ‖f x‖ ^ 2 / dist (x i) c) ∧
    2 * ∫ x, ‖f x‖ ^ 2 / dist (x i) c ≤
      e * (∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) + e⁻¹ * ∫ x, ‖f x‖ ^ 2 := by
  set K := e * (∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) + e⁻¹ * ∫ x, ‖f x‖ ^ 2
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have dp n : 0 < d n := by positivity
  let F (n : ℕ) (x : Fin N → E3) : ℝ := 2 * (‖f x‖ ^ 2 * (w i c (d n) x)⁻¹)
  let L (x : Fin N → E3) : ℝ := 2 * (‖f x‖ ^ 2 / dist (x i) c)
  have Fn n x : 0 ≤ F n x := by
    have := w_pos i c (dp n) x
    positivity
  have Ln x : 0 ≤ L x := by positivity
  have Fc n : Continuous (F n) := continuous_const.mul ((hf.continuous.norm.pow 2).mul
    ((w_cont i c (d n)).inv₀ fun x => (w_pos i c (dp n) x).ne'))
  have Fi n : Integrable (F n) := (Fc n).integrable_of_hasCompactSupport
    (hc.mono fun x hx h => hx (by simp [F, h]))
  have K0 : 0 ≤ K := (integral_nonneg (Fn 0)).trans (regular hf hc i c (dp 0) he)
  have Lm : Measurable L := by
    have h1 : Measurable fun x => ‖f x‖ ^ 2 := (hf.continuous.norm.pow 2).measurable
    have h2 : Measurable fun x : Fin N → E3 => dist (x i) c :=
      ((continuous_apply i).dist continuous_const).measurable
    exact (h1.div h2).const_mul 2
  have bound : ∫⁻ x, ENNReal.ofReal (L x) ≤ ENNReal.ofReal K := by
    calc _ ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal (F n x)) atTop := by
          refine lintegral_mono fun x => ?_
          by_cases h0 : dist (x i) c = 0
          · simp [L, h0]
          · refine (Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)).ge
            have h1 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
            have h2 : Tendsto (fun n => w i c (d n) x) atTop (𝓝 (dist (x i) c)) := by
              have h3 := (h1.const_add (‖x i - c‖ ^ 2)).sqrt
              rw [add_zero, Real.sqrt_sq (norm_nonneg _), ← dist_eq_norm] at h3
              exact h3
            exact ((h2.inv₀ h0).const_mul _).const_mul _
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x)) atTop :=
          lintegral_liminf_le fun n => (Fc n).measurable.ennreal_ofReal
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal K) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (Fi n) (Eventually.of_forall (Fn n))]
          exact ENNReal.ofReal_le_ofReal (regular hf hc i c (dp n) he)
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
  have at' i m := attraction hf hc i (R m) he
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

end FewestProtonsStability

open FewestProtonsStability in
theorem OMA.solution : OMA.R_fewest_protons_nonconvex_electron_energies_R1.H1 := by
  intro N M R
  refine ⟨-((N * M * (M + 1) : ℕ) / 2 : ℝ), fun ψ hψ hn => ?_⟩
  have pos : 0 < normSq ψ :=
    lt_of_le_of_ne (Finset.sum_nonneg fun s _ => integral_nonneg fun x => by positivity) hn.symm
  rw [le_div_iff₀ pos]
  unfold normSq kinetic potential
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => component (hψ.1 s).1 (hψ.1 s).2 R
