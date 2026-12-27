import OMAStatements.S_mo_476975
import Mathlib.Probability.Independence.InfinitePi

namespace Mathoverflow476975

/-- Canonical sample space supporting four independent standard Brownian motions via countably
many independent standard Gaussian coordinates. -/
abbrev CanonOmega : Type := Fin 4 → ℕ → ℝ

/-- Euclidean distance `sqrt((z.1 - w.1)^2 + (z.2 - w.2)^2)` between two points of `R^2`. -/
noncomputable def euclidDist (z w : ℝ × ℝ) : ℝ :=
  Real.sqrt ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)

/-- Truncated planar logarithmic kernel `log_+(|z - w|^{-1}) = max(0, -log |z - w|)` with respect
to Euclidean distance, taking value `0` on the diagonal `z = w` and for `|z - w| >= 1`. -/
noncomputable def logPlusInv (z w : ℝ × ℝ) : ℝ :=
  max 0 (-Real.log (euclidDist z w))

/-- Untruncated planar logarithmic kernel `log(|z - w|^{-1}) = -log |z - w|` with respect to
Euclidean distance, taking value `0` on the diagonal `z = w`. -/
noncomputable def logInv (z w : ℝ × ℝ) : ℝ :=
  -Real.log (euclidDist z w)

/-- Smoothly regularized truncated planar logarithmic kernel
`log_+(1 / sqrt((z.1 - w.1)^2 + (z.2 - w.2)^2 + eps^2))`. -/
noncomputable def regLogPlusInv (ε : ℝ) (z w : ℝ × ℝ) : ℝ :=
  max 0 (-Real.log (Real.sqrt ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 + ε ^ 2)))

/-- Unit-mass two-dimensional Gaussian heat kernel
`p_eps(z - w) = (2 pi eps)^{-1} exp(-|z - w|^2 / (2 eps))`. -/
noncomputable def planarHeatKernel (ε : ℝ) (z w : ℝ × ℝ) : ℝ :=
  (2 * Real.pi * ε)⁻¹ * Real.exp (-(((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) / (2 * ε)))

/-- Predicate asserting that `B : R -> Omega -> R` is a standard one-dimensional Brownian motion
on `[0, 1]` under `P`: `P` is a probability measure, each `B t` is measurable, every sample path
is continuous on `[0, 1]` and starts at `0` almost surely, each increment `B t - B s`
(`0 <= s <= t <= 1`) has law `N(0, t - s)`, and increments over adjacent subintervals of `[0, 1]`
are mutually independent. -/
def IsStdBrownian {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ → Ω → ℝ) (P : MeasureTheory.Measure Ω) : Prop :=
  MeasureTheory.IsProbabilityMeasure P ∧
  (∀ t : ℝ, Measurable (B t)) ∧
  (∀ ω : Ω, ContinuousOn (fun t : ℝ => B t ω) (Set.Icc 0 1)) ∧
  (∀ᵐ ω ∂P, B 0 ω = 0) ∧
  (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
    P.map (fun ω : Ω => B t ω - B s ω) =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (t - s))) ∧
  (∀ (m : ℕ) (t : Fin (m + 1) → ℝ),
    (∀ i : Fin (m + 1), t i ∈ Set.Icc (0 : ℝ) 1) → Monotone t →
    ProbabilityTheory.iIndepFun
      (fun (i : Fin m) (ω : Ω) => B (t i.succ) ω - B (t i.castSucc) ω) P)

/-- Predicate asserting that `W` and `W'` are two independent standard planar Brownian motions
on `[0, 1]` under `P`: all four coordinate processes `W_1, W_2, W'_1, W'_2` are standard
one-dimensional Brownian motions on `[0, 1]` and are mutually independent as processes. -/
def IsIndepPlanarBMs {Ω : Type*} [MeasurableSpace Ω]
    (W W' : ℝ → Ω → ℝ × ℝ) (P : MeasureTheory.Measure Ω) : Prop :=
  IsStdBrownian (fun t ω => (W t ω).1) P ∧
  IsStdBrownian (fun t ω => (W t ω).2) P ∧
  IsStdBrownian (fun t ω => (W' t ω).1) P ∧
  IsStdBrownian (fun t ω => (W' t ω).2) P ∧
  ProbabilityTheory.iIndepFun
    (fun (c : Fin 4) (ω : Ω) (t : ℝ) =>
      match c with
      | ⟨0, _⟩ => (W t ω).1
      | ⟨1, _⟩ => (W t ω).2
      | ⟨2, _⟩ => (W' t ω).1
      | ⟨3, _⟩ => (W' t ω).2) P

/-- Elementary dyadic Riemann-Ito sum of a kernel `K : R^2 -> R^2 -> R` integrated against the
first coordinates `dW_1 dW'_1` over `[0, 1]^2` at mesh `2^{-n}`. -/
noncomputable def dyadicDoubleSum {Ω : Type*} (K : ℝ × ℝ → ℝ × ℝ → ℝ)
    (W W' : ℝ → Ω → ℝ × ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), ∑ k ∈ Finset.range (2 ^ n),
    K (W ((j : ℝ) / (2 : ℝ) ^ n) ω) (W' ((k : ℝ) / (2 : ℝ) ^ n) ω) *
      ((W (((j : ℝ) + 1) / (2 : ℝ) ^ n) ω).1 - (W ((j : ℝ) / (2 : ℝ) ^ n) ω).1) *
      ((W' (((k : ℝ) + 1) / (2 : ℝ) ^ n) ω).1 - (W' ((k : ℝ) / (2 : ℝ) ^ n) ω).1)

/-- Elementary dyadic Riemann-Ito sum of `log_+(|W_s - W'_t|^{-1}) dW_{1, s} dW'_{1, t}` over
`[0, 1]^2` at mesh `2^{-n}`. -/
noncomputable def dyadicDoubleLogSum {Ω : Type*}
    (W W' : ℝ → Ω → ℝ × ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  dyadicDoubleSum logPlusInv W W' n ω

/-- Elementary dyadic Riemann-Ito sum of a kernel `K : R^2 -> R^2 -> R` integrated against the
second coordinates `dW_2 dW'_2` over `[0, 1]^2` at mesh `2^{-n}`. -/
noncomputable def dyadicDoubleSumSecond {Ω : Type*} (K : ℝ × ℝ → ℝ × ℝ → ℝ)
    (W W' : ℝ → Ω → ℝ × ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), ∑ k ∈ Finset.range (2 ^ n),
    K (W ((j : ℝ) / (2 : ℝ) ^ n) ω) (W' ((k : ℝ) / (2 : ℝ) ^ n) ω) *
      ((W (((j : ℝ) + 1) / (2 : ℝ) ^ n) ω).2 - (W ((j : ℝ) / (2 : ℝ) ^ n) ω).2) *
      ((W' (((k : ℝ) + 1) / (2 : ℝ) ^ n) ω).2 - (W' ((k : ℝ) / (2 : ℝ) ^ n) ω).2)

/-- Predicate asserting that `I` is the `L^2(P)` double Ito integral
`int_0^1 int_0^1 K(W_s, W'_t) dW_{1, s} dW'_{1, t}` obtained as the `L^2(P)` limit of dyadic
Riemann-Ito sums at mesh `2^{-n}`. -/
def IsDoubleKernelIntegral {Ω : Type*} [MeasurableSpace Ω] (K : ℝ × ℝ → ℝ × ℝ → ℝ)
    (W W' : ℝ → Ω → ℝ × ℝ) (P : MeasureTheory.Measure Ω) (I : Ω → ℝ) : Prop :=
  MeasureTheory.MemLp I 2 P ∧
  Filter.Tendsto
    (fun n : ℕ => ∫ ω, (dyadicDoubleSum K W W' n ω - I ω) ^ 2 ∂P)
    Filter.atTop (nhds 0)

/-- Predicate asserting that `I` is the `L^2(P)` double stochastic integral
`int_0^1 int_0^1 log_+(|W_s - W'_t|^{-1}) dW_{1, s} dW'_{1, t}`. -/
def IsDoubleLogIntegral {Ω : Type*} [MeasurableSpace Ω]
    (W W' : ℝ → Ω → ℝ × ℝ) (P : MeasureTheory.Measure Ω) (I : Ω → ℝ) : Prop :=
  MeasureTheory.MemLp I 2 P ∧
  Filter.Tendsto
    (fun n : ℕ => ∫ ω, (dyadicDoubleLogSum W W' n ω - I ω) ^ 2 ∂P)
    Filter.atTop (nhds 0)

/-- Predicate asserting that `Iraw` is the `L^2(P)` untruncated double stochastic integral
`int_0^1 int_0^1 log(|W_s - W'_t|^{-1}) dW_{1, s} dW'_{1, t}`. -/
def IsDoubleRawLogIntegral {Ω : Type*} [MeasurableSpace Ω]
    (W W' : ℝ → Ω → ℝ × ℝ) (P : MeasureTheory.Measure Ω) (Iraw : Ω → ℝ) : Prop :=
  IsDoubleKernelIntegral logInv W W' P Iraw

/-- Predicate asserting that `Idot` is the `L^2(P)` truncated planar dot-product double Ito
integral `(2 pi)^{-1} int_0^1 int_0^1 log_+(|W_s - W'_t|^{-1}) (dW_s . dW'_t)` corresponding to
the singular Ito core of the mutual Amperean area of two independent planar Brownian motions. -/
def IsMutualAmpereanIto {Ω : Type*} [MeasurableSpace Ω]
    (W W' : ℝ → Ω → ℝ × ℝ) (P : MeasureTheory.Measure Ω) (Idot : Ω → ℝ) : Prop :=
  MeasureTheory.MemLp Idot 2 P ∧
  Filter.Tendsto
    (fun n : ℕ => ∫ ω,
      ((2 * Real.pi)⁻¹ *
        (dyadicDoubleSum logPlusInv W W' n ω + dyadicDoubleSumSecond logPlusInv W W' n ω) -
        Idot ω) ^ 2 ∂P)
    Filter.atTop (nhds 0)

/-- Heat-kernel regularized planar mutual intersection local time
`J_eps = int_0^1 int_0^1 p_eps(W_s - W'_t) ds dt` on `[0, 1]^2`. -/
noncomputable def approxIntersectionLocalTime {Ω : Type*}
    (W W' : ℝ → Ω → ℝ × ℝ) (ε : ℝ) (ω : Ω) : ℝ :=
  ∫ s in Set.Icc (0 : ℝ) 1, ∫ t in Set.Icc (0 : ℝ) 1,
    planarHeatKernel ε (W s ω) (W' t ω)

/-- Predicate asserting that `J` is the planar mutual intersection local time between `W` and `W'`
on `[0, 1]^2`: `J` lies in `L^2(P)`, is almost surely nonnegative, and is the `L^2(P)` limit of
`approxIntersectionLocalTime W W' eps` as `eps -> 0+`. -/
def IsIntersectionLocalTime {Ω : Type*} [MeasurableSpace Ω]
    (W W' : ℝ → Ω → ℝ × ℝ) (P : MeasureTheory.Measure Ω) (J : Ω → ℝ) : Prop :=
  MeasureTheory.MemLp J 2 P ∧
  (∀ᵐ ω ∂P, 0 ≤ J ω) ∧
  Filter.Tendsto
    (fun ε : ℝ => ∫ ω, (approxIntersectionLocalTime W W' ε ω - J ω) ^ 2 ∂P)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- Joint exponential moment `E[exp(lam * I - mu * J)]` valued in `[0, infinity]`. -/
noncomputable def expMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (I J : Ω → ℝ) (lam mu : ℝ) : ENNReal :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * I ω - mu * J ω)) ∂P

/-- Critical exponential-moment threshold `sup {r >= 0 : E[exp(r * I - mu * J)] < infinity}` at
intersection-local-time damping parameter `mu`. -/
noncomputable def critLambda {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (I J : Ω → ℝ) (mu : ℝ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ expMoment P I J r mu < ⊤}

/-- Arc-length energy-to-kernel ratio `(1 + q) / (2 pi^2 q) * L(q)^2` for a pair of confocal
ellipses of aspect ratio `q = b / a` with perimeter `L(q) = int_0^{2 pi} sqrt(sin^2 + q^2 cos^2)`.
-/
noncomputable def ellipseRatio (q : ℝ) : ℝ :=
  (1 + q) / (2 * Real.pi ^ 2 * q) *
    (∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi),
      Real.sqrt (Real.sin θ ^ 2 + q ^ 2 * Real.cos θ ^ 2)) ^ 2

/-- Variational confocal-ellipse divergence threshold `inf_{q in (0, 1)} ellipseRatio q`
(`approx 3.52111 < 71 / 20`). -/
noncomputable def ellipseThreshold : ℝ :=
  sInf (ellipseRatio '' Set.Ioo 0 1)

/-- Closed-form exponential-moment majorant for `E[exp(lam * I)]` across `|lam| < 1 / (3 * pi)`,
obtained from the regularized harmonic-conjugate decomposition and Holder separation. -/
noncomputable def smallLambdaBound (lam : ℝ) : ℝ :=
  let δ : ℝ := (1 - 3 * Real.pi * |lam|) / 2
  Real.exp (4 * lam ^ 2 / δ) * (1 - 9 * Real.pi ^ 2 * lam ^ 2 / (1 - δ)) ^ (-(1 / 4 : ℝ))

private def s1_m (t : ℝ) : ℝ := max 0 (t * (1 - t))
private def s1_v (t : ℝ) : ℝ := 30 * s1_m t ^ 2
private noncomputable def s1_u (t : ℝ) : ℝ := ∫ s in 0..t, s1_v s
private noncomputable def s1_p0 (δ t : ℝ) : ℝ := ∫ s in 0..t, s1_u (s / δ)
private noncomputable def s1_R (ε : ℝ) (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + z.2 ^ 2 + ε ^ 2
private noncomputable def s1_g (ε : ℝ) (z : ℝ × ℝ) : ℝ := -(Real.log (s1_R ε z) / 2)
private noncomputable def s1_H (ε δ : ℝ) (z : ℝ × ℝ) : ℝ :=
 (2 * ε ^ 2 + s1_v (s1_g ε z / δ) / δ * s1_R ε z) / (2 * s1_R ε z ^ 2)
private noncomputable def s1_Ksmooth (ε δ : ℝ) (z : ℝ × ℝ) : ℝ :=
 ∫ u in 0..z.1, s1_p0 δ (s1_g ε (u, z.2))
private noncomputable def s1_psiSmooth (ε δ y : ℝ) : ℝ := ∫ u : ℝ, s1_H ε δ (u, y)
private theorem s1_ii {f : ℝ → ℝ} (h : Continuous f) {a b : ℝ} :
 IntervalIntegrable f MeasureTheory.volume a b := h.intervalIntegrable a b
private theorem s1_ci {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) :
 ∫ t in Set.Icc a b, f t = ∫ t in a..b, f t :=
 MeasureTheory.integral_Icc_eq_integral_Ioc.trans (intervalIntegral.integral_of_le h).symm
private theorem s1_rp {ε : ℝ} (h : 0 < ε) (z : ℝ × ℝ) : 0 < s1_R ε z := by unfold s1_R; positivity
private theorem s1_s0 {ε : ℝ} {z : ℝ × ℝ} (h : 1 ≤ z.1 ^ 2 + z.2 ^ 2) : s1_g ε z ≤ 0 :=
 neg_nonpos.mpr (div_nonneg (Real.log_nonneg (by unfold s1_R; linarith [sq_nonneg ε])) zero_le_two)
open intervalIntegral in
private theorem s1_in {f : ℝ → ℝ} (h : ∀ u, f (-u) = f u) (x : ℝ) :
 ∫ u in 0..(-x), f u = -(∫ u in 0..x, f u) := by
 rw [integral_symm (-x), neg_inj]; simpa [h] using (integral_comp_neg f (a := 0) (b := x)).symm
open MeasureTheory intervalIntegral in
private theorem s1_ic {f : ℝ → ℝ} (c : Continuous f) {a : ℝ} (z : ∀ s, a < s → f s = 0) :
 (∀ {t}, a ≤ t → ∫ s in 0..t, f s = ∫ s in 0..a, f s) ∧
  ((∀ s, 0 ≤ f s) → ∀ {x}, 0 ≤ x → ∫ s in 0..x, f s ≤ ∫ s in 0..a, f s) :=
 have j : ∀ {t}, a ≤ t → ∫ s in 0..t, f s = ∫ s in 0..a, f s := fun h => by
  rw [← integral_add_adjacent_intervals (s1_ii c) (s1_ii c), integral_of_le h,
   setIntegral_eq_zero_of_forall_eq_zero fun _ m => z _ m.1, add_zero]
 ⟨j, fun n _ g => (le_total _ a).elim (fun h => integral_mono_interval le_rfl g h
  (.of_forall fun _ => n _) (s1_ii c)) fun h => (j h).le⟩
open intervalIntegral in
private theorem s1_em {f h : ℝ → ℝ} (cf : Continuous f) (ch : Continuous h) (e : ∀ u, f (-u) = f u)
 (b : ∀ u, |f u| ≤ h u) (x : ℝ) : |∫ u in 0..x, f u| ≤ ∫ u in 0..|x|, h u :=
 have q : ∀ t ≥ 0, |∫ u in 0..t, f u| ≤ ∫ u in 0..t, h u := fun _ p =>
  (norm_integral_le_integral_norm p).trans (integral_mono_on p (s1_ii cf.norm) (s1_ii ch)
   fun _ _ => b _)
 (le_total 0 x).elim (fun p => (abs_of_nonneg p).symm ▸ q x p) fun p => by
  simpa [s1_in e, abs_of_nonpos p] using q (-x) (neg_nonneg.mpr p)
open intervalIntegral in
private theorem s1_ib {g : ℝ → ℝ} {C : ℝ} (c : Continuous g) (e : ∀ u, g (-u) = g u)
 (b : ∀ u, |g u| ≤ C) (z : ∀ u, 1 < u → g u = 0) (x : ℝ) : |∫ u in 0..x, g u| ≤ C :=
 (s1_em c c.norm e (fun _ => le_rfl) x).trans (((s1_ic c.norm fun _ k => by simp [z _ k]).2
  (fun _ => abs_nonneg _) (abs_nonneg x)).trans (by
  simpa using integral_mono_on zero_le_one (s1_ii c.norm) intervalIntegrable_const fun _ _ => b _))
private theorem s1_fd {f : ℝ → ℝ} (c : Continuous f) (t : ℝ) :
 HasDerivAt (fun x => ∫ s in 0..x, f s) (f t) t :=
 intervalIntegral.integral_hasDerivAt_right (s1_ii c) (c.stronglyMeasurableAtFilter _ _)
  c.continuousAt
private theorem s1_mv {g g' : ℝ → ℝ} {C h : ℝ} (d : ∀ t, HasDerivAt g (g' t) t)
 (b : ∀ t, |t| ≤ |h| → |g' t| ≤ C) (z : g 0 = 0) : |g h| ≤ C * |h| := by
 simpa [z] using (convex_uIcc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
  (fun t _ => (d t).hasDerivWithinAt) (fun _ m => b _ (abs_le.mpr
   ⟨(le_min (neg_nonpos.mpr (abs_nonneg h)) (neg_abs_le h)).trans m.1,
    m.2.trans (max_le (abs_nonneg h) (le_abs_self h))⟩)) Set.left_mem_uIcc Set.right_mem_uIcc
private theorem s1_dc {f g : ℝ → ℝ} (d : ∀ t, HasDerivAt f (g t) t) (x t : ℝ) :
 HasDerivAt (fun s => -f (x - s)) (g (x - t)) t :=
 ((d _).comp t ((hasDerivAt_const t x).sub (hasDerivAt_id' t))).neg.congr_deriv (by simp)
private theorem s1_t0 {f g : ℝ → ℝ} {B : ℝ} (d : ∀ t, HasDerivAt f (g t) t) (b : ∀ t, |g t| ≤ B)
 (x h : ℝ) : |f x - f (x - h)| ≤ B * |h| :=
 s1_mv (g := fun s => f x + -f (x - s)) (fun t => (s1_dc d x t).const_add _) (fun _ _ => b _)
  (by simp)
private theorem s1_t1 {f0 f1 f2 : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (d0 : ∀ t, HasDerivAt f0 (f1 t) t)
 (d1 : ∀ t, HasDerivAt f1 (f2 t) t) (b : ∀ t, |f2 t| ≤ B) (x h : ℝ) :
 |f0 (x - h) - f0 x + f1 x * h| ≤ B * |h| ^ 2 := by
 rw [sq, ← mul_assoc, ← neg_neg (f0 (x - h))]; exact s1_mv (g := fun t => - -f0 (x - t) - f0 x +
  f1 x * t) (fun t => ((s1_dc d0 x t).neg.sub_const _).add ((hasDerivAt_id' t).const_mul _))
  (fun t m => by
   simpa [neg_add_eq_sub] using (s1_t0 d1 b x t).trans (mul_le_mul_of_nonneg_left m hB)) (by simp)
private theorem s1_t2 {f0 f1 f2 f3 : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (d0 : ∀ t, HasDerivAt f0 (f1 t) t)
 (d1 : ∀ t, HasDerivAt f1 (f2 t) t) (d2 : ∀ t, HasDerivAt f2 (f3 t) t) (b : ∀ t, |f3 t| ≤ B)
 (x h : ℝ) : |f0 x - f0 (x - h) - f1 x * h + f2 x * h ^ 2 / 2| ≤ B * |h| ^ 3 := by
 rw [pow_succ |h|, ← mul_assoc, sub_eq_add_neg (f0 x)]; exact s1_mv (h := h)
  (g := fun t => f0 x + -f0 (x - t) - f1 x * t + f2 x * t ^ 2 / 2)
  (fun t => ((((s1_dc d0 x t).const_add _).sub ((hasDerivAt_id' t).const_mul _)).add
   (((hasDerivAt_pow 2 t).const_mul _).div_const 2)).congr_deriv (by simp; ring)) (fun t m =>
   (s1_t1 hB d1 d2 b x t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) m 2)
    hB)) (by simp)
private theorem s1_c1 {n : ℕ} {f g : ℝ → ℝ} (d : ∀ t, HasDerivAt f (g t) t) (c : ContDiff ℝ n g) :
 ContDiff ℝ (n + 1 : ℕ) f := (contDiff_succ_iff_deriv (n := n)).mpr
  ⟨fun t => (d t).differentiableAt, by simp, (funext fun t => (d t).deriv).symm ▸ c⟩
private noncomputable def s1_d1 (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (1, 0)
private theorem s1_px {n : ℕ} {F : ℝ × ℝ → ℝ} (c : ContDiff ℝ (n + 1 : ℕ) F)
 (z : ∀ p, 1 < p.1 ^ 2 + p.2 ^ 2 → F p = 0) : ContDiff ℝ n (s1_d1 F) ∧
  (∀ x y, HasDerivAt (fun u => F (u, y)) (s1_d1 F (x, y)) x) ∧
  ∀ p, 1 < p.1 ^ 2 + p.2 ^ 2 → s1_d1 F p = 0 :=
 have q := (contDiff_succ_iff_fderiv (n := n)).mp c
 ⟨q.2.2.clm_apply contDiff_const, fun x y => (q.1 _).hasFDerivAt.comp_hasDerivAt x
  ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)), fun _ m => by
  rw [s1_d1, Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset ((isOpen_lt continuous_const
   (by fun_prop : Continuous fun w : ℝ × ℝ => w.1 ^ 2 + w.2 ^ 2)).mem_nhds m)
   fun w (k : 1 < w.1 ^ 2 + w.2 ^ 2) => z w k)]; simp⟩
open Set intervalIntegral in
private theorem s1_uv : (∀ t, 0 ≤ s1_v t ∧ s1_v t ≤ 2) ∧ ContDiff ℝ (2 : ℕ) s1_u ∧
 (∀ t, HasDerivAt s1_u (s1_v t) t) ∧ (∀ t, 0 ≤ s1_u t ∧ s1_u t ≤ 1) ∧
 (∀ t ≤ 0, s1_u t = 0) ∧ ∀ t, 1 ≤ t → s1_u t = 1 := by
 have cv : Continuous s1_v := by unfold s1_v s1_m; fun_prop
 have dq : ∀ x : ℝ, HasDerivAt (fun s => max 0 s ^ 2) (2 * max 0 x) x := fun x => by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simpa [h.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
     ((gt_mem_nhds h).mono fun _ (k : _ < 0) => by simp [k.le])
  · simpa using hasDerivAt_iff_isLittleO.mpr ((Asymptotics.isBigO_of_le' (c := 1) _ fun s => by
     rcases le_total 0 s with k | k <;> simp [k, sq_nonneg]).trans_isLittleO
     (hasDerivAt_iff_isLittleO.mp (hasDerivAt_pow 2 (0 : ℝ))))
  · simpa [h.le] using (hasDerivAt_pow 2 x).congr_of_eventuallyEq
     ((lt_mem_nhds h).mono fun _ (k : 0 < _) => by simp [k.le])
 have bv : ∀ t, 0 ≤ s1_v t ∧ s1_v t ≤ 2 := fun t => ⟨by unfold s1_v; positivity, by
  have : s1_m t ≤ 1 / 4 := max_le (by norm_num) (by nlinarith [sq_nonneg (2 * t - 1)])
  have : 0 ≤ s1_m t := le_max_left _ _; unfold s1_v; nlinarith⟩
 have vz : ∀ {t}, t * (1 - t) ≤ 0 → s1_v t = 0 := fun h => by simp [s1_v, s1_m, h]
 have u0 : ∀ t ≤ 0, s1_u t = 0 := fun _ h => by
  simp [s1_u, integral_congr fun _ m => vz (by have := (uIcc_of_ge h ▸ m).2; nlinarith)]
 have ud : s1_u 1 = 1 := by
  rw [s1_u, integral_congr fun s h => show s1_v s = 30 * s ^ 2 - 60 * s ^ 3 + 30 * s ^ 4 by
   obtain ⟨_, _⟩ := Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ h
   rw [s1_v, s1_m, max_eq_right (by nlinarith)]; ring,
   integral_add (s1_ii (by fun_prop)) (s1_ii (by fun_prop)),
   integral_sub (s1_ii (by fun_prop)) (s1_ii (by fun_prop))]; simp [integral_const_mul]; norm_num
 have ic := s1_ic cv (a := 1) fun _ h => vz (by nlinarith)
 have dv : ∀ t, HasDerivAt s1_v (30 * (2 * s1_m t * (1 - 2 * t))) t := fun t => ((dq _).comp t
  (((hasDerivAt_id' t).mul ((hasDerivAt_const t 1).sub (hasDerivAt_id' t))).congr_deriv
   (by simp; ring))).const_mul 30
 exact ⟨bv, s1_c1 (s1_fd cv) (s1_c1 dv (contDiff_zero.mpr (by unfold s1_m; fun_prop))), s1_fd cv,
  fun t => (le_total t 0).elim
  (fun h => by simp [u0 t h]) fun h => ⟨integral_nonneg h fun _ _ => (bv _).1,
   ud ▸ ic.2 (fun _ => (bv _).1) h⟩, u0, fun _ h => (ic.1 h).trans ud⟩
open intervalIntegral in
private theorem s1_pp {δ : ℝ} (d0 : 0 < δ) : ContDiff ℝ (3 : ℕ) (s1_p0 δ) ∧
 (∀ t, HasDerivAt (s1_p0 δ) (s1_u (t / δ)) t) ∧ ∀ t, 0 ≤ s1_p0 δ t ∧ s1_p0 δ t ≤ max 0 t ∧
  (t ≤ 0 → s1_p0 δ t = 0) ∧ |s1_p0 δ t - max 0 t| ≤ δ := by
 obtain ⟨_, c2, _, bu, u0, u1⟩ := s1_uv
 have cu : Continuous fun s => s1_u (s / δ) := c2.continuous.comp (by fun_prop)
 have c1 : Continuous fun s => 1 - s1_u (s / δ) := continuous_const.sub cu
 refine ⟨s1_c1 (s1_fd cu) (c2.comp (contDiff_id.div_const δ)), s1_fd cu, fun t =>
  (le_or_gt t 0).elim (fun h => by simp [s1_p0, integral_congr fun _ m => u0 _
   (div_nonpos_of_nonpos_of_nonneg (Set.uIcc_of_ge h ▸ m).2 d0.le), h, d0.le]) fun h => ?_⟩
 have l : s1_p0 δ t ≤ t := by
  simpa [s1_p0] using integral_mono_on h.le (s1_ii cu) intervalIntegrable_const fun _ _ => (bu _).2
 rw [max_eq_right h.le, abs_of_nonpos (sub_nonpos.mpr l), neg_sub, show t - s1_p0 δ t =
  ∫ s in 0..t, (1 - s1_u (s / δ)) by simp [s1_p0, integral_sub intervalIntegrable_const (s1_ii cu)]]
 exact ⟨integral_nonneg h.le fun _ _ => (bu _).1, l, fun g => (h.not_ge g).elim,
  ((s1_ic c1 (a := δ) fun _ k => sub_eq_zero.mpr (u1 _ ((one_le_div d0).mpr k.le)).symm).2
   (fun _ => sub_nonneg.mpr (bu _).2) h.le).trans (by
   simpa using integral_mono_on d0.le (s1_ii c1) intervalIntegrable_const
    fun _ _ => sub_le_self 1 (bu _).1)⟩
open Real MeasureTheory intervalIntegral in
private theorem s1_Ksmooth_abs_le {ε δ : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2))
 (hδ : δ ∈ Set.Ioo 0 (1 / 8)) (z : ℝ × ℝ) : |s1_Ksmooth ε δ z| ≤ 1 := by
 obtain ⟨c0, _, b0⟩ := s1_pp hδ.1; have pR := s1_rp hε.1
 have c : Continuous fun u => s1_p0 δ (s1_g ε (u, z.2)) :=
  c0.continuous.comp (by unfold s1_g s1_R; fun_prop (disch := intro p; exact (pR (p, z.2)).ne'))
 refine (s1_em c c (fun _ => by simp [s1_g, s1_R]) (fun _ => (abs_of_nonneg (b0 _).1).le) z.1).trans
  (((s1_ic c (a := 1) fun _ _ => (b0 _).2.2.1 (s1_s0 (by nlinarith [sq_nonneg z.2]))).2
   (fun _ => (b0 _).1) (abs_nonneg _)).trans ?_)
 rw [integral_of_le zero_le_one]; exact (setIntegral_mono_on c.integrableOn_Ioc
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp intervalIntegrable_log').neg
  measurableSet_Ioc fun u m => (b0 _).2.1.trans (max_le (neg_nonneg.mpr (log_nonpos m.1.le m.2))
   (by rw [s1_g, ← log_sqrt (pR _).le]; exact neg_le_neg (log_le_log m.1 (le_sqrt_of_sq_le
        (by unfold s1_R; linarith [sq_nonneg z.2, sq_nonneg ε])))))).trans_eq (by
  rw [← integral_of_le zero_le_one]; change ∫ u in (0 : ℝ)..1, -log u = 1
  rw [intervalIntegral.integral_neg, integral_log]; norm_num)
open MeasureTheory in
private theorem s1_hp {ε δ : ℝ} (e0 : 0 < ε) (d0 : 0 < δ) : Continuous (s1_H ε δ) ∧
 (∀ z, 0 ≤ s1_H ε δ z) ∧ ∃ b : ℝ → ℝ, Integrable b ∧ ∀ u y, ‖s1_H ε δ (u, y)‖ ≤ b u := by
 obtain ⟨bv, _⟩ := s1_uv; have pR := s1_rp e0
 have : Continuous s1_v := by unfold s1_v s1_m; fun_prop
 have nH : ∀ z, 0 ≤ s1_H ε δ z := fun z => div_nonneg (add_nonneg (by positivity)
  (mul_nonneg (div_nonneg (bv _).1 d0.le) (pR z).le)) (by positivity)
 exact ⟨by unfold s1_H s1_g s1_R; fun_prop (disch := intro z; positivity), nH, _,
  (integrable_inv_one_add_sq.comp_div e0.ne').const_mul ((1 + δ⁻¹) / ε ^ 2), fun u y => by
  have q := pR (u, y); have v2 : s1_v (s1_g ε (u, y) / δ) / δ ≤ 2 * δ⁻¹ := by
   simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right (bv _).2 (inv_nonneg.mpr d0.le)
  rw [Real.norm_eq_abs, abs_of_nonneg (nH _), show (1 + δ⁻¹) / ε ^ 2 * (1 + (u / ε) ^ 2)⁻¹ =
   (1 + δ⁻¹) / s1_R ε (u, 0) by unfold s1_R; have := e0.ne'; field_simp; ring]
  exact ((div_le_div_iff₀ (by positivity) q).mpr (by
   unfold s1_R; nlinarith [sq_nonneg u, sq_nonneg y, mul_le_mul_of_nonneg_right v2 q.le])).trans
   (div_le_div_of_nonneg_left (by positivity) (pR _) (by unfold s1_R; linarith [sq_nonneg y]))⟩
open Set Filter Real ENNReal MeasureTheory in
open scoped Real in
private theorem s1_psiSmooth_props {ε δ : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2))
 (hδ : δ ∈ Set.Ioo 0 (1 / 8)) :
 Continuous (s1_psiSmooth ε δ) ∧ (∀ y : ℝ, 0 ≤ s1_psiSmooth ε δ y) ∧
 (∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, s1_psiSmooth ε δ y ≤ M) ∧
 MeasureTheory.Integrable (s1_psiSmooth ε δ) ∧ ∫ y : ℝ, s1_psiSmooth ε δ y = 2 * Real.pi := by
 have e0 := hε.1; have d0 := hδ.1; obtain ⟨_, _, du, _, u0, u1⟩ := s1_uv
 obtain ⟨cH, nH, bd, ib, hb⟩ := s1_hp e0 d0; let g (r : ℝ) := r * s1_H ε δ (r, 0)
 let Q (r : ℝ) := -((ε ^ 2 * (r ^ 2 + ε ^ 2)⁻¹ + s1_u (-(log (r ^ 2 + ε ^ 2) / 2) / δ)) / 2)
 have dQ : ∀ r, HasDerivAt Q (g r) r := fun r => by
  have q := ((hasDerivAt_pow 2 r).add_const (ε ^ 2)).congr_deriv (show _ = 2 * r by simp)
  have p : r ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have := d0.ne'; exact (((((q.inv p).const_mul (ε ^ 2)).add ((du _).comp r
   (((q.log p).div_const 2).neg.div_const δ))).div_const 2).neg).congr_deriv (show _ = g r by
   simp only [g, s1_H, s1_g, s1_R, zero_pow two_ne_zero, add_zero, Pi.neg_apply]; field_simp; ring)
 have tQ : Tendsto Q atTop (nhds 0) := by
  simpa using ((((tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).atTop_add
   (tendsto_const_nhds (x := ε ^ 2)))).const_mul (ε ^ 2)).div_const 2).neg).congr'
   ((eventually_ge_atTop 1).mono fun r hr => by
    dsimp only [Q, Function.comp_apply]; rw [u0 _ (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
     (div_nonneg (log_nonneg (by nlinarith [sq_nonneg ε])) zero_le_two)) d0.le), add_zero])
 have ng : ∀ r > 0, 0 ≤ g r := fun _ h => mul_nonneg h.le (nH _)
 have ig := integrableOn_Ioi_deriv_of_nonneg' (fun r _ => dQ r) ng tQ
 have vg : ∫ r in Ioi 0, g r = 1 := by
  have : log ε < -δ := log_exp (-δ) ▸ log_lt_log e0
   (by linarith [add_one_lt_exp (neg_ne_zero.mpr d0.ne'), hε.2, hδ.2])
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => dQ r) ig tQ]
  rw [show Q 0 = -((1 + s1_u (-log ε / δ)) / 2) by
   simp [Q, mul_inv_cancel₀ (sq_pos_of_pos e0).ne', log_pow],
   u1 _ ((one_le_div d0).mpr (by linarith))]; norm_num
 have lH : ∫⁻ z, ENNReal.ofReal (s1_H ε δ z) = ENNReal.ofReal (2 * π) := by
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target, setLIntegral_congr_fun
   (measurableSet_Ioi.prod measurableSet_Ioo) (g := fun p => ENNReal.ofReal (g p.1) * 1) fun ⟨r, θ⟩
    m => by
    simp [smul_eq_mul, ← ofReal_mul m.1.le, polarCoord_symm_apply, g, s1_H, s1_g, s1_R,
     show (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 by nlinarith [sin_sq_add_cos_sq θ]],
   Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_mul
    (by fun_prop : Measurable fun r => ENNReal.ofReal (g r)).aemeasurable aemeasurable_one,
   ← ofReal_integral_eq_lintegral_ofReal ig (ae_restrict_of_forall_mem measurableSet_Ioi ng),
   vg, ofReal_one, one_mul, lintegral_one, Measure.restrict_apply_univ, volume_Ioo]; congr 1; ring
 have iH : Integrable (s1_H ε δ) := ⟨cH.aestronglyMeasurable, by
  rw [HasFiniteIntegral]; simp_rw [fun z => Real.enorm_eq_ofReal (nH z)]; exact lH ▸ ofReal_lt_top⟩
 have m1 : ∀ y, AEStronglyMeasurable (fun u => s1_H ε δ (u, y)) volume :=
  fun _ => (cH.comp (by fun_prop)).aestronglyMeasurable
 exact ⟨continuous_of_dominated m1 (fun y => .of_forall fun u => hb u y) ib
  (.of_forall fun _ => cH.comp (by fun_prop)), fun _ => integral_nonneg fun _ => nH _,
  ⟨∫ u, bd u, integral_nonneg fun u => (norm_nonneg _).trans (hb u 0), fun y =>
   integral_mono (ib.mono' (m1 y) (.of_forall fun u => hb u y)) ib
    fun u => (le_norm_self _).trans (hb u y)⟩, iH.integral_prod_right,
  (integral_prod_symm _ iH).symm.trans (by rw [← Measure.volume_eq_prod,
   integral_eq_lintegral_of_nonneg_ae (.of_forall nH) cH.aestronglyMeasurable, lH,
   toReal_ofReal (by positivity)])⟩
open Set Real MeasureTheory intervalIntegral in
open scoped Real in
private theorem s1_Ksmooth_taylor2 {ε δ : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2))
 (hδ : δ ∈ Set.Ioo 0 (1 / 8)) :
 ∃ (kx qy dxx dxy dyy : ℝ × ℝ → ℝ) (M : ℝ),
  0 ≤ M ∧ Continuous kx ∧ Continuous qy ∧ Continuous dxx ∧ Continuous dxy ∧ Continuous dyy ∧
  (∀ z : ℝ × ℝ, |kx z| ≤ M ∧ |qy z| ≤ Real.pi / 2 ∧ |dxx z| ≤ M ∧ |dxy z| ≤ M ∧ |dyy z| ≤ M) ∧
  (∀ z : ℝ × ℝ, |dxx z + dyy z| ≤ s1_psiSmooth ε δ z.2) ∧
  (∀ z h : ℝ × ℝ, |-(s1_Ksmooth ε δ (z.1 - h.1, z.2 - h.2)) + s1_Ksmooth ε δ z -
   (kx z * h.1 + qy z * h.2 - (dxx z * h.1 ^ 2 + 2 * dxy z * h.1 * h.2 + dyy z * h.2 ^ 2) / 2)| ≤
   M * (|h.1| ^ 3 + |h.2| ^ 3)) ∧
  (∀ z : ℝ × ℝ, |kx z - regLogPlusInv ε z (0, 0)| ≤ 2 * δ / ε) := by
 have d0 := hδ.1; obtain ⟨c0, p0d, b0⟩ := s1_pp d0; obtain ⟨bv, _, du, bu, _⟩ := s1_uv
 obtain ⟨cH, nH, _, ib, hb⟩ := s1_hp hε.1 d0; have pR := s1_rp hε.1
 let R := s1_R ε; let G := s1_g ε; let kx (z : ℝ × ℝ) := s1_p0 δ (G z)
 have k3 : ContDiff ℝ (3 : ℕ) kx :=
  c0.comp (by unfold G s1_g s1_R; fun_prop (disch := intro z; exact (pR z).ne'))
 have zk : ∀ z : ℝ × ℝ, 1 < z.1 ^ 2 + z.2 ^ 2 → kx z = 0 := fun _ h => (b0 _).2.2.1 (s1_s0 h.le)
 obtain ⟨d2, dk, zd⟩ := s1_px k3 zk; obtain ⟨f1, dd, zf⟩ := s1_px d2 zd
 obtain ⟨c3, df, z3⟩ := s1_px f1 zf; let dxx := s1_d1 kx; let fx := s1_d1 dxx
 let dxy (z : ℝ × ℝ) := dxx z.swap; let fy (z : ℝ × ℝ) := fx z.swap
 obtain ⟨cm, dm, zm⟩ := s1_px (d2.comp (contDiff_snd.prodMk contDiff_fst))
  fun p h => zd p.swap (by simpa [add_comm] using h)
 have := k3.continuous; have := d2.continuous; have := f1.continuous; have := c3.continuous
 have := cm.continuous; let S (z : ℝ × ℝ) :=
  max |kx z| (max |dxx z| (max |fx z| (max |s1_d1 dxy z| |s1_d1 fx z|)))
 obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
  isCompact_Icc).exists_bound_of_continuousOn (by fun_prop : Continuous S).continuousOn
 set B := max 1 C; have B1 : 1 ≤ B := le_max_left _ _; have B0 : 0 ≤ B := zero_le_one.trans B1
 have bF : ∀ z, |kx z| ≤ B ∧ |dxx z| ≤ B ∧ |fx z| ≤ B ∧ |s1_d1 dxy z| ≤ B ∧ |s1_d1 fx z| ≤ B :=
  fun z => by
   simpa only [S, max_le_iff, and_assoc] using (le_or_gt (z.1 ^ 2 + z.2 ^ 2) 1).elim
    (fun _ => (le_abs_self _).trans ((hC z ⟨abs_le_of_sq_le_sq' (by linarith [sq_nonneg z.2])
    zero_le_one, abs_le_of_sq_le_sq' (by linarith [sq_nonneg z.1]) zero_le_one⟩).trans
    (le_max_right _ _))) fun l => by
    have m0 : s1_d1 dxy z = 0 := zm z l; simp [S, dxx, fx, zk z l, zd z l, zf z l, m0, z3 z l]
 have r1 : ∀ x y, HasDerivAt (fun u => R (u, y)) (2 * x) x := fun x y =>
  (((hasDerivAt_pow 2 x).add_const (y ^ 2)).add_const (ε ^ 2)).congr_deriv (by simp)
 have g1 : ∀ x y, HasDerivAt (fun u => G (u, y)) (-x / R (x, y)) x := fun x y =>
  (((r1 x y).log (pR _).ne').div_const 2).neg.congr_deriv (by field_simp)
 have gs : ∀ x y, G (y, x) = G (x, y) ∧ R (y, x) = R (x, y) :=
  fun _ _ => by simp [G, R, s1_g, s1_R, add_comm]
 have de : ∀ x y, dxx (x, y) = s1_u (G (x, y) / δ) * (-x / R (x, y)) :=
  fun x y => (dk x y).unique ((p0d _).comp x (g1 x y))
 have fe : ∀ x y, fx (x, y) = (s1_v (G (x, y) / δ) / δ * x ^ 2 +
  s1_u (G (x, y) / δ) * (2 * x ^ 2 - R (x, y))) / R (x, y) ^ 2 := fun x y =>
  (dd x y).unique (((((du _).comp x ((g1 x y).div_const δ)).mul
   ((hasDerivAt_id' x).neg.div (r1 x y) (pR _).ne')).congr_deriv (by
    have := (pR (x, y)).ne'; simp only [Function.comp_def, Pi.div_apply, Pi.neg_apply]
    field_simp; ring)).congr_of_eventuallyEq
   (.of_forall fun u => de u y))
 let I (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := ∫ u in 0..z.1, F (u, z.2)
 have ic : ∀ {F}, Continuous F → Continuous (I F) := fun {F} _ => (continuous_fst.mul
  (continuous_parametric_intervalIntegral_of_continuous'
   (f := fun (z : ℝ × ℝ) r => F (z.1 * r, z.2)) (by fun_prop) 0 1)).congr fun ⟨x, y⟩ => by
   simpa using smul_integral_comp_mul_left (fun u => F (u, y)) x (a := 0) (b := 1)
 have dy : ∀ x y, HasDerivAt (fun v => kx (x, v)) (dxy (x, y)) y := fun x y => by
  simpa only [kx, dxy, Prod.swap_prod_mk, fun v => (gs x v).1] using dk y x
 refine ⟨kx, I dxy, dxx, dxy, I fy, 2 * B, by linarith, by fun_prop, ic (by fun_prop), by fun_prop,
  by fun_prop, ic (by fun_prop), fun z => ⟨by linarith [(bF z).1], ?_, by linarith [(bF z).2.1],
   by linarith [(bF z.swap).2.1], (s1_ib (by fun_prop) (fun _ => by simp [fe, G, R, s1_g, s1_R])
    (fun u => (bF (z.2, u)).2.2.1) (fun u _ => zf (z.2, u) (by nlinarith [sq_nonneg z.2]))
    z.1).trans (by linarith)⟩, fun z => ?_, fun z h => ?_, fun z => ?_⟩
 · have := hε.1; set b := √(z.2 ^ 2 + ε ^ 2)
   have bq : b ^ 2 = z.2 ^ 2 + ε ^ 2 := sq_sqrt (by positivity)
   exact (s1_em (f := fun u => dxy (u, z.2)) (h := fun u => b / (b ^ 2 + u ^ 2)) (by fun_prop)
    (continuous_const.div (by fun_prop) fun _ => by rw [bq]; positivity)
    (fun _ => by simp [dxy, de, G, R, s1_g, s1_R]) (fun u => by
     have rp := pR (u, z.2)
     rw [show dxy (u, z.2) = s1_u (G (u, z.2) / δ) * (-z.2 / R (u, z.2)) by
      simp only [dxy, Prod.swap_prod_mk, de, (gs u z.2).1, (gs u z.2).2], abs_mul,
      abs_of_nonneg (bu _).1, abs_div, abs_neg, abs_of_pos rp,
      show b ^ 2 + u ^ 2 = R (u, z.2) by rw [bq]; unfold R s1_R; ring]
     exact (mul_le_of_le_one_left (by positivity) (bu _).2).trans (div_le_div_of_nonneg_right
      (abs_le_sqrt (by linarith [sq_nonneg ε])) rp.le)) z.1).trans
    (by have : b ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
        simp [integral_div_sq_add_sq, (arctan_lt_pi_div_two _).le])
 · let f (u : ℝ) := fx (u, z.2) + fy (u, z.2)
   have hc : Continuous fun u => s1_H ε δ (u, z.2) := cH.comp (by fun_prop)
   have i1 := s1_ii (f := fun u => fx (u, z.2)) (by fun_prop) (a := 0) (b := z.1)
   rw [show dxx z + I fy z = ∫ u in 0..z.1, f u by rw [integral_add i1 (s1_ii (by fun_prop)),
    integral_eq_sub_of_hasDerivAt (fun u _ => dd u z.2) i1]; simp [dxx, de, I]]
   refine (s1_em (by fun_prop) (hc.const_mul 2) (fun _ => by simp [f, fy, fe, G, R, s1_g, s1_R])
    (fun u => ?_) z.1).trans ?_
   · set s := G (u, z.2) / δ; have np : 0 ≤ s1_v s / δ := div_nonneg (bv s).1 d0.le
     have r0 : u ^ 2 + z.2 ^ 2 ≤ R (u, z.2) := by unfold R s1_R; linarith [sq_nonneg ε]
     rw [show f u = (s1_v s / δ * (u ^ 2 + z.2 ^ 2) - s1_u s * (2 * ε ^ 2)) / R (u, z.2) ^ 2 by
      simp only [f, fy, Prod.swap_prod_mk, fe, (gs u z.2).1, (gs u z.2).2, s]; unfold R s1_R; ring,
      show 2 * s1_H ε δ (u, z.2) = (2 * ε ^ 2 + s1_v s / δ * R (u, z.2)) / R (u, z.2) ^ 2 by
       dsimp only [s1_H, s, G, R]; ring, abs_div, abs_of_pos (sq_pos_of_pos (pR _))]
     exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by
      nlinarith [(bu s).2, sq_nonneg ε, mul_nonneg np (by positivity : 0 ≤ u ^ 2 + z.2 ^ 2)], by
      nlinarith [(bu s).1, sq_nonneg ε, mul_le_mul_of_nonneg_left r0 np]⟩) (sq_nonneg _)
   · set x := |z.1|
     rw [intervalIntegral.integral_const_mul, show 2 * ∫ u in 0..x, s1_H ε δ (u, z.2) =
      ∫ u in Ioc (-x) x, s1_H ε δ (u, z.2) by
      have en : ∫ u in (-x)..0, s1_H ε δ (u, z.2) = ∫ u in 0..x, s1_H ε δ (u, z.2) := by
       simpa [s1_H, s1_g, s1_R] using
        integral_comp_neg (fun u => s1_H ε δ (u, z.2)) (a := -x) (b := 0)
      rw [← integral_of_le (by linarith [abs_nonneg z.1]), ← integral_add_adjacent_intervals
       (a := -x) (b := 0) (c := x) (s1_ii hc) (s1_ii hc), en, two_mul]]
     exact setIntegral_le_integral (ib.mono' hc.aestronglyMeasurable (.of_forall fun u => hb u z.2))
      (.of_forall fun _ => nH _)
 · obtain ⟨x, y⟩ := z; set w := y - h.2; let K := s1_Ksmooth ε δ
   let r (u : ℝ) := kx (u, y) - kx (u, w) - dxy (u, y) * h.2 + fy (u, y) * (h.2 ^ 2 / 2)
   set t1 := K (x, y) - K (x, w) - I dxy (x, y) * h.2 + I fy (x, y) * h.2 ^ 2 / 2
   set t2 := K (x, w) - K (x - h.1, w) - kx (x, w) * h.1 + dxx (x, w) * h.1 ^ 2 / 2
   set t3 := kx (x, w) - kx (x, y) + dxy (x, y) * h.2; set t4 := dxx (x, y) - dxx (x, w)
   have q1 : |t1| ≤ B * |h.2| ^ 3 := (show ∫ u in 0..x, r u = t1 by
    rw [integral_add (s1_ii (by fun_prop)) (s1_ii (by fun_prop)), integral_sub (s1_ii (by fun_prop))
     (s1_ii (by fun_prop)), integral_sub (s1_ii (by fun_prop)) (s1_ii (by fun_prop)),
     intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, ← mul_div_assoc]
    rfl) ▸ s1_ib (by fun_prop) (fun _ => by simp [r, kx, dxy, de, fy, fe, G, R, s1_g, s1_R])
     (fun u => by simpa [r, w, fy, fx, dxx, mul_div_assoc] using s1_t2 B0 (dy u) (fun v => dd v u)
                   (fun v => df v u) (fun v => (bF (v, u)).2.2.2.2) y h.2)
     (fun u _ => by simp [r, dxy, fy, dxx, fx, zk (u, y) (by nlinarith [sq_nonneg y]),
      zk (u, w) (by nlinarith [sq_nonneg w]), zd (y, u) (by nlinarith [sq_nonneg y]),
      zf (y, u) (by nlinarith [sq_nonneg y])]) x
   have q2 := s1_t2 B0 (s1_fd (f := fun u => kx (u, w)) (by fun_prop))
    (fun u => dk u w) (fun u => dd u w) (fun u => (bF (u, w)).2.2.1) x h.1
   have q3 := (abs_mul t3 h.1).trans_le (mul_le_mul_of_nonneg_right
    (s1_t1 B0 (dy x) (fun v => dd v x) (fun v => (bF (v, x)).2.2.1) y h.2) (abs_nonneg _))
   have q4 : |t4 * (h.1 ^ 2 / 2)| ≤ B * |h.2| * |h.1| ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h.1 ^ 2 / 2), ← sq_abs]
    exact (mul_le_mul_of_nonneg_right (s1_t0 (fun v => dm v x) (fun v => (bF (v, x)).2.2.2.1)
     y h.2) (by positivity)).trans (by nlinarith [mul_nonneg B0 (abs_nonneg h.2), sq_nonneg |h.1|])
   rw [show -K (x - h.1, w) + K (x, y) - (kx (x, y) * h.1 + I dxy (x, y) * h.2 - (dxx (x, y) *
    h.1 ^ 2 + 2 * dxy (x, y) * h.1 * h.2 + I fy (x, y) * h.2 ^ 2) / 2) =
    t1 + t2 + (t3 * h.1 + t4 * (h.1 ^ 2 / 2)) by
    ring]
   have : |h.1| ^ 2 * |h.2| + |h.1| * |h.2| ^ 2 ≤ |h.1| ^ 3 + |h.2| ^ 3 := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ |h.1| + |h.2|) (sq_nonneg (|h.1| - |h.2|))]
   exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add q1 q2))
    ((abs_add_le _ _).trans (add_le_add q3 q4)))).trans
    (by linarith [mul_le_mul_of_nonneg_left this B0])
 · simpa only [kx, regLogPlusInv, sub_zero, show G z = -log √(z.1 ^ 2 + z.2 ^ 2 + ε ^ 2) by
    dsimp only [G, s1_g]; rw [← log_sqrt (pR z).le]; rfl] using
    (b0 (G z)).2.2.2.trans ((le_div_iff₀ hε.1).mpr (by nlinarith [hε.2]))
private def s1_cl (t : ℝ) : ℝ := max 0 (min 1 t)
private theorem s1_cm (t : ℝ) : s1_cl t ∈ Set.Icc 0 1 :=
 ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private theorem s1_ce {t : ℝ} (h : t ∈ Set.Icc 0 1) : s1_cl t = t := by
 rw [s1_cl, min_eq_right h.2, max_eq_right h.1]
private noncomputable def s1_it : ∀ m : ℕ, ((Fin m → ℝ) → ENNReal) → ℝ → ENNReal
 | 0, g, _ => g Fin.elim0
 | m + 1, g, a => ∫⁻ t in Set.Ioo a 1, s1_it m (fun s => g (Fin.cons t s)) t
private def s1_gp (f : ℝ → ℝ) : ∀ m : ℕ, ℝ → (Fin m → ℝ) → ℝ
 | 0, _, _ => 1
 | m + 1, z, x => f (z - x 0) * s1_gp f m (z - x 0) (Fin.tail x)
private def s1_df : ∀ {m : ℕ}, ℝ → (Fin m → ℝ) → Fin m → ℝ
 | 0, _, _, i => i.elim0
 | _ + 1, a, r, i => Fin.cases (r 0 - a) (s1_df (r 0) (Fin.tail r)) i
private theorem s1_de : ∀ {m : ℕ} (a : ℝ) (r : Fin m → ℝ) (i : Fin m),
 s1_df a r i = r i - Fin.cons (α := fun _ => ℝ) a r i.castSucc
 | 0, _, _, i => i.elim0
 | m + 1, _, r, i => Fin.cases rfl (fun j => (s1_de (r 0) (Fin.tail r) j).trans (by
  cases m with | zero => exact j.elim0 | succ => exact Fin.cases rfl (fun _ => rfl) j)) i
private theorem s1_mc {X : Type*} [MeasurableSpace X] {m : ℕ} {H : X × (Fin (m + 1) → ℝ) → ENNReal}
 (h : Measurable H) : Measurable fun p : (X × ℝ) × (Fin m → ℝ) => H (p.1.1, Fin.cons p.1.2 p.2) :=
 h.comp (measurable_fst.fst.prodMk (measurable_pi_iff.mpr (Fin.cases measurable_fst.snd
  fun j => (measurable_pi_apply j).comp measurable_snd)))
private theorem s1_mp {f : ℝ → ℝ} (c : Continuous f) :
 ∀ m, Measurable fun p : ℝ × (Fin m → ℝ) => s1_gp f m p.1 p.2
 | 0 => measurable_const
 | m + 1 =>
  have q := measurable_fst.sub ((measurable_pi_apply (0 : Fin (m + 1))).comp measurable_snd)
  (c.measurable.comp q).mul ((s1_mp c m).comp (q.prodMk
   (measurable_pi_lambda _ fun i : Fin m => (measurable_pi_apply i.succ).comp measurable_snd)))
open Set MeasureTheory in
private theorem s1_im {X : Type*} [MeasurableSpace X] : ∀ (m : ℕ) {H : X × (Fin m → ℝ) → ENNReal},
 Measurable H → Measurable fun p : X × ℝ => s1_it m (fun s => H (p.1, s)) p.2
 | 0, _, h => h.comp (measurable_fst.prodMk measurable_const)
 | m + 1, H, h => by
  have q : Measurable fun w : (X × ℝ) × ℝ => (Ioo w.1.2 1).indicator
   (fun u => s1_it m (fun r => H (w.1.1, Fin.cons u r)) u) w.2 :=
   Measurable.ite ((measurableSet_lt measurable_fst.snd measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_const)) ((s1_im m (s1_mc h)).comp
    ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_snd)) measurable_const
  simpa only [s1_it, lintegral_indicator measurableSet_Ioo] using q.lintegral_prod_right'
private theorem s1_pl : ∀ (m : ℕ) {c : ENNReal}, c ≠ ⊤ → ∀ g a,
 s1_it m (fun s => c * g s) a = c * s1_it m g a
 | 0, _, _, _, _ => rfl
 | m + 1, _, h, _, _ => by simp only [s1_it, s1_pl m h, MeasureTheory.lintegral_const_mul' _ _ h]
open Set ENNReal MeasureTheory intervalIntegral in
private theorem s1_io {g : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (c : Continuous g)
 (n : ∀ t ∈ Ioo a b, 0 ≤ g t) : ∫⁻ t in Ioo a b, ENNReal.ofReal (g t) = ENNReal.ofReal (∫ t in a..b,
  g t) := by
 rw [← ofReal_integral_eq_lintegral_ofReal (c.integrableOn_Ioc.mono_set Ioo_subset_Ioc_self)
  (ae_restrict_of_forall_mem measurableSet_Ioo n), ← integral_Ioc_eq_integral_Ioo, integral_of_le h]
open Set Real Finset in
private theorem s1_bhl {c : ℝ} (c0 : 0 ≤ c) (hc : c < 1) (n : ℕ) :
 ∑ k ∈ range (n + 1), (2 * k).factorial / (4 ^ k * (k.factorial : ℝ) ^ 2) * c ^ k ≤
  (1 - c) ^ (-(1 / 2 : ℝ)) := by
 let a (k : ℕ) : ℝ := (2 * k).factorial / (4 ^ k * (k.factorial : ℝ) ^ 2)
 let P (m : ℕ) (t : ℝ) := ∑ k ∈ range (m + 1), a k * t ^ k
 have d0 : ∀ {t : ℝ}, t < 1 → HasDerivAt (fun x => √(1 - x)) (-(1 / 2) / √(1 - t)) t :=
  fun {t} h => (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).sqrt
   (by simp; linarith)).congr_deriv (by simp; ring)
 have dg : ∀ m {t}, t < 1 → HasDerivAt (fun x => √(1 - x) * P m x)
  (-((m + 1 / 2 : ℝ) * a m * t ^ m) / √(1 - t)) t := fun m => by
  induction m with
  | zero => intro _ h; simpa [P, a] using d0 h
  | succ m ih =>
   intro t h; have q : 0 < 1 - t := by linarith
   have := (sqrt_pos.mpr q).ne'; have h2 := sq_sqrt q.le
   have : (m.factorial : ℝ) ≠ 0 := by positivity
   have b : ((m : ℝ) + 1) * a (m + 1) = (m + 1 / 2) * a m := by
    dsimp only [a]; rw [Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ,
     Nat.factorial_succ m, pow_succ]; push_cast; field_simp; ring
   rw [show (fun x => √(1 - x) * P (m + 1) x) = fun x => √(1 - x) * P m x +
    √(1 - x) * (a (m + 1) * x ^ (m + 1)) by ext x; dsimp only [P]; rw [sum_range_succ, mul_add]]
   exact ((ih h).add ((d0 h).mul ((hasDerivAt_pow (m + 1) t).const_mul _))).congr_deriv
    (by generalize a (m + 1) = w, a m = u at b ⊢; push_cast; field_simp; rw [h2]
        linear_combination 2 * t ^ m * b)
 have p : 0 < 1 - c := by linarith
 rw [rpow_neg p.le, ← sqrt_eq_rpow, ← one_div]; refine (le_div_iff₀' (sqrt_pos.mpr p)).mpr ?_
 have z : P n 0 = 1 := by
  induction n with
  | zero => simp [P, a]
  | succ m ih => dsimp only [P] at ih ⊢; rw [sum_range_succ, ih, zero_pow m.succ_ne_zero]; ring
 have q := antitoneOn_of_deriv_nonpos (convex_Icc 0 c)
  (fun _ m => (dg n (m.2.trans_lt hc)).continuousAt.continuousWithinAt)
  (fun _ m => (dg n ((interior_subset m).2.trans_lt hc)).differentiableAt.differentiableWithinAt)
  (fun _ h => by
   have m : _ ∈ Icc 0 c := interior_subset h; rw [(dg n (m.2.trans_lt hc)).deriv]
   exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by have := m.1; positivity))
    (sqrt_nonneg _))
  (left_mem_Icc.mpr c0) (right_mem_Icc.mpr c0) c0
 dsimp only at q; rwa [z, sub_zero, sqrt_one, one_mul] at q
open Real ENNReal MeasureTheory ProbabilityTheory in
open scoped Real in
private theorem s1_gcl {f : ℝ → ℝ} (fc : Continuous f) (fn : ∀ y, 0 ≤ f y) (fi : Integrable f) :
 ∀ (m : ℕ) (Δ : Fin m → ℝ), (∀ i, 0 < Δ i) → ∀ z : ℝ,
  ∫⁻ x, ENNReal.ofReal (s1_gp f m z x) ∂(Measure.pi fun i => gaussianReal 0 (Δ i).toNNReal) ≤
  ENNReal.ofReal (((∫ y, f y) / √(2 * π)) ^ m * ∏ i, (√(Δ i))⁻¹)
 | 0, _, _, _ => by simp [s1_gp]
 | m + 1, Δ, hΔ, z => by
  have : 0 ≤ ∫ y, f y := integral_nonneg fn; have d0 := hΔ 0
  have mG : ∀ q w, Measurable fun x => ENNReal.ofReal (s1_gp f q w x) :=
   fun q _ => ((s1_mp fc q).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  let C := ((∫ y, f y) / √(2 * π)) ^ m * ∏ i : Fin m, (√(Δ i.succ))⁻¹
  rw [← (measurePreserving_piFinSuccAbove (fun i => gaussianReal 0 (Δ i).toNNReal) 0).symm.map_eq,
   lintegral_map (mG _ z) e.symm.measurable, lintegral_prod (fun p => ENNReal.ofReal (s1_gp f _ z
    (e.symm p))) ((mG _ z).comp e.symm.measurable).aemeasurable]
  refine (lintegral_mono fun x => show _ ≤ ENNReal.ofReal C * ENNReal.ofReal (f (z - x)) by
   simp_rw [fun y => show ENNReal.ofReal (s1_gp f (m + 1) z (e.symm (x, y))) =
    ENNReal.ofReal (f (z - x)) * ENNReal.ofReal (s1_gp f m (z - x) y) by
    rw [s1_gp, ofReal_mul (fn _), show e.symm (x, y) 0 = x by simp [e],
     show Fin.tail (e.symm (x, y)) = y by ext i; simp [e, Fin.tail]]]
   rw [lintegral_const_mul _ (mG m _), mul_comm]
   exact mul_le_mul' (s1_gcl fc fn fi m _ (fun i => hΔ i.succ) _) le_rfl).trans ?_
  rw [lintegral_const_mul _ (by fun_prop), gaussianReal_of_var_ne_zero 0 (toNNReal_pos.mpr d0).ne',
   lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  exact (mul_le_mul' le_rfl ((lintegral_mono fun x => mul_le_mul' (ofReal_le_ofReal (by
   simpa [gaussianPDFReal, coe_toNNReal _ d0.le] using mul_le_of_le_one_right
    (by positivity : 0 ≤ (√(2 * π * Δ 0))⁻¹) (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
     (by linarith [sq_nonneg x]) (by positivity))))) le_rfl).trans_eq (by
   rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal
    (fi.comp_sub_left z) (.of_forall fun _ => fn _), integral_sub_left_eq_self f volume z,
    ← ofReal_mul (by positivity)]))).trans_eq (by
   rw [← ofReal_mul (by positivity), pow_succ, Fin.prod_univ_succ]; congr 1
   simp only [C, sqrt_mul (by positivity : 0 ≤ 2 * π), mul_inv]; ring)
open Set Real ENNReal MeasureTheory intervalIntegral in
open scoped Real in
private theorem s1_bt (k : ℕ) :
 s1_it (2 * k) (fun s => ENNReal.ofReal (∏ i, (√(s1_df 0 s i))⁻¹)) 0 = ENNReal.ofReal (π ^ k /
  k.factorial) := by
 let G (n : ℕ) := Gamma ((n : ℝ) / 2 + 1)
 have gp : ∀ n, 0 < G n := fun _ => Gamma_pos_of_pos (by positivity)
 have ge : ∀ n : ℕ, G (n + 2) = ((n : ℝ) / 2 + 1) * G n := fun n => by
  dsimp only [G]; rw [show ((n + 2 : ℕ) : ℝ) / 2 + 1 = (n / 2 + 1) + 1 by push_cast; ring,
   Gamma_add_one (by positivity)]
 have wg : ∀ m : ℕ, 2 * ∫ θ in 0..(π / 2), cos θ ^ (m + 1) = √π * G m / G (m + 1) := fun m => by
  induction m using Nat.strongRecOn with | ind m ih =>
  have g1 : G 1 = 1 / 2 * √π := by
   simp only [G, Nat.cast_one, Gamma_add_one one_half_pos.ne', Gamma_one_half_eq]
  rcases m with _ | _ | j
  · have := (sqrt_pos.mpr pi_pos).ne'; simp [G, Gamma_one, g1]; field_simp
  · rw [show (0 + 1 + 1 : ℕ) = 2 by rfl, integral_cos_sq]; change _ = √π * G 1 / G 2
    rw [g1, show G 2 = 1 by
     simpa [G, show (2 : ℝ) / 2 + 1 = (1 : ℕ) + 1 by norm_num] using Gamma_nat_eq_factorial 1]
    simp; nlinarith [sq_sqrt pi_pos.le]
  · have h := integral_cos_pow (a := 0) (b := π / 2) (j + 1)
    simp only [cos_pi_div_two, sin_zero, zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero,
     sub_zero, zero_div, zero_add] at h
    rw [h, mul_left_comm, ih j (by omega), ge j, ge (j + 1)]
    have := (gp j).ne'; have := (gp (j + 1)).ne'; push_cast; field_simp; ring
 have bt : ∀ m, ∀ a ∈ Icc (0 : ℝ) 1, s1_it m (fun s => ENNReal.ofReal (∏ i, (√(s1_df a s i))⁻¹)) a =
  ENNReal.ofReal ((√π) ^ m / G m * √(1 - a) ^ m) := fun m => by
  induction m with
  | zero => intros; simp [s1_it, G, Gamma_one]
  | succ m ih =>
   intro a ha; dsimp only [s1_it]; rcases eq_or_lt_of_le (sub_nonneg.mpr ha.2) with _ | up
   · simp [show a = 1 by linarith, zero_pow m.succ_ne_zero]
   set r := √(1 - a); have rp := sqrt_pos.mpr up; let ψ (θ : ℝ) := a + (r * sin θ) ^ 2
   have sc : ∀ {θ}, θ ∈ Ioo 0 (π / 2) → 0 < sin θ ∧ 0 < cos θ := fun h =>
    ⟨sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.1, h.2]),
     cos_pos_of_mem_Ioo ⟨by linarith [h.1, h.2], h.2⟩⟩
   have im : ψ '' Ioo 0 (π / 2) = Ioo a 1 := Subset.antisymm
    (by rintro _ ⟨θ, h, rfl⟩; obtain ⟨u, v⟩ := sc h; exact ⟨by nlinarith [mul_pos rp u], by
         nlinarith [sin_sq_add_cos_sq θ, mul_pos rp v, sq_sqrt up.le]⟩)
    (by simpa [ψ, r, mul_pow, sq_sqrt up.le] using intermediate_value_Ioo pi_div_two_pos.le
         (by fun_prop : Continuous ψ).continuousOn)
   have c0 : 0 ≤ (√π) ^ m / G m := by have := gp m; positivity
   rw [setLIntegral_congr_fun measurableSet_Ioo fun t ht => by
    simp_rw [Fin.prod_univ_succ, s1_df, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
     Fin.tail_cons, ofReal_mul (by positivity : 0 ≤ (√(t - a))⁻¹)]
    rw [s1_pl m ofReal_ne_top, ih t ⟨ha.1.trans ht.1.le, ht.2.le⟩, ofReal_mul c0, mul_left_comm,
     ← ofReal_mul (by positivity)], lintegral_const_mul' _ _ ofReal_ne_top, ← im,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo (fun θ _ =>
     show HasDerivWithinAt ψ (2 * r ^ 2 * sin θ * cos θ) _ θ by
      exact ((((hasDerivAt_sin θ).const_mul r).pow 2).const_add a).hasDerivWithinAt.congr_deriv
       (by ring)) (fun _ x _ y h => injOn_sin ⟨by linarith [x.1, x.2], x.2.le⟩
      ⟨by linarith [y.1, y.2], y.2.le⟩ (mul_left_cancel₀ rp.ne' ((sq_eq_sq₀ (by
       have := (sc x).1; positivity) (by have := (sc y).1; positivity)).mp (add_left_cancel h)))),
    setLIntegral_congr_fun measurableSet_Ioo fun θ h => show _ =
     ENNReal.ofReal (r ^ (m + 1)) * ENNReal.ofReal (2 * cos θ ^ (m + 1)) by
     obtain ⟨u, v⟩ := sc h; have := u.ne'; have := rp.ne'
     rw [abs_of_pos (by positivity), ← ofReal_mul (by positivity), ← ofReal_mul (by positivity)]
     congr 1; dsimp only [ψ]; rw [add_sub_cancel_left, show 1 - (a + (r * sin θ) ^ 2) =
      (r * cos θ) ^ 2 by nlinarith [sin_sq_add_cos_sq θ, sq_sqrt up.le], sqrt_sq (by positivity),
      sqrt_sq (by positivity), mul_pow]; field_simp; ring,
    lintegral_const_mul' _ _ ofReal_ne_top, s1_io pi_div_two_pos.le (by fun_prop) fun _ h => by
     have := (sc h).2; positivity, intervalIntegral.integral_const_mul,
    wg, ← ofReal_mul (by positivity),
    ← ofReal_mul c0]; congr 1; have := (gp m).ne'; rw [pow_succ]; field_simp; ring
 simpa [G, Nat.cast_mul, mul_div_cancel_left₀ (k : ℝ) two_ne_zero, Gamma_nat_eq_factorial, pow_mul,
  sq_sqrt pi_pos.le] using bt (2 * k) 0 ⟨le_rfl, zero_le_one⟩
open Set ENNReal MeasureTheory intervalIntegral in
private theorem s1_pr {g : ℝ → ℝ} (gc : Continuous g) (gn : ∀ t, 0 ≤ g t) :
 ∀ (m : ℕ) {a : ℝ}, a ≤ 1 → s1_it m (fun s => ENNReal.ofReal (∏ i, g (s i))) a =
  ENNReal.ofReal ((∫ t in a..1, g t) ^ m / m.factorial) := by
 let G (s : ℝ) := ∫ u in s..1, g u
 have dG : ∀ t, HasDerivAt G (-g t) t := fun t =>
  integral_hasDerivAt_left (s1_ii gc) (gc.stronglyMeasurableAtFilter _ _) gc.continuousAt
 have : Continuous G := continuous_iff_continuousAt.mpr fun t => (dG t).continuousAt
 intro m; induction m with
 | zero => intros; simp [s1_it]
 | succ m ih =>
  intro a ha; dsimp only [s1_it]; rw [setLIntegral_congr_fun measurableSet_Ioo fun t ht => by
   simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ofReal_mul (gn t)]
   rw [s1_pl m ofReal_ne_top, ih ht.2.le, ← ofReal_mul (gn t)],
   s1_io ha (by fun_prop : Continuous fun t => g t * (G t ^ m / m.factorial)) fun t ht =>
    mul_nonneg (gn t) (div_nonneg (pow_nonneg (integral_nonneg ht.2.le fun _ _ => gn _) m)
     (Nat.cast_nonneg _)),
   integral_eq_sub_of_hasDerivAt (f := fun t => -(G t ^ (m + 1) / (m + 1).factorial)) (fun t _ =>
    (((dG t).pow _).div_const _).neg.congr_deriv
     (by rw [Nat.factorial_succ]; push_cast; field_simp)) (s1_ii (by fun_prop))]
  simp [G, zero_pow m.succ_ne_zero]
open MeasureTheory in
private theorem s1_bm {Ω : Type*} [MeasurableSpace Ω] {B : ℝ → Ω → ℝ} {P : Measure Ω}
 (hB : IsStdBrownian B P) : Measurable fun p : Ω × ℝ => B (s1_cl p.2) p.1 :=
 let q (n : ℕ) (t : ℝ) := (⌊(n + 1 : ℕ) * s1_cl t⌋₊ : ℝ) / (n + 1 : ℕ)
 measurable_of_tendsto_metrizable (f := fun n p => B (q n p.2) p.1) (fun n =>
  (measurable_from_prod_countable_left (f := fun p : Ω × ℕ => B ((p.2 : ℝ) / (n + 1 : ℕ)) p.1)
   fun k => hB.2.1 ((k : ℝ) / (n + 1 : ℕ))).comp (measurable_fst.prodMk
   (Nat.floor_mono.measurable.comp
   (measurable_const.mul (by unfold s1_cl; fun_prop))))) (tendsto_pi_nhds.mpr fun ⟨ω, t⟩ =>
  have m := s1_cm t
  have fl : ∀ n : ℕ, (⌊(n + 1 : ℕ) * s1_cl t⌋₊ : ℝ) ≤ (n + 1 : ℕ) * s1_cl t :=
   fun _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) m.1)
  (hB.2.2.1 ω _ m).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨by
   simpa using (squeeze_zero_norm' (f := fun n => q n t - s1_cl t) (.of_forall fun n => by
    have p : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    rw [Real.norm_eq_abs, div_sub' p.ne', abs_div, abs_of_pos p]
    have a1 : |(⌊(n + 1 : ℕ) * s1_cl t⌋₊ : ℝ) - (n + 1 : ℕ) * s1_cl t| ≤ 1 := abs_le.mpr
     ⟨by linarith [Nat.lt_floor_add_one ((n + 1 : ℕ) * s1_cl t)], by linarith [fl n]⟩
    simpa [Nat.cast_succ] using div_le_div_of_nonneg_right a1 p.le)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).add_const (s1_cl t), .of_forall fun n =>
   ⟨by positivity, (div_le_one (by positivity)).mpr
    ((fl n).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) m.2))⟩⟩))
open Set ENNReal MeasureTheory ProbabilityTheory in
open scoped Real in
private theorem s1_gb {Ω : Type*} [MeasurableSpace Ω] {B : ℝ → Ω → ℝ} {P : Measure Ω}
 (hB : IsStdBrownian B P) {f : ℝ → ℝ} (fc : Continuous f) (fn : ∀ y, 0 ≤ f y) (fi : Integrable f)
 (y0 : ℝ) (m : ℕ) {s : Fin m → ℝ} (hs : ∀ i, s i ∈ Ioo 0 1) (sm : StrictMono s) :
 ∫⁻ ω, ENNReal.ofReal (∏ i, f (y0 - B (s1_cl (s i)) ω)) ∂P ≤
  ENNReal.ofReal (((∫ y, f y) / √(2 * π)) ^ m) * ENNReal.ofReal (∏ i, (√(s1_df 0 s i))⁻¹) := by
 have _ := hB.1; have : 0 ≤ ∫ y, f y := integral_nonneg fn; let t : Fin (m + 1) → ℝ := Fin.cons 0 s
 have tq : ∀ q a (r : Fin q → ℝ), s1_gp f q (y0 - a) (s1_df a r) = ∏ i, f (y0 - r i) := fun q => by
  induction q with
  | zero => simp [s1_gp]
  | succ _ ih => intro a r; rw [s1_gp, Fin.prod_univ_succ, show y0 - a - s1_df a r 0 = y0 - r 0 by
                  simp [s1_df]]; exact congrArg (f (y0 - r 0) * ·) (ih (r 0) (Fin.tail r))
 have dp : ∀ i, 0 < s1_df 0 s i := fun i => (s1_de 0 s i).symm ▸ sub_pos.mpr (by
  cases m with | zero => exact i.elim0 | succ =>
   exact Fin.cases (hs 0).1 (fun j => sm j.castSucc_lt_succ) i)
 let X (ω : Ω) (i : Fin m) := B (t i.succ) ω - B (t i.castSucc) ω
 have mX : ∀ i, Measurable (X · i) := fun _ => (hB.2.1 _).sub (hB.2.1 _)
 rw [lintegral_congr_ae (hB.2.2.2.1.mono fun ω h0 => congrArg ENNReal.ofReal
  (show (∏ i, f (y0 - B (s1_cl (s i)) ω)) = s1_gp f m y0 (X ω) by
   have e : s1_df (B 0 ω) (fun i => B (s i) ω) = X ω := funext fun i => (s1_de _ _ i).trans
    (by cases m with | zero => exact i.elim0 | succ => exact Fin.cases rfl (fun _ => rfl) i)
   have q := (tq m (B 0 ω) fun i => B (s i) ω).symm; rw [e, h0, sub_zero] at q
   exact (Finset.prod_congr rfl fun i _ => by rw [s1_ce ⟨(hs i).1.le, (hs i).2.le⟩]).trans q)),
  ← lintegral_map (f := fun x => ENNReal.ofReal (s1_gp f m y0 x))
   (((s1_mp fc m).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal)
   (measurable_pi_lambda X mX),
  ((iIndepFun_iff_map_fun_eq_pi_map fun i => (mX i).aemeasurable).mp (hB.2.2.2.2.2 m t
   (Fin.cases ⟨le_rfl, zero_le_one⟩ fun i => ⟨(hs i).1.le, (hs i).2.le⟩)
   (Fin.monotone_iff_le_succ.mpr fun i => sub_nonneg.mp (s1_de 0 s i ▸ (dp i).le)))).trans
   (congrArg Measure.pi (funext fun i => (s1_de 0 s i).symm ▸ hB.2.2.2.2.1 (t i.castSucc) (s i)
    (Fin.cases le_rfl (fun j => (hs j).1.le) i.castSucc)
    (sub_nonneg.mp (s1_de 0 s i ▸ (dp i).le)) (hs i).2.le))]
 exact (s1_gcl fc fn fi m _ dp y0).trans_eq (ofReal_mul (by positivity))
open Real ENNReal Finset MeasureTheory in
open scoped Real in
private theorem s1_occupation_sq_exp_le {Ω : Type*} [MeasurableSpace Ω] {B : ℝ → Ω → ℝ}
 {P : MeasureTheory.Measure Ω} (hB : IsStdBrownian B P) {f : ℝ → ℝ} (hf_cont : Continuous f)
 (hf_nn : ∀ y : ℝ, 0 ≤ f y) (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, f y ≤ M)
 (hf_int : MeasureTheory.Integrable f) {α : ℝ} (hα0 : 0 ≤ α)
 (hα : 2 * α * (∫ y : ℝ, f y) ^ 2 < 1) (y0 : ℝ) :
 ∫⁻ ω, ENNReal.ofReal (Real.exp (α * (∫ t in Set.Icc (0 : ℝ) 1, f (y0 - B t ω)) ^ 2)) ∂P ≤
  ENNReal.ofReal ((1 - 2 * α * (∫ y : ℝ, f y) ^ 2) ^ (-(1 / 2 : ℝ))) := by
 have _ := hB.1; rcases hf_bdd with ⟨_, _, _⟩; let J := ∫ y, f y
 have : 0 ≤ J := integral_nonneg hf_nn
 have sm : ∀ m {H : Ω × (Fin m → ℝ) → ENNReal} {q a}, Measurable H →
  (∀ s, (∀ i, s i ∈ Set.Ioo a 1) → StrictMono s → ∫⁻ ω, H (ω, s) ∂P ≤ q s) →
  ∫⁻ ω, s1_it m (fun s => H (ω, s)) a ∂P ≤ s1_it m q a := fun m => by
  induction m with
  | zero => exact fun _ h => h Fin.elim0 (fun i => i.elim0) fun i => i.elim0
  | succ m ih =>
   intro H _ _ h b; dsimp only [s1_it]; rw [lintegral_lintegral_swap
    (f := fun ω t => s1_it m (fun s => H (ω, Fin.cons t s)) t)
    ((s1_im m (s1_mc h)).comp (measurable_id.prodMk measurable_snd)).aemeasurable]
   exact setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun _ ht => ih
    ((s1_mc h).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)) fun s hs sr =>
    b (Fin.cons _ s) (Fin.cases ht fun j => ⟨ht.1.trans (hs j).1, (hs j).2⟩)
     (Fin.strictMono_iff_lt_succ.mpr fun i => by cases m with | zero => exact i.elim0 | succ =>
      exact Fin.cases (hs 0).1 (fun j => sr j.castSucc_lt_succ) i))
 let H (m : ℕ) (p : Ω × (Fin m → ℝ)) := ENNReal.ofReal (∏ i, f (y0 - B (s1_cl (p.2 i)) p.1))
 have mH : ∀ m, Measurable (H m) := fun _ => (Finset.measurable_prod _ fun i _ =>
  hf_cont.measurable.comp (measurable_const.sub ((s1_bm hB).comp (measurable_fst.prodMk
   ((measurable_pi_apply i).comp measurable_snd))))).ennreal_ofReal
 let c (k : ℕ) := ENNReal.ofReal (α ^ k * (2 * k).factorial / k.factorial)
 rw [lintegral_congr fun ω => show _ = ∑' k, c k * s1_it (2 * k) (fun s => H (2 * k) (ω, s)) 0 by
  rw [exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ofReal_tsum_of_nonneg (fun _ => by positivity)
   (summable_pow_div_factorial _)]; congr 1; ext k
  have : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  rw [s1_pr (g := fun t => f (y0 - B (s1_cl t) ω)) (hf_cont.comp (continuous_const.sub
   ((hB.2.2.1 ω).comp_continuous (by unfold s1_cl; fun_prop) s1_cm))) (fun _ => hf_nn _) (2 * k)
   zero_le_one, ← s1_ci zero_le_one, setIntegral_congr_fun measurableSet_Icc fun t h =>
    show f (y0 - B (s1_cl t) ω) = f (y0 - B t ω) by rw [s1_ce h], ← ofReal_mul (by positivity),
   mul_pow, ← pow_mul]; congr 1; field_simp]
 rw [lintegral_tsum fun k => Measurable.aemeasurable (by
  have := (s1_im (2 * k) (mH (2 * k))).comp (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
  exact this.const_mul (c k))]
 refine (ENNReal.tsum_le_tsum fun k => show _ ≤
  ENNReal.ofReal ((2 * k).factorial / (4 ^ k * (k.factorial : ℝ) ^ 2) * (2 * α * J ^ 2) ^ k) by
  rw [lintegral_const_mul' _ _ ofReal_ne_top]
  refine (mul_le_mul' le_rfl ((sm _ (mH _) fun _ => s1_gb hB hf_cont hf_nn hf_int y0 _).trans_eq
   (by rw [s1_pl _ ofReal_ne_top, s1_bt k, ← ofReal_mul (by positivity)]))).trans_eq ?_
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  have := pi_ne_zero; rw [← ofReal_mul (by positivity)]; congr 1
  rw [div_pow, pow_mul √_, sq_sqrt (by positivity), mul_pow 2 π, pow_mul J]; field_simp
  rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num, mul_pow, mul_pow]; ring).trans
  (ENNReal.tsum_eq_iSup_nat ▸ iSup_le fun n => by
   rw [← ofReal_sum_of_nonneg fun _ _ => by positivity]; exact ofReal_le_ofReal
    ((sum_le_sum_of_subset_of_nonneg (range_mono n.le_succ) fun _ _ _ => by positivity).trans
     (s1_bhl (by positivity) hα n)))
private noncomputable def s1_pe (q : ℝ) : ℝ :=
 ∫ θ in 0..(2 * Real.pi), √(Real.sin θ ^ 2 + q ^ 2 * Real.cos θ ^ 2)
open Real intervalIntegral in
open scoped Real in
private theorem s1_cs {k : ℕ} (h : k ≠ 0) (a : ℝ) : ∫ θ in 0..(2 * π), cos (k * θ + a) = 0 :=
 (mul_eq_zero.mp ((smul_integral_comp_mul_add cos (k : ℝ) a (a := 0) (b := 2 * π)).trans
  (by simp [show (k : ℝ) * (2 * π) + a = a + k * (2 * π) by ring,
   sin_add_nat_mul_two_pi]))).resolve_left (Nat.cast_ne_zero.mpr h)
open Set Real intervalIntegral in
open scoped Real in
private theorem s1_ellipseThreshold_bounds :
 0 < ellipseThreshold ∧ ellipseThreshold < 71 / 20 := by
 have hp := pi_pos; have m : (3 / 5 : ℝ) ∈ Ioo 0 1 := by norm_num
 have re : ∀ q, ellipseRatio q = (1 + q) / (2 * π ^ 2 * q) * s1_pe q ^ 2 :=
  fun _ => by simp [ellipseRatio, s1_pe, s1_ci (by positivity : 0 ≤ 2 * π)]
 have lb : ∀ r ∈ ellipseRatio '' Ioo 0 1, 2 / π ^ 2 ≤ r := by
  rintro _ ⟨q, ⟨q0, _⟩, rfl⟩
  have c : Continuous fun θ => √(sin θ ^ 2 + q ^ 2 * cos θ ^ 2) := by fun_prop
  have : 2 ≤ s1_pe q := (show (2 : ℝ) ≤ ∫ θ in 0..π, sin θ by norm_num [integral_sin]).trans
   ((integral_mono_on hp.le (s1_ii continuous_sin) (s1_ii c) fun θ _ => le_sqrt_of_sq_le
    (by nlinarith [sq_nonneg (q * cos θ)])).trans (integral_mono_interval le_rfl hp.le (by linarith)
    (.of_forall fun _ => sqrt_nonneg _) (s1_ii c)))
  rw [re, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_pos_of_pos hp, mul_le_mul_of_nonneg_left (by nlinarith : 4 ≤ s1_pe q ^ 2) q0.le]
 refine ⟨lt_of_lt_of_le (by positivity) (le_csInf ⟨_, mem_image_of_mem _ m⟩ lb),
  (csInf_le ⟨_, lb⟩ (mem_image_of_mem _ m)).trans_lt ?_⟩
 have hl : s1_pe (3 / 5) ≤ 2039 / 1250 * π := (integral_mono_on (by positivity)
  (s1_ii (by fun_prop)) (s1_ii (f := fun θ => 2039 / 2500 - 1600 / 8247 * cos (2 * θ) -
   91 / 10000 * cos (4 * θ)) (by fun_prop)) fun θ _ => sqrt_le_iff.mpr (by
   set c := cos (2 * θ); have : cos (4 * θ) = 2 * c ^ 2 - 1 := by
    simpa [show 4 * θ = 2 * (2 * θ) by ring] using cos_two_mul (2 * θ)
   exact ⟨by linarith [abs_le.mp (abs_cos_le_one (2 * θ)), abs_le.mp (abs_cos_le_one (4 * θ))], by
    nlinarith [cos_two_mul θ, sin_sq_add_cos_sq θ, sq_nonneg c, sq_nonneg (c ^ 2),
     mul_nonneg (sq_nonneg c) (by linarith [neg_one_le_cos (2 * θ)] : 0 ≤ 1 + c)]⟩)).trans_eq (by
  rw [integral_sub (s1_ii (by fun_prop)) (s1_ii (by fun_prop)),
   integral_sub intervalIntegrable_const (s1_ii (by fun_prop))]
  simp [integral_const_mul, (by simpa using s1_cs (k := 2) (by omega) 0),
   (by simpa using s1_cs (k := 4) (by omega) 0)]; ring)
 rw [re]; exact ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg (by positivity)
  fun _ _ => sqrt_nonneg _) hl 2) (by positivity)).trans_eq
  (show _ = (16630084 / 4687500 : ℝ) by have := hp.ne'; field_simp; norm_num)).trans_lt
  (by norm_num)
private noncomputable def s1_dq (s θ : ℝ) : ℝ := 1 - 2 * s * Real.cos θ + s ^ 2
private noncomputable def s1_lg (s θ : ℝ) : ℝ := -(Real.log (s1_dq s θ) / 2)
private noncomputable def s1_cv (m a b : ℝ) (Θ : ℝ → ℝ) (u : ℝ) : ℝ × ℝ :=
 (-m + a * Real.cos (Θ u), b * Real.sin (Θ u))
private def s1_ok (Θ : ℝ → ℝ) : Prop :=
 ContDiff ℝ 1 Θ ∧ Θ 0 = 0 ∧ ∀ u, Θ (u + 1) = Θ u + 2 * Real.pi
private theorem s1_lgp {s : ℝ} (h : s ∈ Set.Ioo 0 1) :
 (∀ θ, (1 - s) ^ 2 ≤ s1_dq s θ ∧ 0 < s1_dq s θ) ∧ Continuous (s1_lg s) :=
 have b : ∀ θ, (1 - s) ^ 2 ≤ s1_dq s θ :=
  fun θ => by unfold s1_dq; linarith [mul_nonneg h.1.le (sub_nonneg.mpr (Real.cos_le_one θ))]
 have p : ∀ θ, 0 < s1_dq s θ := fun θ => (sq_pos_of_pos (sub_pos.mpr h.2)).trans_le (b θ)
 ⟨fun θ => ⟨b θ, p θ⟩, ((Continuous.log (by unfold s1_dq; fun_prop) fun θ => (p θ).ne').div_const
  2).neg⟩
open Set Real intervalIntegral in
open scoped Real in
private theorem s1_lf {s : ℝ} (hs : s ∈ Ioo 0 1) (a φ : ℝ) :
 ∫ θ in 0..(2 * π), s1_lg s (θ - φ) * cos (θ + a) = π * s * cos (φ + a) := by
 have sp := hs.1; set b := φ + a; let w (t : ℝ) := s1_lg s t * cos (t + b)
 have sr : ∀ θ, HasSum (fun n : ℕ => s ^ (n + 1) / (n + 1 : ℕ) * cos ((n + 1 : ℕ) * θ))
  (s1_lg s θ) := fun θ => by
  let z : ℂ := s * Complex.exp (θ * Complex.I)
  have h := Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_neg_log' (z := z)
   (by simp [z, abs_of_pos sp, hs.2]))
  rw [Complex.reCLM_apply, show (-Complex.log (1 - z)).re = s1_lg s θ by
   rw [Complex.neg_re, Complex.log_re, s1_lg, ← log_sqrt ((s1_lgp hs).1 θ).2.le, ← sqrt_sq
    (norm_nonneg _), ← Complex.normSq_eq_norm_sq, show 1 - z = ((1 - s * cos θ : ℝ) : ℂ) +
     ((-s * sin θ : ℝ) : ℂ) * Complex.I by simp [z, Complex.exp_mul_I]; ring,
    Complex.normSq_add_mul_I]; congr 3; unfold s1_dq; nlinarith [sin_sq_add_cos_sq θ]] at h
  exact (funext fun n => by
   rw [Complex.reCLM_apply, show z ^ (n + 1) / ((n : ℂ) + 1) = ((s ^ (n + 1) / (n + 1 : ℕ) : ℝ) : ℂ)
    * Complex.exp ((((n + 1 : ℕ) * θ : ℝ) : ℂ) * Complex.I) by
     simp [z, mul_pow, ← Complex.exp_nat_mul, mul_assoc]; ring, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero] :
   (fun n : ℕ => Complex.reCLM (z ^ (n + 1) / ((n : ℂ) + 1))) = _) ▸ h
 have p : Function.Periodic w (2 * π) :=
  fun t => by simp [w, s1_lg, s1_dq, add_right_comm t, cos_add_two_pi]
 refine ((integral_congr fun _ _ => show _ = w (_ - φ) by dsimp only [w, b]; congr 2; ring).trans
  ((integral_comp_sub_right w φ).trans (by
   simpa [sub_eq_add_neg, add_comm] using p.intervalIntegral_add_eq (-φ) 0))).trans
  ((hasSum_integral_of_dominated_convergence (fun n _ => s ^ (n + 1)) (fun n => (by fun_prop :
   Continuous fun θ => s ^ (n + 1) / (n + 1 : ℕ) * (cos ((n + 1 : ℕ) * θ) *
    cos (θ + b))).aestronglyMeasurable) (fun n => .of_forall fun _ _ => by
   rw [norm_eq_abs, abs_mul, abs_of_pos (by positivity), abs_mul]
   exact (mul_le_of_le_one_right (by positivity) (mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _)
    (abs_cos_le_one _))).trans (div_le_self (by positivity) (by exact_mod_cast n.succ_pos)))
   (.of_forall fun _ _ => (summable_geometric_of_lt_one sp.le hs.2).comp_injective
    Nat.succ_injective) intervalIntegrable_const
   (.of_forall fun θ _ => by simpa [w, mul_assoc] using (sr θ).mul_right _)).unique ?_)
 have ev : ∀ n : ℕ, ∫ θ in 0..(2 * π), cos ((n + 1 : ℕ) * θ) * cos (θ + b) =
  (∫ θ in 0..(2 * π), cos ((n : ℕ) * θ + -b)) / 2 := fun n => by
  rw [integral_congr fun θ _ => show _ = (cos ((n + 2 : ℕ) * θ + b) + cos ((n : ℕ) * θ + -b)) / 2 by
   rw [show ((n + 2 : ℕ) : ℝ) * θ + b = (n + 1 : ℕ) * θ + (θ + b) by push_cast; ring,
    show ((n : ℕ) : ℝ) * θ + -b = (n + 1 : ℕ) * θ - (θ + b) by push_cast; ring,
    cos_add (_ * θ), cos_sub]; ring, integral_div, integral_add (s1_ii (by fun_prop))
   (s1_ii (by fun_prop)), s1_cs (by omega) b, zero_add]
 convert hasSum_single 0 fun n h => ?_ using 1
 swap; · rw [integral_const_mul, ev n, s1_cs h (-b), zero_div, mul_zero]
 rw [integral_const_mul, ev 0]; simp; ring
open Set Real MeasureTheory in
private theorem s1_lp {a1 b1 a2 b2 d0 K E T : ℝ} {Θ1 Θ2 : ℝ → ℝ}
 {W : (ℝ → ℝ × ℝ) → (ℝ → ℝ × ℝ) → ℝ} (hb1 : 0 < b1) (hb2 : 0 < b2) (ba1 : b1 ≤ a1) (ba2 : b2 ≤ a2)
 (a12 : a1 < a2) (ha2 : a2 < 1 / 10) (hd0 : 0 < d0) (hK : 0 < K) (hE : 0 < E) (rE : E / K < T)
 (o1 : s1_ok Θ1) (o2 : s1_ok Θ2)
 (sp : ∀ θ φ, d0 ^ 2 ≤ (a1 * cos θ - a2 * cos φ) ^ 2 + (b1 * sin θ - b2 * sin φ) ^ 2)
 (en : let m := (a1 + a2) / 2; let γ1 := s1_cv m a1 b1 Θ1; let γ2 := s1_cv m a2 b2 Θ2
  (∀ u, deriv (Prod.fst ∘ γ1) u ^ 2 + deriv (Prod.snd ∘ γ1) u ^ 2 + deriv (Prod.fst ∘ γ2) u ^ 2 +
   deriv (Prod.snd ∘ γ2) u ^ 2 = 2 * E) ∧ K ≤ W γ1 γ2) :
 ∃ (γ1 γ2 : ℝ → ℝ × ℝ) (ρ K' E' : ℝ), 0 < ρ ∧ 0 < K' ∧ 0 < E' ∧ E' / K' < T ∧ ContDiff ℝ 1 γ1 ∧
  ContDiff ℝ 1 γ2 ∧ (∀ u, γ1 (u + 1) = γ1 u ∧ γ2 (u + 1) = γ2 u) ∧ (γ1 0).2 = 0 ∧ (γ2 0).2 = 0 ∧
  (γ1 0).1 < 0 ∧ 0 < (γ2 0).1 ∧
  (∀ u v, 6 * ρ ≤ euclidDist (γ1 u) (γ2 v) ∧ euclidDist (γ1 u) (γ2 v) ≤ 1 / 2) ∧
  (∀ x, (γ1 0).1 ≤ x → x ≤ 0 → ∀ v, 3 * ρ ≤ euclidDist (x, 0) (γ2 v)) ∧
  (∀ x, 0 ≤ x → x ≤ (γ2 0).1 → ∀ u, 3 * ρ ≤ euclidDist (γ1 u) (x, 0)) ∧
  (∫ u in Icc (0 : ℝ) 1, (deriv (Prod.fst ∘ γ1) u ^ 2 + deriv (Prod.snd ∘ γ1) u ^ 2 +
   deriv (Prod.fst ∘ γ2) u ^ 2 + deriv (Prod.snd ∘ γ2) u ^ 2)) / 2 ≤ E' ∧ K' ≤ W γ1 γ2 := by
 obtain ⟨c1, z1, q1⟩ := o1; obtain ⟨c2, z2, q2⟩ := o2; set m := (a1 + a2) / 2 with _
 set d := (a2 - a1) / 2 with _; have hd : 0 < d := by linarith
 have p1 := hb1.trans_le ba1; have p2 := p1.trans a12; set k := b2 * d / a2
 set ρ := min (d0 / 6) (k / 3); have r3 : 3 * ρ ≤ k := by linarith [min_le_right (d0 / 6) (k / 3)]
 have qb : ∀ {x y s t : ℝ}, 0 ≤ x → 0 ≤ y → |s| ≤ 1 → |t| ≤ 1 → (x * s - y * t) ^ 2 ≤ (x + y) ^ 2 :=
  fun _ _ u v => by obtain ⟨_, _⟩ := abs_le.mp u; obtain ⟨_, _⟩ := abs_le.mp v
                    exact sq_le_sq' (by nlinarith) (by nlinarith)
 refine ⟨s1_cv m a1 b1 Θ1, s1_cv m a2 b2 Θ2, ρ, K, E, by positivity, hK, hE, rE,
  by unfold s1_cv; fun_prop, by unfold s1_cv; fun_prop,
  fun _ => by simp [s1_cv, q1, q2, cos_add_two_pi, sin_add_two_pi], by simp [s1_cv, z1],
  by simp [s1_cv, z2], by simp [s1_cv, m, z1]; linarith, by simp [s1_cv, m, z2]; linarith,
  fun u v => ⟨(by linarith [min_le_left (d0 / 6) (k / 3)] : 6 * ρ ≤ d0).trans
   (le_sqrt_of_sq_le (by simpa [s1_cv, add_sub_add_left_eq_sub] using sp (Θ1 u) (Θ2 v))),
   sqrt_le_iff.mpr ⟨by norm_num, by
    simp only [s1_cv, add_sub_add_left_eq_sub]; nlinarith
     [qb p1.le p2.le (abs_cos_le_one (Θ1 u)) (abs_cos_le_one (Θ2 v)),
     qb hb1.le hb2.le (abs_sin_le_one (Θ1 u)) (abs_sin_le_one (Θ2 v))]⟩⟩,
  fun x x1 _ v => r3.trans (le_sqrt_of_sq_le ?_), fun x _ _ u => r3.trans (le_sqrt_of_sq_le ?_),
  by simp_rw [en.1]; simp [Measure.real], en.2⟩
 · simp only [s1_cv, m, z1, cos_zero, mul_one] at x1 ⊢; set w := x + m with _; set φ := Θ2 v
   have : d ^ 2 ≤ (w - a2 * cos φ) ^ 2 + a2 ^ 2 * sin φ ^ 2 := by
    nlinarith [sin_sq_add_cos_sq φ, mul_nonneg (mul_nonneg p2.le (by linarith : 0 ≤ w))
     (sub_nonneg.mpr (cos_le_one φ))]
   rw [div_pow, div_le_iff₀ (sq_pos_of_pos p2), show x - (-m + a2 * cos φ) = w - a2 * cos φ by ring]
   nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg b2),
    mul_nonneg (sq_nonneg (w - a2 * cos φ)) (sub_nonneg.mpr (pow_le_pow_left₀ hb2.le ba2 2))]
 · simp only [s1_cv, m] at *; nlinarith [show 0 < k by positivity,
    show k ≤ d by exact (div_le_iff₀ p2).mpr (by nlinarith),
    mul_le_of_le_one_right p1.le (cos_le_one (Θ1 u)), sq_nonneg (b1 * sin (Θ1 u))]
open Set Real MeasureTheory intervalIntegral in
open scoped Real in
private theorem s1_circle_amperean_pair {η : ℝ} (hη : 0 < η) :
 ∃ (γin γout : ℝ → ℝ × ℝ) (ρ K E : ℝ),
  0 < ρ ∧ 0 < K ∧ 0 < E ∧ E / K < 2 + η ∧ ContDiff ℝ 1 γin ∧ ContDiff ℝ 1 γout ∧
  (∀ u : ℝ, γin (u + 1) = γin u ∧ γout (u + 1) = γout u) ∧
  (γin 0).2 = 0 ∧ (γout 0).2 = 0 ∧ (γin 0).1 < 0 ∧ 0 < (γout 0).1 ∧
  (∀ u v : ℝ, 6 * ρ ≤ euclidDist (γin u) (γout v) ∧ euclidDist (γin u) (γout v) ≤ 1 / 2) ∧
  (∀ x : ℝ, (γin 0).1 ≤ x → x ≤ 0 → ∀ v : ℝ, 3 * ρ ≤ euclidDist (x, 0) (γout v)) ∧
  (∀ x : ℝ, 0 ≤ x → x ≤ (γout 0).1 → ∀ u : ℝ, 3 * ρ ≤ euclidDist (γin u) (x, 0)) ∧
  (∫ u in Set.Icc (0 : ℝ) 1, ((deriv (fun s => (γin s).1) u) ^ 2 +
   (deriv (fun s => (γin s).2) u) ^ 2 + (deriv (fun s => (γout s).1) u) ^ 2 +
   (deriv (fun s => (γout s).2) u) ^ 2)) / 2 ≤ E ∧
  K ≤ ∫ u in Set.Icc (0 : ℝ) 1, ∫ v in Set.Icc (0 : ℝ) 1,
   (-Real.log (euclidDist (γin u) (γout v))) *
    (deriv (fun s => (γin s).1) u * deriv (fun s => (γout s).1) v +
     deriv (fun s => (γin s).2) u * deriv (fun s => (γout s).2) v) := by
 have hp := pi_pos; set s := max (1 / 2) (1 - η / 10); have s0 : 1 / 2 ≤ s := le_max_left _ _
 have hs : s ∈ Ioo 0 1 := ⟨by linarith, max_lt (by norm_num) (by linarith)⟩
 let a : ℝ := 1 / 20; set r := a * s; let Θ (u : ℝ) := 2 * π * u; have ⟨sb, _⟩ := s1_lgp hs
 have o : s1_ok Θ := ⟨by fun_prop, mul_zero _, fun _ => by dsimp only [Θ]; ring⟩
 have de : ∀ θ φ, (r * cos θ - a * cos φ) ^ 2 + (r * sin θ - a * sin φ) ^ 2 =
  a ^ 2 * s1_dq s (φ - θ) := fun θ φ => by
  dsimp only [r, s1_dq]; rw [cos_sub]
  linear_combination r ^ 2 * sin_sq_add_cos_sq θ + a ^ 2 * sin_sq_add_cos_sq φ
 have dx : ∀ c b u, deriv (fun t => (s1_cv c b b Θ t).1) u = -(2 * π * b * sin (Θ u)) ∧
  deriv (fun t => (s1_cv c b b Θ t).2) u = 2 * π * b * cos (Θ u) := fun _ b u =>
  ⟨(((((hasDerivAt_id' u).const_mul _).cos.const_mul b).const_add _).congr_deriv (by ring)).deriv,
   ((((hasDerivAt_id' u).const_mul _).sin.const_mul b).congr_deriv (by ring)).deriv⟩
 have pr : 0 < r := mul_pos (by norm_num) hs.1
 refine s1_lp pr (show 0 < a by norm_num) le_rfl le_rfl
  (show r < a by dsimp only [r, a]; linarith [hs.2])
  (by norm_num)
  (show 0 < a * (1 - s) by dsimp only [a]; linarith [hs.2]) (K := 2 * π ^ 2 * r ^ 2)
  (E := 2 * π ^ 2 * (r ^ 2 + a ^ 2)) (by positivity) (by positivity) ((div_lt_iff₀
   (by positivity)).mpr (by have : s ^ 2 + 1 < (2 + η) * s ^ 2 := by
                             nlinarith [le_max_right (1 / 2) (1 - η / 10), hs.2,
                              mul_le_mul_of_nonneg_left (by nlinarith : 1 / 4 ≤ s ^ 2) hη.le]
                            dsimp only [r, a]; nlinarith [sq_pos_of_pos hp])) o o
  (fun _ _ => by rw [de, mul_pow]; exact mul_le_mul_of_nonneg_left (sb _).1 (sq_nonneg a))
  ⟨fun u => by simp only [Function.comp_def, (dx _ _ u).1, (dx _ _ u).2]
               linear_combination 4 * π ^ 2 * (r ^ 2 + a ^ 2) * sin_sq_add_cos_sq (Θ u),
   le_of_eq ((setIntegral_congr_fun measurableSet_Icc (g := fun _ => 2 * π ^ 2 * r ^ 2)
    fun u _ => ?_).trans (by simp [Measure.real])).symm⟩
 let F (φ : ℝ) := -log a * cos (φ + -Θ u) + s1_lg s (φ - Θ u) * cos (φ + -Θ u)
 refine (setIntegral_congr_fun measurableSet_Icc fun v _ => show _ = 4 * π ^ 2 * r * a * F (Θ v) by
  have q := (sb (Θ v - Θ u)).2
  rw [(dx _ r u).1, (dx _ a v).1, (dx _ r u).2, (dx _ a v).2]
  simp only [euclidDist, F, s1_lg, s1_cv, add_sub_add_left_eq_sub, de,
   log_sqrt (mul_nonneg (sq_nonneg a) q.le), log_mul (by norm_num : a ^ 2 ≠ 0) q.ne', log_pow,
   ← sub_eq_add_neg, cos_sub]; push_cast; ring).trans ?_
 rw [MeasureTheory.integral_const_mul,
  s1_ci zero_le_one, ← inv_mul_cancel_left₀ (by positivity : 2 * π ≠ 0)
  (∫ v in 0..1, F (Θ v)), show 2 * π * ∫ v in 0..1, F (Θ v) = ∫ φ in 0..(2 * π), F φ by
   simpa [Θ] using smul_integral_comp_mul_left F (2 * π) (a := 0) (b := 1),
  integral_add (s1_ii (by fun_prop)) (s1_ii (by fun_prop)), intervalIntegral.integral_const_mul,
  show ∫ φ in 0..(2 * π), cos (φ + -Θ u) = 0 by simpa using s1_cs one_ne_zero (-Θ u), s1_lf hs]
 simp only [r, add_neg_cancel, cos_zero, mul_zero, zero_add]; field_simp; ring
open Set Real intervalIntegral in
open scoped Real in
private theorem s1_arc {q : ℝ} (hq : q ∈ Ioo 0 1) (m a : ℝ) : 0 < s1_pe q ∧ ∃ Θ : ℝ → ℝ, s1_ok Θ ∧
 (∀ u, deriv (Prod.fst ∘ s1_cv m a (q * a) Θ) u ^ 2 +
  deriv (Prod.snd ∘ s1_cv m a (q * a) Θ) u ^ 2 = (a * s1_pe q) ^ 2) ∧
 ∀ F : ℝ → ℝ, Continuous F → ∫ u in Icc (0 : ℝ) 1,
  F (Θ u) * deriv (Prod.fst ∘ s1_cv m a (q * a) Θ) u = -a * ∫ θ in 0..(2 * π), F θ * sin θ := by
 have q0 := hq.1; set L := s1_pe q; let g (θ : ℝ) := √(sin θ ^ 2 + q ^ 2 * cos θ ^ 2)
 have cg : Continuous g := by fun_prop
 have gb : ∀ θ, q ≤ g θ := fun θ => le_sqrt_of_sq_le (by
  nlinarith [sin_sq_add_cos_sq θ, mul_nonneg (sq_nonneg (sin θ))
   (show 0 ≤ 1 - q ^ 2 by nlinarith [hq.2])])
 have pg : ∀ θ, 0 < g θ := fun θ => q0.trans_le (gb θ)
 have lb : ∀ r ≥ 0, r * q ≤ ∫ θ in 0..r, g θ := fun _ h => by
  simpa using integral_mono_on h intervalIntegrable_const (s1_ii cg) fun _ _ => gb _
 have Lp : 0 < L := lt_of_lt_of_le (by have := pi_pos; positivity) (lb _ (by positivity))
 let σ (θ : ℝ) := L⁻¹ * ∫ t in 0..θ, g t
 have dσ : ∀ θ, HasDerivAt σ (L⁻¹ * g θ) θ := fun θ => (s1_fd cg θ).const_mul _
 have sm : StrictMono σ :=
  strictMono_of_deriv_pos fun θ => (dσ θ).deriv.symm ▸ by have := pg θ; positivity
 let e := sm.orderIsoOfSurjective σ fun y => by
  set R := |y| * L / q; have h1 : |y| ≤ σ R := (mul_le_mul_of_nonneg_left (lb R (by positivity))
   (by positivity)).trans_eq' (by dsimp only [R]; have := Lp.ne'; have := q0.ne'; field_simp)
  exact (intermediate_value_Icc (a := -R) (b := R) (by linarith [show 0 ≤ R by positivity])
   (continuous_iff_continuousAt.mpr fun t => (dσ t).continuousAt).continuousOn
   ⟨by rw [show σ (-R) = -σ R by dsimp only [σ]; rw [s1_in fun _ => by simp [g], mul_neg]]
       linarith [neg_abs_le y],
    (le_abs_self y).trans h1⟩).imp fun _ h => h.2
 let Θ (u : ℝ) := e.symm u; have cΘ : Continuous Θ := e.toHomeomorph.symm.continuous
 have dΘ : ∀ u, HasDerivAt Θ (L / g (Θ u)) u := fun u => (HasDerivAt.of_local_left_inverse
  cΘ.continuousAt (dσ _) (by have := pg (Θ u); positivity)
  (.of_forall e.apply_symm_apply)).congr_deriv (by rw [mul_inv, inv_inv, div_eq_mul_inv])
 have z0 : Θ 0 = 0 := sm.injective ((e.apply_symm_apply 0).trans (by simp [σ]))
 have qp : ∀ u, Θ (u + 1) = Θ u + 2 * π := fun u => sm.injective ((e.apply_symm_apply _).trans (by
  have p : Function.Periodic g (2 * π) := fun _ => by simp [g, sin_add_two_pi, cos_add_two_pi]
  have h : σ (Θ u + 2 * π) = σ (Θ u) + 1 := by
   dsimp only [σ]; rw [← integral_add_adjacent_intervals (b := Θ u) (s1_ii cg) (s1_ii cg),
    p.intervalIntegral_add_eq (Θ u) 0, zero_add, mul_add]; exact congrArg _ (inv_mul_cancel₀ Lp.ne')
  exact (h.trans (congrArg (· + 1) (e.apply_symm_apply u))).symm))
 have c' : Continuous fun u => L / g (Θ u) := continuous_const.div (cg.comp cΘ) fun _ => (pg _).ne'
 have dx : ∀ u, deriv (Prod.fst ∘ s1_cv m a (q * a) Θ) u = -a * sin (Θ u) * (L / g (Θ u)) :=
  fun u => ((((dΘ u).cos.const_mul a).const_add _).congr_deriv (by ring)).deriv
 exact ⟨Lp, Θ, ⟨contDiff_one_iff_deriv.mpr ⟨fun u => (dΘ u).differentiableAt,
  c'.congr fun u => (dΘ u).deriv.symm⟩, z0, qp⟩, fun u => by
  rw [dx, show deriv (Prod.snd ∘ s1_cv m a (q * a) Θ) u = _ by
   exact ((dΘ u).sin.const_mul (q * a)).deriv, show (-a * sin (Θ u) * (L / g (Θ u))) ^ 2 +
   (q * a * (cos (Θ u) * (L / g (Θ u)))) ^ 2 = (a * L) ^ 2 * (sin (Θ u) ^ 2 + q ^ 2 * cos (Θ u) ^ 2)
    / g (Θ u) ^ 2 by ring, ← sq_sqrt (by positivity : 0 ≤ sin (Θ u) ^ 2 + _),
   mul_div_cancel_right₀ _ (sq_pos_of_pos (pg _)).ne'], fun F _ => by
  simp_rw [dx, fun u => show F (Θ u) * (-a * sin (Θ u) * (L / g (Θ u))) =
   ((fun θ => -a * (F θ * sin θ)) ∘ Θ) u * (L / g (Θ u)) by dsimp only [Function.comp_apply]; ring]
  rw [s1_ci zero_le_one, integral_comp_mul_deriv (fun u _ => dΘ u) c'.continuousOn (by fun_prop),
   z0, show Θ 1 = 2 * π by simpa [z0] using qp 0, integral_const_mul]⟩
open Real in
private theorem s1_jk {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (θ φ : ℝ) :
 ((u + u⁻¹) * cos θ - (v + v⁻¹) * cos φ) ^ 2 + ((u - u⁻¹) * sin θ - (v - v⁻¹) * sin φ) ^ 2 =
  v ^ 2 * s1_dq (u / v) (φ - θ) * s1_dq (u * v)⁻¹ (φ + θ) := by
 have s1 : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
 have s2 : sin φ ^ 2 = 1 - cos φ ^ 2 := by linarith [sin_sq_add_cos_sq φ]
 have s3 : sin θ ^ 2 * sin φ ^ 2 = (1 - cos θ ^ 2) * (1 - cos φ ^ 2) := by rw [s1, s2]
 unfold s1_dq; rw [cos_sub, cos_add]; field_simp
 linear_combination v ^ 2 * (u ^ 2 - 1) ^ 2 * s1 + u ^ 2 * (v ^ 2 - 1) ^ 2 * s2 +
  4 * u ^ 2 * v ^ 2 * s3
open Set Real MeasureTheory intervalIntegral in
open scoped Real in
private theorem s1_ellipse_arclength_pair {q : ℝ} (hq : q ∈ Set.Ioo 0 1) {η : ℝ} (hη : 0 < η) :
 ∃ (γin γout : ℝ → ℝ × ℝ) (ρ K E : ℝ),
  0 < ρ ∧ 0 < K ∧ 0 < E ∧ E / K < ellipseRatio q + η ∧ ContDiff ℝ 1 γin ∧ ContDiff ℝ 1 γout ∧
  (∀ u : ℝ, γin (u + 1) = γin u ∧ γout (u + 1) = γout u) ∧
  (γin 0).2 = 0 ∧ (γout 0).2 = 0 ∧ (γin 0).1 < 0 ∧ 0 < (γout 0).1 ∧
  (∀ u v : ℝ, 6 * ρ ≤ euclidDist (γin u) (γout v) ∧ euclidDist (γin u) (γout v) ≤ 1 / 2) ∧
  (∀ x : ℝ, (γin 0).1 ≤ x → x ≤ 0 → ∀ v : ℝ, 3 * ρ ≤ euclidDist (x, 0) (γout v)) ∧
  (∀ x : ℝ, 0 ≤ x → x ≤ (γout 0).1 → ∀ u : ℝ, 3 * ρ ≤ euclidDist (γin u) (x, 0)) ∧
  (∫ u in Set.Icc (0 : ℝ) 1, ((deriv (fun s => (γin s).1) u) ^ 2 +
   (deriv (fun s => (γin s).2) u) ^ 2 + (deriv (fun s => (γout s).1) u) ^ 2 +
   (deriv (fun s => (γout s).2) u) ^ 2)) / 2 ≤ E ∧
  K ≤ ∫ u in Set.Icc (0 : ℝ) 1, ∫ v in Set.Icc (0 : ℝ) 1,
   (-Real.log (euclidDist (γin u) (γout v))) *
    deriv (fun s => (γin s).1) u * deriv (fun s => (γout s).1) v := by
 have hp := pi_pos; have q0 := hq.1; have q1 := sub_pos.mpr hq.2; set r := √((1 + q) / (1 - q))
 have r1 : 1 < r := sqrt_one ▸ sqrt_lt_sqrt zero_le_one ((one_lt_div q1).mpr (by linarith))
 have rp := zero_lt_one.trans r1; set c := 1 / (40 * r); have cp : 0 < c := by positivity
 have : Continuous s1_pe := continuous_parametric_intervalIntegral_of_continuous'
  (f := fun p θ => √(sin θ ^ 2 + p ^ 2 * cos θ ^ 2)) (by fun_prop) 0 (2 * π)
 let A (t : ℝ) := t + t⁻¹; let fq (t : ℝ) := (t ^ 2 - 1) / (t ^ 2 + 1)
 have qm : ∀ {t}, 1 < t → fq t ∈ Ioo 0 1 ∧ 0 < c * A t := fun h =>
  ⟨⟨div_pos (by nlinarith) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩,
   by have := zero_lt_one.trans h; positivity⟩
 let gL (t : ℝ) := A t * s1_pe (fq t); let gE (t : ℝ) := (gL r ^ 2 + gL t ^ 2) / 2
 let gK (t : ℝ) := π ^ 2 * A r * A t * (r / t - (r * t)⁻¹)
 have dp : ∀ {t}, 0 < t → 0 < gK t := fun h => mul_pos (by positivity) (sub_pos.mpr
  (by rw [mul_inv, ← div_eq_mul_inv]; exact (div_lt_div_iff_of_pos_right h).mpr
       ((inv_lt_one_of_one_lt₀ r1).trans r1)))
 have h0 : gE r / gK r = ellipseRatio q := by
  have := rp.ne'; have := q1.ne'; have := q0.ne'; have := hp.ne'
  have : 1 + q ≠ 0 := by positivity
  have : A r ≠ 0 := by positivity
  simp only [ellipseRatio, gE, gK, gL, s1_pe, s1_ci (by positivity : 0 ≤ 2 * π),
   show fq r = q by dsimp only [fq]; rw [sq_sqrt (by positivity)]; field_simp; ring,
   show r / r - (r * r)⁻¹ = 2 * q / (1 + q) by
    rw [div_self rp.ne', ← sq, sq_sqrt (by positivity)]; field_simp; ring]; field_simp; ring
 obtain ⟨δ, hδ, dr⟩ := Metric.continuousAt_iff.mp (show ContinuousAt (fun t => gE t / gK t) r by
  unfold gE gK gL fq A; fun_prop (disch := first | positivity | exact (dp rp).ne')) η hη
 set e := min r (δ / 2); have ep : 0 < e := by positivity
 set v := r + e
 have v1 := r1.trans (lt_add_of_pos_right r ep); have vp := zero_lt_one.trans v1
 set rm := r / v; set rq := (r * v)⁻¹; set R := c * v; have pR : 0 < R := by positivity
 have hm : rm ∈ Ioo 0 1 := ⟨by positivity, (div_lt_one vp).mpr (by linarith)⟩
 have hq' : rq ∈ Ioo 0 1 := ⟨by positivity, inv_lt_one_of_one_lt₀ (by nlinarith)⟩
 have ⟨bm, _⟩ := s1_lgp hm; have ⟨bp, _⟩ := s1_lgp hq'
 obtain ⟨h1, a1⟩ := qm r1; obtain ⟨h2, a2⟩ := qm v1; set m := (c * A r + c * A v) / 2
 obtain ⟨_, Θ1, o1, s1, i1⟩ := s1_arc h1 m (c * A r)
 obtain ⟨_, Θ2, o2, s2, i2⟩ := s1_arc h2 m (c * A v)
 have jk : ∀ θ φ, (c * A r * cos θ - c * A v * cos φ) ^ 2 +
  (fq r * (c * A r) * sin θ - fq v * (c * A v) * sin φ) ^ 2 =
  R ^ 2 * s1_dq rm (φ - θ) * s1_dq rq (φ + θ) := fun θ φ => by
  have be : ∀ {t}, t ≠ 0 → fq t * (c * A t) = c * (t - t⁻¹) :=
   fun _ => by dsimp only [fq, A]; field_simp
  rw [be rp.ne', be vp.ne']; linear_combination c ^ 2 * s1_jk rp.ne' vp.ne' θ φ
 refine s1_lp (mul_pos h1.1 a1) (mul_pos h2.1 a2) (mul_le_of_le_one_left a1.le h1.2.le)
  (mul_le_of_le_one_left a2.le h2.2.le) (mul_lt_mul_of_pos_left (by
   linarith [mul_pos ep (sub_pos.mpr hq'.2), show A v - A r = e * (1 - rq) by
    dsimp only [A, rq, v]; have := rp.ne'; have := vp.ne'; field_simp; ring]) cp)
  (by dsimp only [A, c]; rw [one_div, inv_mul_lt_iff₀ (by positivity)]
      linarith [min_le_left r (δ / 2), inv_lt_one_of_one_lt₀ v1])
  (mul_pos (mul_pos pR (sub_pos.mpr hm.2)) (sub_pos.mpr hq'.2)) (K := c ^ 2 * gK v)
  (E := c ^ 2 * gE v) (mul_pos (by positivity) (dp vp)) (by dsimp only [gE, gL]; positivity)
  (by rw [mul_div_mul_left _ _ (by positivity)]
      have := dr (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ep]
                     linarith [min_le_right r (δ / 2)])
      rw [Real.dist_eq, h0] at this; linarith [(abs_lt.mp this).2]) o1 o2
  (fun _ _ => by rw [jk, mul_pow, mul_pow]; exact mul_le_mul (mul_le_mul_of_nonneg_left (bm _).1
   (sq_nonneg R)) (bp _).1 (sq_nonneg _) (mul_nonneg (sq_nonneg R) (bm _).2.le))
  ⟨fun t => by rw [add_assoc (_ + _), s1 t, s2 t]; dsimp only [gE, gL]; ring,
   le_of_eq ((setIntegral_congr_fun measurableSet_Icc (g := fun t => (-c * A v * π * (rm - rq)) *
    (sin (Θ1 t) * deriv (Prod.fst ∘ s1_cv m (c * A r) (fq r * (c * A r)) Θ1) t))
    fun t _ => ?_).trans ?_).symm⟩
 · let F (φ : ℝ) := -log R + s1_lg rm (φ - Θ1 t) + s1_lg rq (φ - -Θ1 t)
   have sl : ∀ {x}, x ∈ Ioo 0 1 → ∀ y, ∫ φ in 0..(2 * π), s1_lg x (φ - y) * sin φ = π * x * sin y :=
    fun hx y => by simpa [← sub_eq_add_neg, cos_sub_pi_div_two] using s1_lf hx (-(π / 2)) y
   refine ((setIntegral_congr_fun measurableSet_Icc fun w _ => show _ =
    F (Θ2 w) * deriv (Prod.fst ∘ s1_cv m (c * A v) (fq v * (c * A v)) Θ2) w *
     deriv (Prod.fst ∘ s1_cv m (c * A r) (fq r * (c * A r)) Θ1) t by
    have k1 := (bm (Θ2 w - Θ1 t)).2; have k2 := (bp (Θ2 w + Θ1 t)).2
    rw [show -log (euclidDist _ _) = F (Θ2 w) by
     simp only [euclidDist, s1_cv, add_sub_add_left_eq_sub]; rw [jk, log_sqrt (by positivity),
      log_mul (mul_pos (sq_pos_of_pos pR) k1).ne' k2.ne', log_mul (sq_pos_of_pos pR).ne' k1.ne',
      log_pow]; simp only [F, s1_lg, sub_neg_eq_add]; push_cast; ring]
    dsimp only [Function.comp_def]; ring).trans
    (integral_mul_const _ _)).trans (by
    rw [i2 F (by fun_prop)]; dsimp only [F]; simp_rw [add_mul]
    rw [integral_add (s1_ii (by fun_prop)) (s1_ii (by fun_prop)),
     integral_add (s1_ii (by fun_prop)) (s1_ii (by fun_prop)),
     intervalIntegral.integral_const_mul, integral_sin,
     sl hm, sl hq', sin_neg, cos_zero, cos_two_pi]
    exact show _ = (-c * A v * π * (rm - rq)) * (sin (Θ1 t) * deriv (Prod.fst ∘ _) t) by ring)
 · rw [MeasureTheory.integral_const_mul, i1 sin continuous_sin]; simp_rw [← sq]
   rw [integral_sin_sq, sin_zero, sin_two_pi]; dsimp only [gK, rm, rq]; ring

private noncomputable def s2_d (l j : ℕ) : ℝ := j / 2 ^ l

private theorem s2_ns (l j : ℕ) : s2_d l (j + 1) = (j + 1 : ℝ) / 2 ^ l := by simp [s2_d]

private theorem s2_df (l j : ℕ) : s2_d l (j + 1) - s2_d l j = ((2 : ℝ) ^ l)⁻¹ := by
  rw [s2_ns, s2_d]; ring

private theorem s2_nm (l : ℕ) {i j : ℕ} (h : i ≤ j) : s2_d l i ≤ s2_d l j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

private theorem s2_d2 (l j : ℕ) : s2_d (l + 1) (2 * j) = s2_d l j := by
  unfold s2_d; rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ']; field_simp

private noncomputable def s2_v (s t : ℝ) (l j : ℕ) : ℝ :=
  max 0 (min t (s2_d l (j + 1)) - max s (s2_d l j))

private theorem s2_ob (s t : ℝ) (l j : ℕ) :
    0 ≤ s2_v s t l j ∧ s2_v s t l j ≤ ((2 : ℝ) ^ l)⁻¹ :=
  ⟨le_max_left _ _, max_le (by positivity) (by
    linarith [min_le_right t (s2_d l (j + 1)), le_max_right s (s2_d l j), s2_df l j])⟩

private theorem s2_vs {s t : ℝ} (hst : s ≤ t) (l j : ℕ) :
    s2_v 0 t l j - s2_v 0 s l j = s2_v s t l j := by
  have : 0 ≤ s2_d l j := by unfold s2_d; positivity
  have := s2_nm l (Nat.le_succ j)
  unfold s2_v; simp only [max_def, min_def]; split_ifs <;> linarith

private theorem s2_vp (s t : ℝ) (l j : ℕ) :
    s2_v s t l j = s2_v s t (l + 1) (2 * j) + s2_v s t (l + 1) (2 * j + 1) := by
  have := s2_d2 l j ▸ s2_nm (l + 1) (Nat.le_succ (2 * j))
  have := s2_d2 l (j + 1) ▸ s2_nm (l + 1) (Nat.le_succ (2 * j + 1))
  unfold s2_v; rw [s2_d2, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, s2_d2]
  simp only [max_def, min_def]; split_ifs <;> linarith

open Finset in
private theorem s2_s2 (n : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ range (2 * n), f r = ∑ j ∈ range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ _ ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

private noncomputable def s2_hd (α : ℕ → ℕ → ℝ) (l j : ℕ) : ℝ :=
  Real.sqrt (2 ^ l) * (α (l + 1) (2 * j) - α (l + 1) (2 * j + 1))

open Finset in
private theorem s2_hb (α β : ℕ → ℕ → ℝ)
    (hα : ∀ l j, α l j = α (l + 1) (2 * j) + α (l + 1) (2 * j + 1))
    (hβ : ∀ l j, β l j = β (l + 1) (2 * j) + β (l + 1) (2 * j + 1)) (m : ℕ) :
    α 0 0 * β 0 0 + ∑ l ∈ range m, ∑ j ∈ range (2 ^ l), s2_hd α l j * s2_hd β l j =
      (2 : ℝ) ^ m * ∑ r ∈ range (2 ^ m), α m r * β m r := by
  induction m with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, ← add_assoc, ih, mul_sum, ← sum_add_distrib, pow_succ' (2 : ℕ) l,
      s2_s2, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [s2_hd, s2_hd, mul_mul_mul_comm, Real.mul_self_sqrt (by positivity), hα, hβ, pow_succ']; ring

private theorem s2_st {m r : ℕ} {x : ℝ} (h1 : s2_d m r < x) (h2 : x < s2_d m (r + 1)) :
    r = Nat.floor ((2 : ℝ) ^ m * x) := by
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have : 0 ≤ x := (show 0 ≤ s2_d m r by unfold s2_d; positivity).trans h1.le
  rw [s2_d, div_lt_iff₀ hp, mul_comm] at h1; rw [s2_ns, lt_div_iff₀ hp, mul_comm] at h2
  exact ((Nat.floor_eq_iff (by positivity)).2 ⟨h1.le, h2⟩).symm

open Finset in
private theorem s2_ss (m : ℕ) (x : ℝ) {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf0 : ∀ r ∈ range (2 ^ m), ¬(s2_d m r < x ∧ x < s2_d m (r + 1)) → f r ≤ 0)
    (hfB : ∀ r ∈ range (2 ^ m), f r ≤ B) : ∑ r ∈ range (2 ^ m), f r ≤ B := by
  refine (sum_le_sum (g := fun r => if r = Nat.floor ((2 : ℝ) ^ m * x) then B else 0)
    fun r hr => ?_).trans (by rw [sum_ite_eq']; split_ifs; exacts [le_rfl, hB])
  by_cases hs : s2_d m r < x ∧ x < s2_d m (r + 1)
  · rw [if_pos (s2_st hs.1 hs.2)]; exact hfB r hr
  · split_ifs; exacts [(hf0 r hr hs).trans hB, hf0 r hr hs]

open Filter Finset in
private theorem s2_vr {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Tendsto (fun m : ℕ => (2 : ℝ) ^ m * ∑ r ∈ range (2 ^ m), s2_v s t m r * s2_v s t m r)
      atTop (nhds (t - s)) := by
  let S (m : ℕ) := (2 : ℝ) ^ m * ∑ r ∈ range (2 ^ m), s2_v s t m r * s2_v s t m r
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by positivity) (by norm_num)
  have hsm m : ∑ j ∈ range (2 ^ m), s2_v s t m j = t - s := by
    induction m with
    | zero => simp [s2_v, s2_d, min_eq_left ht, max_eq_left hs, max_eq_right (sub_nonneg.2 hst)]
    | succ _ ih => rw [pow_succ', s2_s2]; simp_rw [← s2_vp]; exact ih
  have hb m : 0 ≤ t - s - S m ∧ t - s - S m ≤ 2 * (2⁻¹ : ℝ) ^ m := by
    let w : ℝ := 2⁻¹ ^ m
    let g r := s2_v s t m r * (1 - (2 : ℝ) ^ m * s2_v s t m r)
    let f (x : ℝ) := Nat.floor ((2 : ℝ) ^ m * x)
    have : 0 ≤ w := by positivity
    dsimp only [S]
    rw [← hsm m, mul_sum, ← sum_sub_distrib,
      sum_congr rfl fun r _ => show _ = g r by dsimp [g]; ring]
    refine ⟨sum_nonneg fun r _ => mul_nonneg (s2_ob s t m r).1 (sub_nonneg.2
      ((mul_le_mul_of_nonneg_left (s2_ob s t m r).2 (by positivity)).trans_eq
        (mul_inv_cancel₀ (by positivity)))),
      (sum_le_sum (g := fun r => (if r = f s then w else 0) + if r = f t then w else 0)
        fun r _ => ?_).trans
        (by rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
            split_ifs <;> dsimp [w] at * <;> linarith)⟩
    have b := s2_ob s t m r
    have hgw : g r ≤ w := by
      dsimp [g]; rw [mul_sub, mul_one]
      exact (sub_le_self _ (mul_nonneg b.1 (mul_nonneg (by positivity) b.1))).trans
        (b.2.trans_eq (inv_pow 2 m).symm)
    by_cases h1 : r = f s; · rw [if_pos h1]; split_ifs <;> linarith
    rw [if_neg h1, zero_add]; by_cases h2 : r = f t; · rw [if_pos h2]; exact hgw
    rw [if_neg h2]
    have alt x (hx : r ≠ f x) : x ≤ s2_d m r ∨ s2_d m (r + 1) ≤ x :=
      (le_or_gt x (s2_d m r)).imp_right fun a => le_of_not_gt fun c => hx (s2_st a c)
    rcases alt s h1 with ha | hc
    · rcases alt t h2 with ha' | hc'
      · rw [show s2_v s t m r = 0 from max_eq_left
          (by linarith [min_le_left t (s2_d m (r + 1)), le_max_right s (s2_d m r)]), zero_mul]
      · rw [show s2_v s t m r = ((2 : ℝ) ^ m)⁻¹ by
          rw [s2_v, min_eq_right hc', max_eq_right ha, s2_df, max_eq_right (by positivity)],
          mul_inv_cancel₀ (by positivity), sub_self, mul_zero]
    · rw [show s2_v s t m r = 0 from max_eq_left
        (by linarith [min_le_right t (s2_d m (r + 1)), le_max_left s (s2_d m r)]), zero_mul]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub (h0.const_mul 2) :
      Tendsto (fun m => t - s - 2 * (2⁻¹ : ℝ) ^ m) _ _)
    tendsto_const_nhds (fun m => by linarith [(hb m).2]) fun m => by linarith [(hb m).1]

open Filter Finset in
private theorem s2_or {s t c d : ℝ} (htc : t ≤ c) :
    Tendsto (fun m : ℕ => (2 : ℝ) ^ m * ∑ r ∈ range (2 ^ m), s2_v s t m r * s2_v c d m r)
      atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by positivity) (by norm_num))
    (fun _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
      mul_nonneg (s2_ob _ _ _ _).1 (s2_ob _ _ _ _).1)) fun m => ?_
  rw [mul_sum]
  refine s2_ss m t (by positivity) (fun r _ hn => le_of_not_gt fun hp => hn ?_) fun r _ =>
    (mul_le_mul_of_nonneg_left (mul_le_mul (s2_ob _ _ _ _).2 (s2_ob _ _ _ _).2
      (s2_ob _ _ _ _).1 (by positivity)) (by positivity)).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, inv_pow])
  have p u v (h : s2_v u v m r ≠ 0) : 0 < min v (s2_d m (r + 1)) - max u (s2_d m r) :=
    (lt_max_iff.1 ((s2_ob u v m r).1.lt_of_ne' h)).resolve_left (lt_irrefl 0)
  have hm := right_ne_zero_of_mul hp.ne'
  have := p s t (left_ne_zero_of_mul hm); have := p c d (right_ne_zero_of_mul hm)
  exact ⟨by linarith [min_le_left t (s2_d m (r + 1)), le_max_right s (s2_d m r)],
    by linarith [min_le_right d (s2_d m (r + 1)), le_max_left c (s2_d m r)]⟩

private noncomputable def s2_tn (l j : ℕ) (t : ℝ) : ℝ := s2_hd (s2_v 0 t) l j

private theorem s2_tl (l j : ℕ) (t : ℝ) : |s2_tn l j t| ≤ 2⁻¹ * (3 / 4 : ℝ) ^ l := by
  have h1 : |s2_tn l j t| ≤ Real.sqrt (2 ^ l) / 2 ^ (l + 1) := by
    unfold s2_tn s2_hd; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.2
      ⟨by linarith [(s2_ob 0 t (l + 1) (2 * j)).2, (s2_ob 0 t (l + 1) (2 * j + 1)).1],
        by linarith [(s2_ob 0 t (l + 1) (2 * j + 1)).2, (s2_ob 0 t (l + 1) (2 * j)).1]⟩)
      (Real.sqrt_nonneg _)
  have h2 : Real.sqrt (2 ^ l) ≤ (3 / 2 : ℝ) ^ l :=
    Real.sqrt_sq (show (0 : ℝ) ≤ (3 / 2) ^ l by positivity) ▸ Real.sqrt_le_sqrt
      (by rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) l)
  refine h1.trans ((div_le_div_of_nonneg_right h2 (by positivity)).trans_eq ?_)
  rw [pow_succ', show (3 / 2 : ℝ) ^ l / (2 * 2 ^ l) = 2⁻¹ * ((3 / 2) ^ l / 2 ^ l) by ring,
    ← div_pow]; norm_num

private theorem s2_t1 (l j : ℕ) (t : ℝ) : |s2_tn l j t| ≤ 1 := by
  linarith [s2_tl l j t, pow_le_one₀ (n := l) (a := (3 / 4 : ℝ)) (by positivity) (by norm_num)]

private theorem s2_ts {l j : ℕ} {t : ℝ} (h : s2_tn l j t ≠ 0) :
    s2_d l j < t ∧ t < s2_d l (j + 1) := by
  have hne : s2_v 0 t (l + 1) (2 * j) ≠ s2_v 0 t (l + 1) (2 * j + 1) := fun e =>
    h (by simp [s2_tn, s2_hd, e])
  refine ⟨lt_of_not_ge fun ht => hne ?_, lt_of_not_ge fun ht => hne ?_⟩
  · have hz : ∀ r ≥ 2 * j, s2_v 0 t (l + 1) r = 0 := fun r hr => max_eq_left (by
      linarith [s2_d2 l j ▸ s2_nm (l + 1) hr, min_le_left t (s2_d (l + 1) (r + 1)),
        le_max_right (0 : ℝ) (s2_d (l + 1) r)])
    exact (hz _ le_rfl).trans (hz _ (Nat.le_succ _)).symm
  · have hf : ∀ r ≤ 2 * j + 1, s2_v 0 t (l + 1) r = ((2 : ℝ) ^ (l + 1))⁻¹ := fun r hr => by
      rw [s2_v, min_eq_right ((s2_nm _ (Nat.succ_le_succ hr)).trans
          ((s2_d2 l (j + 1)).symm ▸ ht)),
        max_eq_right (show 0 ≤ s2_d _ _ by rw [s2_d]; positivity), s2_df,
        max_eq_right (by positivity)]
    exact (hf _ (Nat.le_succ _)).trans (hf _ le_rfl).symm

private noncomputable def s2_pl (m : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ m * ∑ j ∈ Finset.range (2 ^ m), (f (s2_d m (j + 1)) - f (s2_d m j)) * s2_v 0 t m j

private noncomputable def s2_dyadicPL (m : ℕ) (g : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (s2_pl m (fun u => (g u).1) t, s2_pl m (fun u => (g u).2) t)

private theorem s2_dyadicPL_continuous (m : ℕ) (g : ℝ → ℝ × ℝ) :
    ContinuousOn (s2_dyadicPL m g) (Set.Icc 0 1) :=
  Continuous.continuousOn (by unfold s2_dyadicPL s2_pl s2_v; fun_prop)

open Finset in
private theorem s2_pb (m j : ℕ) (hj : j < 2 ^ m) (f : ℝ → ℝ) (hf0 : f 0 = 0)
    {t : ℝ} (ht1 : s2_d m j ≤ t) (ht2 : t ≤ s2_d m (j + 1)) :
    s2_pl m f t = f (s2_d m j) +
      (2 : ℝ) ^ m * (t - s2_d m j) * (f (s2_d m (j + 1)) - f (s2_d m j)) := by
  have hn r : 0 ≤ s2_d m r := by unfold s2_d; positivity
  rw [s2_pl, mul_sum, show 2 ^ m = j + 1 + (2 ^ m - (j + 1)) by omega, sum_range_add,
    sum_range_succ, (sum_congr rfl fun r hr => show (2 : ℝ) ^ m * ((f (s2_d m (r + 1)) -
        f (s2_d m r)) * s2_v 0 t m r) = f (s2_d m (r + 1)) - f (s2_d m r) by
      rw [s2_v, min_eq_right ((s2_nm m (mem_range.1 hr)).trans ht1), max_eq_right (hn r),
        s2_df, max_eq_right (by positivity), mul_left_comm, mul_inv_cancel₀ (by positivity),
        mul_one]).trans (by
      simpa [hf0, show s2_d m 0 = 0 by simp [s2_d]] using
        sum_range_sub (fun r => f (s2_d m r)) j),
    show s2_v 0 t m j = t - s2_d m j by
      rw [s2_v, min_eq_left ht2, max_eq_right (hn j), max_eq_right (sub_nonneg.2 ht1)],
    sum_eq_zero fun k _ => by
      rw [s2_v, max_eq_left (by
        linarith [s2_nm m (Nat.le_add_right (j + 1) k), min_le_left t (s2_d m (j + 1 + k + 1)),
          le_max_right (0 : ℝ) (s2_d m (j + 1 + k))]),
        mul_zero, mul_zero], add_zero]; ring

private theorem s2_dyadicPL_node (m k : ℕ) (hk : k ≤ 2 ^ m) (g : ℝ → ℝ × ℝ)
    (hg0 : g 0 = (0, 0)) :
    s2_dyadicPL m g ((k : ℝ) / (2 : ℝ) ^ m) = g ((k : ℝ) / (2 : ℝ) ^ m) := by
  have h1 (f : ℝ → ℝ) (hf0 : f 0 = 0) : s2_pl m f (s2_d m k) = f (s2_d m k) := by
    rcases hk.lt_or_eq with hlt | rfl
    · rw [s2_pb m k hlt f hf0 le_rfl (s2_nm m (Nat.le_succ k))]; ring
    · have hs : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel Nat.one_le_two_pow
      have hj : 2 ^ m - 1 < 2 ^ m := by omega
      rw [s2_pb m _ hj f hf0 (s2_nm m hj.le) (hs ▸ le_rfl),
        show s2_d m (2 ^ m) = s2_d m (2 ^ m - 1 + 1) from congrArg _ hs.symm,
        s2_df, mul_inv_cancel₀ (by positivity)]; ring
  exact Prod.ext (h1 (fun u => (g u).1) (by simp [hg0])) (h1 (fun u => (g u).2) (by simp [hg0]))

private theorem s2_dyadicPL_inc (m j : ℕ) (hj : j < 2 ^ m) (g : ℝ → ℝ × ℝ) (hg0 : g 0 = (0, 0))
    {a b : ℝ} (ha : (j : ℝ) / (2 : ℝ) ^ m ≤ a) (hab : a ≤ b)
    (hb : b ≤ ((j : ℝ) + 1) / (2 : ℝ) ^ m) :
    (s2_dyadicPL m g b).1 - (s2_dyadicPL m g a).1 =
      (2 : ℝ) ^ m * (b - a) *
        ((g (((j : ℝ) + 1) / (2 : ℝ) ^ m)).1 - (g ((j : ℝ) / (2 : ℝ) ^ m)).1) ∧
    (s2_dyadicPL m g b).2 - (s2_dyadicPL m g a).2 =
      (2 : ℝ) ^ m * (b - a) *
        ((g (((j : ℝ) + 1) / (2 : ℝ) ^ m)).2 - (g ((j : ℝ) / (2 : ℝ) ^ m)).2) := by
  have hb' : b ≤ s2_d m (j + 1) := (s2_ns m j).symm ▸ hb
  have h1 (f : ℝ → ℝ) (hf0 : f 0 = 0) : s2_pl m f b - s2_pl m f a =
      (2 : ℝ) ^ m * (b - a) * (f (s2_d m (j + 1)) - f (s2_d m j)) := by
    rw [s2_pb m j hj f hf0 (ha.trans hab) hb', s2_pb m j hj f hf0 ha (hab.trans hb')]; ring
  exact ⟨by simpa [s2_dyadicPL, s2_ns, s2_d] using h1 (fun u => (g u).1) (by simp [hg0]),
    by simpa [s2_dyadicPL, s2_ns, s2_d] using h1 (fun u => (g u).2) (by simp [hg0])⟩

open MeasureTheory in
private theorem s2_fc {f ψ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Set.Icc a b)) (hfd : DifferentiableOn ℝ f (Set.Ioo a b))
    (hfi : IntervalIntegrable (deriv f) volume a b) (hψ : IntegrableOn ψ (Set.Ioc a b))
    (hle : ∀ s, deriv f s ^ 2 ≤ ψ s) :
    IntegrableOn (fun s => deriv f s ^ 2) (Set.Ioc a b) ∧
      (f b - f a) ^ 2 ≤ (b - a) * ∫ s in Set.Ioc a b, deriv f s ^ 2 := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hfi
  have hq : IntegrableOn (fun s => deriv f s ^ 2) (Set.Ioc a b) :=
    hψ.mono' (hi.aestronglyMeasurable.pow 2)
      (.of_forall fun s => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hle s))
  have hl : 0 < b - a := sub_pos.2 hab
  have hftc : ∫ s in Set.Ioc a b, deriv f s = f b - f a :=
    (intervalIntegral.integral_of_le hab.le).symm.trans
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hfc
        (fun _ hx => (hfd.differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt) hfi)
  set c := (f b - f a) / (b - a)
  have hnn : 0 ≤ ∫ s in Set.Ioc a b, (deriv f s ^ 2 - 2 * c * deriv f s + c ^ 2) :=
    integral_nonneg fun s => by
      rw [show deriv f s ^ 2 - 2 * c * deriv f s + c ^ 2 = (deriv f s - c) ^ 2 by ring]; positivity
  have hsb : IntegrableOn (fun s => deriv f s ^ 2 - 2 * c * deriv f s) (Set.Ioc a b) :=
    hq.sub (hi.const_mul (2 * c))
  rw [integral_add hsb
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
    integral_sub hq (hi.const_mul (2 * c)), integral_const_mul, hftc, setIntegral_const,
    smul_eq_mul, Real.volume_real_Ioc_of_le hab.le] at hnn
  have hm : 0 ≤ (b - a) * (∫ s in Set.Ioc a b, deriv f s ^ 2) - (f b - f a) ^ 2 :=
    (mul_nonneg hl.le hnn).trans_eq (by dsimp [c]; field_simp [hl.ne']; ring)
  exact ⟨hq, by linarith⟩

open MeasureTheory Finset in
private theorem s2_dyadicPL_energy_le (m : ℕ) {g : ℝ → ℝ × ℝ}
    (hg1 : ContinuousOn g (Set.Icc 0 1))
    (hgd : ∀ (j : ℕ), j < 2 ^ m →
      DifferentiableOn ℝ (fun u => (g u).1)
        (Set.Ioo ((j : ℝ) / (2 : ℝ) ^ m) (((j : ℝ) + 1) / (2 : ℝ) ^ m)) ∧
      DifferentiableOn ℝ (fun u => (g u).2)
        (Set.Ioo ((j : ℝ) / (2 : ℝ) ^ m) (((j : ℝ) + 1) / (2 : ℝ) ^ m)))
    (hgi : MeasureTheory.IntegrableOn
      (fun s => (deriv (fun u => (g u).1) s) ^ 2 + (deriv (fun u => (g u).2) s) ^ 2)
      (Set.Icc 0 1))
    (hgi1 : ∀ (j : ℕ), j < 2 ^ m →
      IntervalIntegrable (deriv (fun u => (g u).1)) MeasureTheory.volume
        ((j : ℝ) / (2 : ℝ) ^ m) (((j : ℝ) + 1) / (2 : ℝ) ^ m) ∧
      IntervalIntegrable (deriv (fun u => (g u).2)) MeasureTheory.volume
        ((j : ℝ) / (2 : ℝ) ^ m) (((j : ℝ) + 1) / (2 : ℝ) ^ m)) :
    (2 : ℝ) ^ m * ∑ j ∈ Finset.range (2 ^ m),
      (((g (((j : ℝ) + 1) / (2 : ℝ) ^ m)).1 - (g ((j : ℝ) / (2 : ℝ) ^ m)).1) ^ 2 +
        ((g (((j : ℝ) + 1) / (2 : ℝ) ^ m)).2 - (g ((j : ℝ) / (2 : ℝ) ^ m)).2) ^ 2) ≤
      ∫ s in Set.Icc (0 : ℝ) 1,
        ((deriv (fun u => (g u).1) s) ^ 2 + (deriv (fun u => (g u).2) s) ^ 2) := by
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have hsub j (hj : j < 2 ^ m) : Set.Icc (s2_d m j) (s2_d m (j + 1)) ⊆ Set.Icc 0 1 := fun _ hx =>
    ⟨le_trans (by unfold s2_d; positivity) hx.1,
      hx.2.trans (by rw [s2_d, div_le_one hp]; exact_mod_cast (hj : j + 1 ≤ 2 ^ m))⟩
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := s2_d m) (μ := volume)
    fun j hj => (intervalIntegrable_iff_integrableOn_Ioc_of_le (s2_nm m (Nat.le_succ j))).2
      (hgi.mono_set (Set.Ioc_subset_Icc_self.trans (hsub j hj)))
  rw [show s2_d m 0 = 0 by simp [s2_d], show s2_d m (2 ^ m) = 1 by simp [s2_d, hp.ne'],
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hadj
  rw [mul_sum]; refine (sum_le_sum fun j hjr => ?_).trans hadj.le
  have hj := mem_range.1 hjr
  have e := (s2_ns m j).symm
  have hab : s2_d m j < s2_d m (j + 1) := e ▸ div_lt_div_of_pos_right (by linarith) hp
  have hψ := hgi.mono_set (Set.Ioc_subset_Icc_self.trans (hsub j hj))
  obtain ⟨q1, b1⟩ := s2_fc (f := fun u => (g u).1) hab
    ((continuous_fst.comp_continuousOn hg1).mono (hsub j hj))
    (e ▸ (hgd j hj).1) (e ▸ (hgi1 j hj).1) hψ fun _ => le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨q2, b2⟩ := s2_fc (f := fun u => (g u).2) hab
    ((continuous_snd.comp_continuousOn hg1).mono (hsub j hj))
    (e ▸ (hgd j hj).2) (e ▸ (hgi1 j hj).2) hψ fun _ => le_add_of_nonneg_left (sq_nonneg _)
  rw [intervalIntegral.integral_of_le hab.le, integral_add q1 q2, e]
  have hs := add_le_add b1 b2; rw [← mul_add, s2_df] at hs
  have hm := mul_le_mul_of_nonneg_left hs hp.le
  rwa [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at hm

private def s2_gd : Set (ℕ → ℝ) :=
  {ξ | ∃ L : ℕ, ∀ l ≥ L, ∀ j < 2 ^ l, |ξ (2 ^ l + j)| ≤ (l : ℝ) + 2}

private noncomputable def s2_lv (l : ℕ) (t : ℝ) (ξ : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ l), ξ (2 ^ l + j) * s2_tn l j t

private noncomputable def s2_p (M : ℕ) (t : ℝ) (ξ : ℕ → ℝ) : ℝ :=
  ξ 0 * s2_v 0 t 0 0 + ∑ l ∈ Finset.range M, s2_lv l t ξ

private noncomputable def s2_b (t : ℝ) (ξ : ℕ → ℝ) : ℝ :=
  s2_gd.indicator (fun ξ => ξ 0 * s2_v 0 t 0 0 + ∑' l : ℕ, s2_lv l t ξ) ξ

private theorem s2_lt {l : ℕ} {t : ℝ} {ξ : ℕ → ℝ}
    (hξ : ∀ j < 2 ^ l, |ξ (2 ^ l + j)| ≤ (l : ℝ) + 2) :
    |s2_lv l t ξ| ≤ 3 * (7 / 8 : ℝ) ^ l := by
  have hlin (n : ℕ) : (n : ℝ) + 2 ≤ 6 * (7 / 6 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [one_le_pow₀ (a := (7 / 6 : ℝ)) (by norm_num) (n := k)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((s2_ss l t
    (B := (6 * (7 / 6 : ℝ) ^ l) * (2⁻¹ * (3 / 4) ^ l)) (by positivity)
    (fun _ _ hj => by simp [show s2_tn l _ t = 0 by by_contra h; exact hj (s2_ts h)])
    fun j hj => by
      rw [abs_mul]; exact mul_le_mul ((hξ j (Finset.mem_range.1 hj)).trans (hlin l))
        (s2_tl l j t) (by positivity) (by positivity)).trans_eq ?_)
  rw [show 6 * (7 / 6 : ℝ) ^ l * (2⁻¹ * (3 / 4) ^ l) = 3 * ((7 / 6) ^ l * (3 / 4) ^ l) by ring,
    ← mul_pow]; norm_num

private theorem s2_lm {ξ : ℕ → ℝ} (hξ : ξ ∈ s2_gd) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ l t, ‖s2_lv l t ξ‖ ≤ u l := by
  rcases hξ with ⟨L, hL⟩
  refine ⟨fun l => if l < L then ∑ j ∈ Finset.range (2 ^ l), |ξ (2 ^ l + j)|
    else 3 * (7 / 8 : ℝ) ^ l, (summable_nat_add_iff L).1 (((summable_nat_add_iff L).2
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 3)).congr
      fun _ => (if_neg (by omega)).symm), fun l t => ?_⟩
  dsimp only; rw [Real.norm_eq_abs]; split_ifs with hl
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (s2_t1 l j t))
  · exact s2_lt (hL l (Nat.le_of_not_lt hl))

private theorem s2_bs {ξ : ℕ → ℝ} (hξ : ξ ∈ s2_gd) (m : ℕ) (t : ℝ) :
    s2_b t ξ = s2_p m t ξ + ∑' k, s2_lv (k + m) t ξ := by
  obtain ⟨u, hu, hle⟩ := s2_lm hξ
  rw [s2_b, s2_p, Set.indicator_of_mem hξ,
    ← (Summable.of_norm_bounded hu (hle · t)).sum_add_tsum_nat_add m, add_assoc]

private theorem s2_tp {ξ : ℕ → ℝ} (hξ : ξ ∈ s2_gd) (t : ℝ) :
    Filter.Tendsto (fun M => s2_p M t ξ) Filter.atTop (nhds (s2_b t ξ)) := by
  obtain ⟨u, hu, hle⟩ := s2_lm hξ
  rw [s2_b, Set.indicator_of_mem hξ]
  exact tendsto_const_nhds.add (Summable.of_norm_bounded hu (hle · t)).hasSum.tendsto_sum_nat

private theorem s2_mb (t : ℝ) : Measurable (s2_b t) := by
  have hmg : MeasurableSet s2_gd := by
    rw [show s2_gd = ⋃ L : ℕ, ⋂ (l : ℕ) (_ : L ≤ l) (j : ℕ) (_ : j < 2 ^ l),
      {ξ : ℕ → ℝ | |ξ (2 ^ l + j)| ≤ (l : ℝ) + 2} by ext; simp [s2_gd]]
    exact .iUnion fun _ => .iInter fun _ => .iInter fun _ => .iInter fun _ => .iInter fun _ =>
      (isClosed_le (continuous_abs.comp (continuous_apply _)) continuous_const).measurableSet
  refine measurable_of_tendsto_metrizable (fun M => Measurable.indicator (f := s2_p M t)
    (((measurable_pi_apply 0).mul measurable_const).add (Finset.measurable_sum _ fun l _ =>
      Finset.measurable_sum _ fun j _ => (measurable_pi_apply (2 ^ l + j)).mul measurable_const))
    hmg)
    (tendsto_pi_nhds.2 fun ξ => ?_)
  by_cases hξ : ξ ∈ s2_gd
  · simp_rw [Set.indicator_of_mem hξ]; exact s2_tp hξ t
  · simp [hξ, s2_b]

private theorem s2_cb (ξ : ℕ → ℝ) : ContinuousOn (fun t => s2_b t ξ) (Set.Icc 0 1) := by
  by_cases hξ : ξ ∈ s2_gd
  · obtain ⟨u, hu, hle⟩ := s2_lm hξ
    rw [show (fun t => s2_b t ξ) = fun t => ξ 0 * s2_v 0 t 0 0 + ∑' l, s2_lv l t ξ from
      funext fun _ => Set.indicator_of_mem hξ _]
    exact (continuous_const.mul (by unfold s2_v; fun_prop)).continuousOn.add
      (continuousOn_tsum (fun _ => (continuous_finsetSum _ fun _ _ =>
        continuous_const.mul (by unfold s2_tn s2_hd s2_v; fun_prop)).continuousOn)
        hu fun l t _ => hle l t)
  · simpa [s2_b, hξ] using continuousOn_const

private theorem s2_b0 (ξ : ℕ → ℝ) : s2_b 0 ξ = 0 := by
  have hz k r : s2_v 0 0 k r = 0 := max_eq_left
    (by linarith [min_le_left (0 : ℝ) (s2_d k (r + 1)), le_max_left (0 : ℝ) (s2_d k r)])
  exact Set.indicator_apply_eq_zero.2 fun _ => by simp [s2_lv, s2_tn, s2_hd, hz]

private theorem s2_lg (l j : ℕ) (hj : j < 2 ^ l) : Nat.log 2 (2 ^ l + j) = l := by
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩), pow_succ, Nat.mul_two]; omega

private noncomputable def s2_ic (α : ℕ → ℕ → ℝ) (a0 : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then a0 else s2_hd α (Nat.log 2 i) (i - 2 ^ Nat.log 2 i)

open Finset in
private theorem s2_is (m : ℕ) (h : ℕ → ℝ) :
    h 0 + ∑ l ∈ range m, ∑ j ∈ range (2 ^ l), h (2 ^ l + j) = ∑ i ∈ range (2 ^ m), h i := by
  induction m with
  | zero => simp
  | succ _ ih => rw [sum_range_succ, ← add_assoc, ih, ← sum_range_add, pow_succ, Nat.mul_two]

open Finset in
private theorem s2_ib {α β : ℕ → ℕ → ℝ} {a0 b0 : ℝ} (ha0 : a0 = α 0 0) (hb0 : b0 = β 0 0)
    (hα : ∀ l j, α l j = α (l + 1) (2 * j) + α (l + 1) (2 * j + 1))
    (hβ : ∀ l j, β l j = β (l + 1) (2 * j) + β (l + 1) (2 * j + 1)) (m : ℕ) :
    ∑ i ∈ range (2 ^ m), s2_ic α a0 i * s2_ic β b0 i =
      (2 : ℝ) ^ m * ∑ r ∈ range (2 ^ m), α m r * β m r := by
  have hd γ x l j (hj : j < 2 ^ l) : s2_ic γ x (2 ^ l + j) = s2_hd γ l j := by
    rw [s2_ic, if_neg (by positivity), s2_lg l j hj, Nat.add_sub_cancel_left]
  rw [← s2_is m, show s2_ic α a0 0 = α 0 0 from ha0, show s2_ic β b0 0 = β 0 0 from hb0,
    ← s2_hb α β hα hβ m]
  exact congrArg _ (sum_congr rfl fun l _ => sum_congr rfl fun j hj => by
    rw [hd _ _ l j (mem_range.1 hj), hd _ _ l j (mem_range.1 hj)])

private noncomputable def s2_sc (i : ℕ) (t : ℝ) : ℝ := s2_ic (s2_v 0 t) (s2_v 0 t 0 0) i

open Finset in
private theorem s2_pr (M : ℕ) (t : ℝ) (ξ : ℕ → ℝ) :
    s2_p M t ξ = ∑ i ∈ range (2 ^ M), s2_sc i t * ξ i := by
  rw [← s2_is M (fun i => s2_sc i t * ξ i), show s2_sc 0 t = _ from rfl, mul_comm]
  exact congrArg _ (sum_congr rfl fun l _ => sum_congr rfl fun j hj => by
    rw [s2_sc, s2_ic, if_neg (by positivity), s2_lg l j (mem_range.1 hj),
      Nat.add_sub_cancel_left, mul_comm]; rfl)

private noncomputable def s2_fd (f : ℝ → ℝ) (l j : ℕ) : ℝ := f (s2_d l (j + 1)) - f (s2_d l j)

private theorem s2_fp (f : ℝ → ℝ) (l j : ℕ) :
    s2_fd f l j = s2_fd f (l + 1) (2 * j) + s2_fd f (l + 1) (2 * j + 1) := by
  unfold s2_fd; rw [s2_d2, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, s2_d2]; ring

open Finset in
private theorem s2_bh (m : ℕ) (f : ℝ → ℝ) (hf0 : f 0 = 0) {ξ : ℕ → ℝ}
    (hξ : ξ ∈ s2_gd) (t : ℝ) :
    s2_b t (fun i => if i < 2 ^ m then ξ i + s2_ic (s2_fd f) (f 1) i else ξ i) =
      s2_b t ξ + s2_pl m f t := by
  let c := s2_ic (s2_fd f) (f 1)
  let ξ' i := if i < 2 ^ m then ξ i + c i else ξ i
  have ht l (h : l ≥ m) j (_ : j < 2 ^ l) : ξ' (2 ^ l + j) = ξ (2 ^ l + j) :=
    if_neg (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) h; omega)
  have hξ' : ξ' ∈ s2_gd := let ⟨L, hL⟩ := hξ; ⟨max L m, fun l hl j hj =>
    (ht l ((le_max_right _ _).trans hl) j hj).symm ▸ hL l ((le_max_left _ _).trans hl) j hj⟩
  have hcm : ∑ i ∈ range (2 ^ m), s2_sc i t * c i = s2_pl m f t := by
    dsimp only [s2_sc, c]; rw [s2_ib rfl (by simp [s2_fd, s2_d, hf0]) (s2_vp 0 t)
      (s2_fp f) m, s2_pl]; exact congrArg _ (sum_congr rfl fun _ _ => mul_comm _ _)
  rw [s2_bs hξ' m t, s2_bs hξ m t, show (fun k => s2_lv (k + m) t ξ') =
      fun k => s2_lv (k + m) t ξ from funext fun k => sum_congr rfl fun j hj => by
      rw [ht _ (Nat.le_add_left m k) j (mem_range.1 hj)],
    s2_pr, s2_pr, ← hcm, ← add_right_comm, ← sum_add_distrib]
  exact congrArg (· + _) (sum_congr rfl fun i hi => by
    dsimp [ξ']; rw [if_pos (mem_range.1 hi), mul_add])

open MeasureTheory ProbabilityTheory in
private noncomputable def s2_Q : Measure (ℕ → ℝ) := .infinitePi fun _ => gaussianReal 0 1

private theorem s2_q1 : MeasureTheory.IsProbabilityMeasure s2_Q := by unfold s2_Q; infer_instance

open MeasureTheory ProbabilityTheory Finset in
private theorem s2_tb (m : ℕ) :
    s2_Q {ξ | ∃ l ≥ m, ∃ j < 2 ^ l, (l : ℝ) + 2 < |ξ (2 ^ l + j)|} ≤ (2⁻¹ : ENNReal) ^ m := by
  let μ := gaussianReal 0 1
  have he2 : Real.exp (-2) ≤ 4⁻¹ := by
    have := Real.add_one_le_exp 1; rw [Real.exp_neg]
    exact inv_anti₀ (by positivity)
      (by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith)
  have hlvl (l : ℕ) : s2_Q {ξ | ∃ j < 2 ^ l, (l : ℝ) + 2 < |ξ (2 ^ l + j)|} ≤ 2⁻¹ ^ (l + 1) := by
    set r : ℝ := l + 2
    have hup : μ (Set.Ioi r) ≤ .ofReal (4⁻¹ * 4⁻¹ ^ l) :=
      (measure_mono Set.Ioi_subset_Ici_self).trans ((ofReal_measureReal).symm.trans_le
        (ENNReal.ofReal_le_ofReal (((measure_ge_le_exp_mul_mgf r (by positivity)
          (integrable_exp_mul_gaussianReal r)).trans_eq (by
            rw [congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) r, ← Real.exp_add]
            congr 1; simp; ring)).trans ((Real.exp_le_exp.2 (by
              dsimp [r]; linarith [sq_nonneg (l : ℝ)] : -(r ^ 2 / 2) ≤ -2 + l * (-2))).trans
            (by rw [Real.exp_add, Real.exp_nat_mul]; exact mul_le_mul he2
                  (pow_le_pow_left₀ (by positivity) he2 l) (by positivity) (by positivity))))))
    have hlo : μ {x | r < -x} = μ (Set.Ioi r) := by
      conv_rhs =>
        rw [← show μ.map (-·) = μ by simpa [μ] using gaussianReal_map_neg (μ := 0) (v := 1)]
      exact (Measure.map_apply (f := (-·)) measurable_neg measurableSet_Ioi).symm
    rw [show {ξ : ℕ → ℝ | ∃ j < 2 ^ l, r < |ξ (2 ^ l + j)|} =
      ⋃ j ∈ range (2 ^ l), {ξ | r < |ξ (2 ^ l + j)|} by ext; simp]
    refine (measure_biUnion_finset_le _ _).trans
      ((sum_le_sum (g := fun _ => 2 * .ofReal (4⁻¹ * 4⁻¹ ^ l)) fun j _ => ?_).trans_eq ?_)
    · have hms : MeasurableSet (Set.Ioi r ∪ {x | r < -x}) :=
        measurableSet_Ioi.union (measurableSet_Ioi.preimage measurable_neg)
      rw [show {ξ : ℕ → ℝ | r < |ξ (2 ^ l + j)|} =
          (fun ξ : ℕ → ℝ => ξ (2 ^ l + j)) ⁻¹' (Set.Ioi r ∪ {x | r < -x}) by ext; simp [lt_abs],
        ← Measure.map_apply (measurable_pi_apply (2 ^ l + j)) hms,
        show s2_Q.map _ = μ from Measure.infinitePi_map_eval (fun _ : ℕ => μ) _]
      exact (measure_union_le _ _).trans (by rw [hlo, two_mul]; exact add_le_add hup hup)
    · rw [sum_const, card_range, nsmul_eq_mul,
        show ((2 ^ l : ℕ) : ENNReal) = .ofReal (2 ^ l) by
          rw [← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat],
        show (2 : ENNReal) = .ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul (by positivity),
        show (2 : ℝ) ^ l * (2 * (4⁻¹ * 4⁻¹ ^ l)) = 2⁻¹ * (2 * 4⁻¹) ^ l by rw [mul_pow]; ring,
        show (2 : ℝ) * 4⁻¹ = 2⁻¹ by norm_num, ← pow_succ', ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hsb : {ξ : ℕ → ℝ | ∃ l ≥ m, ∃ j < 2 ^ l, (l : ℝ) + 2 < |ξ (2 ^ l + j)|} ⊆
      ⋃ k, {ξ | ∃ j < 2 ^ (m + k), ((m + k : ℕ) : ℝ) + 2 < |ξ (2 ^ (m + k) + j)|} :=
    fun _ ⟨l, hm, j, hj, h⟩ => Set.mem_iUnion.2
      ⟨l - m, j, (Nat.add_sub_of_le hm).symm ▸ hj, (Nat.add_sub_of_le hm).symm ▸ h⟩
  refine ((measure_mono hsb).trans
    (measure_iUnion_le _)).trans ((ENNReal.tsum_le_tsum fun k => hlvl (m + k)).trans_eq ?_)
  have hsp : (fun k => (2⁻¹ : ENNReal) ^ (m + k + 1)) = fun k => 2⁻¹ ^ m * 2⁻¹ * 2⁻¹ ^ k :=
    funext fun _ => by simp only [← pow_add, ← pow_succ]; congr 1; omega
  rw [hsp, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    show (1 : ENNReal) - 2⁻¹ = 2⁻¹ by norm_num, mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

private theorem s2_ag : ∀ᵐ ξ ∂s2_Q, ξ ∈ s2_gd := MeasureTheory.ae_iff.2 (nonpos_iff_eq_zero.1
  (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) fun m =>
    (MeasureTheory.measure_mono fun _ (h : _ ∉ s2_gd) => by
      by_contra n; exact h ⟨m, fun l a j b => le_of_not_gt fun g => n ⟨l, a, j, b, g⟩⟩).trans
      (s2_tb m)))

open MeasureTheory ProbabilityTheory Finset in
private theorem s2_sg {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) {X : ι → Ω → ℝ} {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hi : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    (hl : ∀ i, P.map (X i) = gaussianReal 0 (Real.toNNReal (v i))) :
    P.map (fun ω => ∑ i ∈ s, X i ω) = gaussianReal 0 (Real.toNNReal (∑ i ∈ s, v i)) := by
  refine cons_induction (by simp) (fun a s has ih => ?_) s
  have hfn : (∑ j ∈ s, X j) = fun ω => ∑ i ∈ s, X i ω := funext fun _ => sum_apply _ _ _
  have h := gaussianReal_add_gaussianReal_of_indepFun
    (hfn ▸ (hi.indepFun_finsetSum_of_notMem hm has).symm) (hl a) ih
  rw [zero_add, ← Real.toNNReal_add (hv a) (sum_nonneg fun i _ => hv i)] at h
  simpa only [sum_cons, Pi.add_def] using h

open MeasureTheory ProbabilityTheory Finset in
private theorem s2_pg (N : ℕ) (a : ℕ → ℝ) :
    s2_Q.map (fun ξ => ∑ i ∈ range N, a i * ξ i) =
      gaussianReal 0 (Real.toNNReal (∑ i ∈ range N, a i ^ 2)) := by
  have := s2_q1
  refine s2_sg (range N) (fun _ => sq_nonneg _)
    (iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun i x => a i * x)
      fun i => measurable_const_mul (a i))
    (fun i => (measurable_const_mul (a i)).comp (measurable_pi_apply i)) fun i => ?_
  rw [show (fun ξ : ℕ → ℝ => a i * ξ i) = (a i * ·) ∘ fun ξ => ξ i from rfl,
    ← Measure.map_map (measurable_const_mul (a i)) (measurable_pi_apply i),
    show s2_Q.map _ = gaussianReal 0 1 from Measure.infinitePi_map_eval _ i,
    gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1; ext; simp [Real.coe_toNNReal _ (sq_nonneg _)]

open MeasureTheory ProbabilityTheory Filter Finset in
private theorem s2_cf (k : ℕ) (t : Fin (k + 1) → ℝ)
    (ht : ∀ r, t r ∈ Set.Icc (0 : ℝ) 1) (hmo : Monotone t) (u : Fin k → ℝ) :
    ∫ ξ, Complex.exp (((∑ r, u r * (s2_b (t r.succ) ξ - s2_b (t r.castSucc) ξ) : ℝ) : ℂ)
        * Complex.I) ∂s2_Q =
      ∏ r, charFun (gaussianReal 0 (Real.toNNReal (t r.succ - t r.castSucc))) (u r) := by
  have := s2_q1
  let d i (r : Fin k) := s2_sc i (t r.succ) - s2_sc i (t r.castSucc)
  let a i := ∑ r, u r * d i r
  let sM M ξ := ∑ r, u r * (s2_p M (t r.succ) ξ - s2_p M (t r.castSucc) ξ)
  have hl M : sM M = fun ξ => ∑ i ∈ range (2 ^ M), a i * ξ i := funext fun _ => by
    dsimp [sM, a, d]; simp_rw [s2_pr, ← sum_sub_distrib, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => by rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
  have hms M : Measurable (sM M) := hl M ▸ measurable_sum _ fun _ _ => by fun_prop
  have hFM M : ∫ ξ, Complex.exp ((sM M ξ : ℂ) * Complex.I) ∂s2_Q =
      Complex.exp (-((∑ i ∈ range (2 ^ M), a i ^ 2 : ℝ) : ℂ) / 2) := by
    have hcf := charFun_gaussianReal (μ := 0) (v := Real.toNNReal (∑ i ∈ range (2 ^ M), a i ^ 2)) 1
    rw [← s2_pg (2 ^ M) a, ← hl M, charFun_apply_real,
      integral_map (hms M).aemeasurable (by fun_prop)] at hcf
    simpa [neg_div, Real.coe_toNNReal _ (sum_nonneg fun _ _ => sq_nonneg _)] using hcf
  have hd r i : d i r = s2_ic (s2_v (t r.castSucc) (t r.succ))
      (s2_v (t r.castSucc) (t r.succ) 0 0) i := by
    have hm := hmo (Fin.castSucc_le_succ r)
    unfold d s2_sc s2_ic; split_ifs; · exact s2_vs hm 0 0
    unfold s2_hd; rw [← s2_vs hm, ← s2_vs hm]; ring
  have hV : Tendsto (fun M => ∑ i ∈ range (2 ^ M), a i ^ 2) atTop
      (nhds (∑ r, u r ^ 2 * (t r.succ - t r.castSucc))) := by
    have hx M : ∑ i ∈ range (2 ^ M), a i ^ 2 = ∑ p, ∑ q, u p * u q * ((2 : ℝ) ^ M *
        ∑ j ∈ range (2 ^ M), s2_v (t p.castSucc) (t p.succ) M j *
          s2_v (t q.castSucc) (t q.succ) M j) := by
      simp_rw [a, sq, sum_mul_sum]; rw [sum_comm]; refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]; refine sum_congr rfl fun q _ => ?_
      rw [← s2_ib rfl rfl (s2_vp _ _) (s2_vp _ _) M, mul_sum]
      exact sum_congr rfl fun _ _ => by rw [← hd, ← hd]; ring
    simp_rw [hx, show ∑ r, u r ^ 2 * (t r.succ - t r.castSucc) = ∑ p, ∑ q,
      if p = q then u p * u q * (t p.succ - t p.castSucc) else 0 from
      sum_congr rfl fun _ _ => by simp [sq]]
    refine tendsto_finsetSum univ fun p _ => tendsto_finsetSum univ fun q _ => ?_
    rcases lt_trichotomy p q with h | rfl | h
    · rw [if_neg h.ne]; simpa using (s2_or (hmo (Fin.succ_le_castSucc_iff.2 h))).const_mul _
    · simpa using (s2_vr (ht _).1 (hmo (Fin.castSucc_le_succ p)) (ht _).2).const_mul _
    · rw [if_neg h.ne']; simpa using ((s2_or (s := t q.castSucc) (d := t p.succ)
        (hmo (Fin.succ_le_castSucc_iff.2 h))).congr fun M => by
          simp_rw [mul_comm (s2_v (t q.castSucc) _ M _)]).const_mul _
  refine (tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
    (F := fun M ξ => Complex.exp ((sM M ξ : ℂ) * Complex.I)) (fun _ => 1)
    (fun M => (by have := hms M; fun_prop : Measurable _).aestronglyMeasurable)
    (integrable_const 1) (fun _ => .of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
    (s2_ag.mono fun _ hξ => (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp (tendsto_finsetSum univ fun _ _ =>
        ((s2_tp hξ _).sub (s2_tp hξ _)).const_mul _)).mul_const _)))
    (by simp_rw [hFM]; exact (Complex.continuous_exp.tendsto _).comp
          (((Complex.continuous_ofReal.tendsto _).comp hV).neg.div_const 2))).trans ?_
  rw [prod_congr rfl fun r (_ : r ∈ univ) => show charFun _ (u r) =
      Complex.exp (-((u r ^ 2 * (t r.succ - t r.castSucc) : ℝ) : ℂ) / 2) by
      rw [charFun_gaussianReal, Real.coe_toNNReal _ (sub_nonneg.2 (hmo (Fin.castSucc_le_succ r)))]
      congr 1; push_cast; ring, ← Complex.exp_sum]
  congr 1; push_cast; simp_rw [neg_div, sum_div, ← sum_neg_distrib]

open MeasureTheory ProbabilityTheory in
private theorem s2_bl {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    s2_Q.map (fun ξ => s2_b t ξ - s2_b s ξ) = gaussianReal 0 (Real.toNNReal (t - s)) := by
  have := s2_q1
  have hm : Measurable (fun ξ => s2_b t ξ - s2_b s ξ) := (s2_mb t).sub (s2_mb s)
  have := Measure.isProbabilityMeasure_map (μ := s2_Q) hm.aemeasurable
  refine Measure.ext_of_charFun (funext fun u => ?_)
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  simpa using s2_cf 1 ![s, t]
    (fun r => by fin_cases r; exacts [⟨hs, hst.trans ht⟩, ⟨hs.trans hst, ht⟩])
    (Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; exact hst) fun _ => u

open MeasureTheory ProbabilityTheory in
private theorem s2_bi (k : ℕ) (t : Fin (k + 1) → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) (hmo : Monotone t) :
    iIndepFun (fun (i : Fin k) ξ => s2_b (t i.succ) ξ - s2_b (t i.castSucc) ξ) s2_Q := by
  have := s2_q1
  let X (i : Fin k) ξ := s2_b (t i.succ) ξ - s2_b (t i.castSucc) ξ
  have hm i : Measurable (X i) := (s2_mb _).sub (s2_mb _)
  have := Measure.isProbabilityMeasure_map (μ := s2_Q) (measurable_pi_lambda _ hm).aemeasurable
  have _ i := Measure.isProbabilityMeasure_map (μ := s2_Q) (hm i).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable, ← charFun_eq_pi_iff]
  intro u
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    integral_map (measurable_pi_lambda _ hm).aemeasurable (by fun_prop)]
  simp_rw [PiLp.inner_apply, show ∀ i, s2_Q.map (X i) =
    gaussianReal 0 (Real.toNNReal (t i.succ - t i.castSucc)) from fun i =>
    s2_bl (ht i.castSucc).1 (hmo (Fin.castSucc_le_succ i)) (ht i.succ).2]
  exact s2_cf k t ht hmo fun i => u i

private noncomputable def s2_canonP : MeasureTheory.Measure CanonOmega :=
  MeasureTheory.Measure.pi (fun _ : Fin 4 =>
    MeasureTheory.Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1))

private noncomputable def s2_canonW : ℝ → CanonOmega → ℝ × ℝ := fun t ω =>
  (s2_b t (ω 0), s2_b t (ω 1))

private noncomputable def s2_canonW' : ℝ → CanonOmega → ℝ × ℝ := fun t ω =>
  (s2_b t (ω 2), s2_b t (ω 3))

open MeasureTheory ProbabilityTheory in
private theorem s2_cm (c : Fin 4) :
    IsStdBrownian (fun t (ω : CanonOmega) => s2_b t (ω c)) s2_canonP := by
  have := s2_q1
  have hev : s2_canonP.map (fun ω : CanonOmega => ω c) = s2_Q :=
    (measurePreserving_eval (fun _ : Fin 4 => s2_Q) c).map_eq
  have hpc : IsProbabilityMeasure s2_canonP := by unfold s2_canonP; infer_instance
  refine ⟨hpc, fun t => (s2_mb t).comp (measurable_pi_apply c),
    fun ω => s2_cb (ω c), .of_forall fun ω => s2_b0 (ω c), fun s t hs hst ht => ?_,
    fun k t ht hmo => ?_⟩
  · have hf : Measurable (fun ξ => s2_b t ξ - s2_b s ξ) := (s2_mb t).sub (s2_mb s)
    change s2_canonP.map ((fun ξ => s2_b t ξ - s2_b s ξ) ∘ fun ω => ω c) = _
    rw [← Measure.map_map hf (measurable_pi_apply c), hev]; exact s2_bl hs hst ht
  · let X (i : Fin k) ξ := s2_b (t i.succ) ξ - s2_b (t i.castSucc) ξ
    have hm i : Measurable (X i) := (s2_mb _).sub (s2_mb _)
    have hX : Measurable (fun ξ i => X i ξ) := measurable_pi_lambda _ hm
    have hmc i : AEMeasurable (fun ω : CanonOmega => X i (ω c)) s2_canonP :=
      ((hm i).comp (measurable_pi_apply c)).aemeasurable
    rw [iIndepFun_iff_map_fun_eq_pi_map hmc,
      show (fun (ω : CanonOmega) i => X i (ω c)) = (fun ξ i => X i ξ) ∘ fun ω => ω c from rfl,
      ← Measure.map_map hX (measurable_pi_apply c), hev,
      (iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable).1 (s2_bi k t ht hmo)]
    congr 1; ext i : 1; have hmi := hm i
    rw [show (fun ω : CanonOmega => X i (ω c)) = X i ∘ fun ω => ω c from rfl,
      ← Measure.map_map hmi (measurable_pi_apply c), hev]

private theorem s2_canon_isIndepPlanarBMs :
    IsIndepPlanarBMs s2_canonW s2_canonW' s2_canonP := by
  have := s2_q1
  exact ⟨s2_cm 0, s2_cm 1, s2_cm 2, s2_cm 3,
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 4 => s2_Q)
      (X := fun _ (ξ : ℕ → ℝ) t => s2_b t ξ)
      fun _ => (measurable_pi_lambda _ s2_mb).aemeasurable).congr
      fun c => .of_forall fun _ => funext fun _ => by fin_cases c <;> rfl⟩

private theorem s2_canon_zero (ω : CanonOmega) :
    s2_canonW 0 ω = (0, 0) ∧ s2_canonW' 0 ω = (0, 0) :=
  ⟨Prod.ext (s2_b0 _) (s2_b0 _), Prod.ext (s2_b0 _) (s2_b0 _)⟩

open MeasureTheory ProbabilityTheory Filter Finset in
private theorem s2_canon_smallBall_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < s2_canonP {ω : CanonOmega | ∀ s ∈ Set.Icc (0 : ℝ) 1,
      euclidDist (s2_canonW s ω) (0, 0) < δ ∧ euclidDist (s2_canonW' s ω) (0, 0) < δ} := by
  have := s2_q1
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have ht0 : Tendsto (fun n : ℕ => 24 * (7 / 8 : ℝ) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (7 / 8 : ℝ))
      (by positivity) (by norm_num)).const_mul 24
  obtain ⟨m, hm0, hm1⟩ :=
    (((tendsto_order.1 ht0).2 _ (half_pos hr)).and (eventually_ge_atTop 1)).exists
  let N := 2 ^ m
  let ε : ℝ := r / (2 * 2 ^ m)
  let B i := Set.Icc (-((Nat.log 2 i : ℝ) + 2)) ((Nat.log 2 i : ℝ) + 2)
  let C i := if i < N then Set.Ioo (-ε) ε else B i
  let B' i := if i < N then Set.univ else B i
  have hmC i : MeasurableSet (C i) := by
    dsimp [C]; split_ifs; exacts [measurableSet_Ioo, measurableSet_Icc]
  have hmB' i : MeasurableSet (B' i) := by
    dsimp [B']; split_ifs; exacts [.univ, measurableSet_Icc]
  have hA ξ (hξ : ξ ∈ Set.univ.pi C) s : |s2_b s ξ| < r := by
    have htm l (hl : l ≥ m) j (hj : j < 2 ^ l) : |ξ (2 ^ l + j)| ≤ (l : ℝ) + 2 := by
      have hge : ¬2 ^ l + j < N := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hl; dsimp [N]; omega
      have hb := hξ (2 ^ l + j) trivial; simp only [C, hge, ↓reduceIte, B, s2_lg l j hj] at hb
      exact abs_le.2 hb
    have hg : HasSum (fun k : ℕ => 3 * (7 / 8 : ℝ) ^ m * (7 / 8) ^ k) (24 * (7 / 8) ^ m) := by
      simpa [show 3 * (7 / 8 : ℝ) ^ m * (1 - 7 / 8)⁻¹ = 24 * (7 / 8) ^ m by ring] using
        (hasSum_geometric_of_lt_one (r := 7 / 8) (by positivity) (by norm_num)).mul_left
          (3 * (7 / 8 : ℝ) ^ m)
    have hle k : ‖s2_lv (k + m) s ξ‖ ≤ 3 * (7 / 8 : ℝ) ^ m * (7 / 8) ^ k :=
      (Real.norm_eq_abs _).trans_le ((s2_lt (htm _ (Nat.le_add_left m k))).trans_eq
        (by rw [pow_add]; ring))
    have htb : |s2_b s ξ - s2_p m s ξ| ≤ 24 * (7 / 8 : ℝ) ^ m := by
      rw [s2_bs ⟨m, htm⟩ m s, add_sub_cancel_left, ← Real.norm_eq_abs]
      have hs : Summable _ := .of_nonneg_of_le (fun _ => norm_nonneg _) hle hg.summable
      exact (norm_tsum_le_tsum_norm hs).trans
        ((Summable.tsum_le_tsum hle hs hg.summable).trans_eq hg.tsum_eq)
    have hps : |s2_p m s ξ| < r / 2 := by
      rw [s2_pr]
      refine (abs_sum_le_sum_abs _ _).trans_lt ((sum_lt_sum_of_nonempty
        (nonempty_range_iff.2 (by positivity)) (g := fun _ => ε) fun i hi => ?_).trans_eq (by
          rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          dsimp [ε]; field_simp))
      have h1 : |s2_sc i s| ≤ 1 := by
        unfold s2_sc s2_ic; split_ifs
        · rw [abs_of_nonneg (s2_ob _ _ _ _).1]; simpa using (s2_ob 0 s 0 0).2
        · exact s2_t1 _ _ s
      have hx := hξ i trivial; simp only [C, N, mem_range.1 hi, ↓reduceIte] at hx
      rw [abs_mul]; nlinarith [abs_lt.2 hx, abs_nonneg (ξ i)]
    have htr := abs_add_le (s2_p m s ξ) (s2_b s ξ - s2_p m s ξ)
    rw [add_sub_cancel] at htr; linarith
  have hd x y (hx : |x| < r) (hy : |y| < r) : euclidDist (x, y) (0, 0) < δ := by
    have := sq_lt_sq.2 ((abs_of_pos hr).symm ▸ hx); have := sq_lt_sq.2 ((abs_of_pos hr).symm ▸ hy)
    rw [euclidDist, sub_zero, sub_zero, ← Real.sqrt_sq hδ.le]
    exact Real.sqrt_lt_sqrt (by positivity) (by dsimp [r] at *; nlinarith)
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.univ.pi fun _ => Set.univ.pi C) fun ω h s _ =>
    ⟨hd _ _ (hA _ (h 0 trivial) s) (hA _ (h 1 trivial) s),
      hd _ _ (hA _ (h 2 trivial) s) (hA _ (h 3 trivial) s)⟩)
  rw [show s2_canonP _ = _ from Measure.pi_pi (fun _ : Fin 4 => s2_Q) _, prod_const]
  refine ENNReal.pow_pos ?_ _
  let μ := gaussianReal 0 1
  have hSp : 0 < μ (Set.Ioo (-ε) ε) := by
    have : 0 < ε := by positivity
    rw [gaussianReal_apply 0 one_ne_zero, lintegral_pos_iff_support (measurable_gaussianPDF 0 1),
      support_gaussianPDF one_ne_zero, Measure.restrict_apply .univ, Set.univ_inter,
      Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
  have hT : s2_Q (Set.univ.pi B') ≠ 0 := fun h0 => by
    have hb : s2_Q (Set.univ.pi B')ᶜ ≤ 2⁻¹ := (measure_mono fun ξ hξ => by
      by_contra hn; refine hξ fun i _ => ?_; dsimp [B']; split_ifs with hi; · trivial
      refine abs_le.1 (le_of_not_gt fun hg => ?_)
      have h1 := Nat.pow_log_le_self 2 (show i ≠ 0 from fun e => hi (by simp [e, N]))
      have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) i
      exact hn ⟨_, le_of_not_gt fun h => hi (h2.trans_le (Nat.pow_le_pow_right (by norm_num) h)),
        i - 2 ^ Nat.log 2 i, by rw [pow_succ, Nat.mul_two] at h2; omega,
        by rwa [Nat.add_sub_of_le h1]⟩).trans ((s2_tb m).trans
        ((pow_le_pow_right_of_le_one' (by norm_num) hm1).trans_eq (pow_one _)))
    have hp := prob_add_prob_compl (μ := s2_Q) (.univ_pi hmB')
    rw [h0, zero_add] at hp; exact absurd (hp ▸ hb) (by norm_num)
  have hi : (⋂ K, (range (N + K) : Set ℕ).pi C) = Set.univ.pi C := Set.ext fun _ =>
    ⟨fun h i _ => Set.mem_iInter.1 h (i + 1) i
      (mem_coe.2 (mem_range.2 (Nat.lt_add_left N (Nat.lt_succ_self i)))),
      fun h => Set.mem_iInter.2 fun _ i _ => h i trivial⟩
  refine (pos_iff_ne_zero.2 (mul_ne_zero (ENNReal.pow_pos hSp N).ne' hT)).trans_le
    (ge_of_tendsto' (hi ▸ tendsto_measure_iInter_atTop
      (fun _ => (MeasurableSet.pi (countable_toSet _) fun i _ => hmC i).nullMeasurableSet)
      (fun _ _ h _ hx i hi => hx i (mem_coe.2 (mem_range.2
        ((mem_range.1 (mem_coe.1 hi)).trans_le (Nat.add_le_add_left h N)))))
      ⟨0, measure_ne_top _ _⟩) fun K => ?_)
  change _ ≤ s2_Q ((range (N + K) : Set ℕ).pi C)
  rw [show s2_Q _ = _ from Measure.infinitePi_pi _ fun i _ => hmC i,
    prod_range_add, prod_congr rfl fun _ h => show _ = μ (Set.Ioo (-ε) ε) by
      simp [C, mem_range.1 h, μ], prod_const,
    card_range]
  refine mul_le_mul_right ((measure_mono (s := Set.univ.pi B')
    (t := (range (N + K) : Set ℕ).pi B') fun _ h i _ => h i trivial).trans_eq ?_) _
  rw [show s2_Q _ = _ from Measure.infinitePi_pi _ fun i _ => hmB' i, prod_range_add,
    prod_eq_one fun i hi => by simp [B', mem_range.1 hi], one_mul]
  exact prod_congr rfl fun _ _ => by simp [B', C]

open MeasureTheory ProbabilityTheory Finset in
private theorem s2_lp {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) {X : ι → Ω → ENNReal}
    (hX : iIndepFun X P) (hm : ∀ i, Measurable (X i)) :
    ∫⁻ ω, ∏ i ∈ s, X i ω ∂P = ∏ i ∈ s, ∫⁻ ω, X i ω ∂P := by
  refine cons_induction (by simp) (fun a s has ih => ?_) s
  have hfn : (∏ j ∈ s, X j) = fun ω => ∏ i ∈ s, X i ω := funext fun _ => prod_apply _ _ _
  have hi : IndepFun (X a) (fun ω => ∏ i ∈ s, X i ω) P :=
    hfn ▸ (hX.indepFun_finsetProd_of_notMem hm has).symm
  have hms : Measurable (fun ω => ∏ i ∈ s, X i ω) := measurable_prod s fun i _ => hm i
  have := Measure.isProbabilityMeasure_map (μ := P) (hm a).aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := P) hms.aemeasurable
  simp_rw [prod_cons]
  rw [← ih, ← lintegral_map (f := fun p : ENNReal × ENNReal => p.1 * p.2)
      (measurable_fst.mul measurable_snd) ((hm a).prodMk hms),
    hi.map_prod_eq_prod_map_map (hm a).aemeasurable hms.aemeasurable,
    lintegral_prod_mul (f := fun x => x) (g := fun x => x) aemeasurable_id aemeasurable_id,
    lintegral_map (f := fun x => x) measurable_id (hm a),
    lintegral_map (f := fun x => x) measurable_id hms]

open MeasureTheory ProbabilityTheory Finset in
private theorem s2_canon_cm_shift (m : ℕ) (g g' : ℝ → ℝ × ℝ)
    (hg0 : g 0 = (0, 0)) (hg'0 : g' 0 = (0, 0)) :
    ∃ (T : CanonOmega → CanonOmega) (G : CanonOmega → ℝ) (E : ℝ),
      0 ≤ E ∧
      E = (2 : ℝ) ^ m * ∑ j ∈ Finset.range (2 ^ m),
        (((g (((j : ℝ) + 1) / (2 : ℝ) ^ m)).1 - (g ((j : ℝ) / (2 : ℝ) ^ m)).1) ^ 2 +
          ((g (((j : ℝ) + 1) / (2 : ℝ) ^ m)).2 - (g ((j : ℝ) / (2 : ℝ) ^ m)).2) ^ 2 +
          ((g' (((j : ℝ) + 1) / (2 : ℝ) ^ m)).1 - (g' ((j : ℝ) / (2 : ℝ) ^ m)).1) ^ 2 +
          ((g' (((j : ℝ) + 1) / (2 : ℝ) ^ m)).2 - (g' ((j : ℝ) / (2 : ℝ) ^ m)).2) ^ 2) ∧
      Measurable T ∧
      MeasureTheory.MemLp G 2 s2_canonP ∧
      (∀ᵐ ω ∂s2_canonP, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        s2_canonW t (T ω) =
          ((s2_canonW t ω).1 + (s2_dyadicPL m g t).1,
            (s2_canonW t ω).2 + (s2_dyadicPL m g t).2) ∧
        s2_canonW' t (T ω) =
          ((s2_canonW' t ω).1 + (s2_dyadicPL m g' t).1,
            (s2_canonW' t ω).2 + (s2_dyadicPL m g' t).2)) ∧
      (∫ ω, (G ω) ^ 2 ∂s2_canonP = E) ∧
      (∀ F : CanonOmega → ENNReal, Measurable F →
        ∫⁻ ω, F ω ∂s2_canonP =
          ∫⁻ ω, F (T ω) * ENNReal.ofReal (Real.exp (-G ω - E / 2)) ∂s2_canonP) ∧
      MeasureTheory.Measure.AbsolutelyContinuous (s2_canonP.map T) s2_canonP := by
  have := s2_q1
  have : IsProbabilityMeasure s2_canonP := by unfold s2_canonP; infer_instance
  let fn : Fin 4 → ℝ → ℝ :=
    ![fun u => (g u).1, fun u => (g u).2, fun u => (g' u).1, fun u => (g' u).2]
  have hf0 k : fn k 0 = 0 := by fin_cases k <;> simp [fn, hg0, hg'0]
  let c k := s2_ic (s2_fd (fn k)) (fn k 1)
  let T (ω : CanonOmega) k i := if i < 2 ^ m then ω k i + c k i else ω k i
  let G1 k (ξ : ℕ → ℝ) := ∑ i ∈ range (2 ^ m), c k i * ξ i
  let G (ω : CanonOmega) := ∑ k, G1 k (ω k)
  let E := ∑ k, ∑ i ∈ range (2 ^ m), c k i ^ 2
  have hE0 : 0 ≤ E := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hmT : Measurable T := measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun i => by
    by_cases h : i < 2 ^ m <;> simp only [T, h, ↓reduceIte] <;> fun_prop
  have hm1 k : Measurable (G1 k) := measurable_sum _ fun _ _ => by fun_prop
  have hmG : Measurable G := measurable_sum _ fun k _ => (hm1 k).comp (measurable_pi_apply k)
  have hGl : s2_canonP.map G = gaussianReal 0 (Real.toNNReal E) :=
    s2_sg univ (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
      (iIndepFun_pi (μ := fun _ : Fin 4 => s2_Q) (X := G1) fun k => (hm1 k).aemeasurable)
      (fun k => (hm1 k).comp (measurable_pi_apply k)) fun k => by
        rw [show (fun ω : CanonOmega => G1 k (ω k)) = G1 k ∘ fun ω => ω k from rfl,
          ← Measure.map_map (hm1 k) (measurable_pi_apply k),
          show s2_canonP.map _ = s2_Q from
            (measurePreserving_eval (fun _ : Fin 4 => s2_Q) k).map_eq, s2_pg]
  have hid : MemLp id 2 (s2_canonP.map G) := hGl ▸ memLp_id_gaussianReal' 2 (by simp)
  have hae k : ∀ᵐ ω ∂s2_canonP, ω k ∈ s2_gd :=
    (measurePreserving_eval (fun _ : Fin 4 => s2_Q) k).quasiMeasurePreserving.ae s2_ag
  have hsh (F : CanonOmega → ENNReal) (hF : Measurable F) : ∫⁻ ω, F ω ∂s2_canonP =
      ∫⁻ ω, F (T ω) * ENNReal.ofReal (Real.exp (-G ω - E / 2)) ∂s2_canonP := by
    let N := 2 ^ m
    let μ := gaussianReal 0 1
    let P := Measure.infinitePi fun _ : Fin 4 × ℕ => μ
    let e := MeasurableEquiv.curry (Fin 4) ℕ ℝ
    let I : Finset (Fin 4 × ℕ) := univ ×ˢ range N
    let a (p : Fin 4 × ℕ) : ℝ := if p.2 < N then c p.1 p.2 else 0
    let w p (x : ℝ) := ENNReal.ofReal (Real.exp (-a p * x - a p ^ 2 / 2))
    let S (z : Fin 4 × ℕ → ℝ) p := z p + a p
    let W (z : Fin 4 × ℕ → ℝ) := ∏ p ∈ I, w p (z p)
    have hmw p : Measurable (w p) := by dsimp [w]; fun_prop
    have hmS : Measurable S := measurable_pi_lambda _ fun p => (measurable_pi_apply p).add_const _
    have hmW : Measurable W := measurable_prod _ fun p _ => (hmw p).comp (measurable_pi_apply p)
    have h1 p (g : ℝ → ENNReal) (hg : Measurable g) :
        ∫⁻ x, g x ∂μ = ∫⁻ x, g (x + a p) * w p x ∂μ := by
      rw [show μ = _ from gaussianReal_of_var_ne_zero 0 one_ne_zero,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hg,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
          (g := fun x => g (x + a p) * w p x)
        ((hg.comp (measurable_id.add_const _)).mul (hmw p))]
      simp only [Pi.mul_apply]; rw [← lintegral_add_right_eq_self _ (a p)]
      refine lintegral_congr fun x => ?_
      have hp : gaussianPDF 0 1 (x + a p) = gaussianPDF 0 1 x * w p x := by
        unfold gaussianPDF; dsimp only [w]
        rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
        congr 1; dsimp only [gaussianPDFReal]; rw [mul_assoc (_⁻¹), ← Real.exp_add]
        congr 2; simp only [NNReal.coe_one, mul_one, sub_zero]; ring
      rw [hp, mul_assoc, mul_comm (g _)]
    have heq : (P.withDensity W).map S = P := Measure.eq_infinitePi _ fun s t ht => by
      have hmp := (MeasurableSet.pi s.countable_toSet fun p _ => ht p).preimage hmS
      rw [Measure.map_apply hmS (.pi s.countable_toSet fun p _ => ht p),
        withDensity_apply _ hmp, ← lintegral_indicator hmp]
      let g p : ℝ → ENNReal :=
        if p ∈ s then (t p).indicator fun _ => (1 : ENNReal) else fun _ => 1
      let f p x := g p (x + a p) * w p x
      have hmg p : Measurable (g p) := by
        dsimp [g]; split_ifs; exacts [measurable_const.indicator (ht p), measurable_const]
      have hmf p : Measurable (f p) :=
        ((hmg p).comp (measurable_id.add_const _)).mul (hmw p)
      have hpt z : (S ⁻¹' (s : Set _).pi t).indicator W z = ∏ p ∈ s ∪ I, f p (z p) := by
        by_cases hm : z ∈ S ⁻¹' (s : Set _).pi t
        · rw [Set.indicator_of_mem hm, show W z = ∏ p ∈ s ∪ I, w p (z p) from
            prod_subset subset_union_right fun p _ hp => by
              have hN : ¬p.2 < N := by simpa [I] using hp
              simp [w, a, hN]]
          exact prod_congr rfl fun p _ => by
            dsimp [f, g]; split_ifs with hs
            exacts [by rw [Set.indicator_of_mem (hm p hs), one_mul], (one_mul _).symm]
        · rw [Set.indicator_of_notMem hm]
          have ⟨p, hp, hn⟩ : ∃ p ∈ s, z p + a p ∉ t p := by
            by_contra h; exact hm fun p hp => by by_contra hn; exact h ⟨p, hp, hn⟩
          exact (prod_eq_zero (mem_union_left _ hp)
            (by dsimp [f, g]; rw [if_pos hp, Set.indicator_of_notMem hn, zero_mul])).symm
      simp_rw [hpt]
      rw [s2_lp _ (iIndepFun_infinitePi hmf) fun p => (hmf p).comp (measurable_pi_apply p),
        prod_congr rfl fun p (_ : p ∈ s ∪ I) =>
          show ∫⁻ z, f p (z p) ∂P = if p ∈ s then μ (t p) else 1 by
          rw [← lintegral_map (hmf p) (measurable_pi_apply p), Measure.infinitePi_map_eval,
            ← h1 p _ (hmg p)]
          dsimp [g]; split_ifs; exacts [by simp [ht p], by simp [μ]],
        ← prod_filter, filter_mem_eq_inter, inter_eq_right.2 subset_union_left]
    have hc : P.map e = s2_canonP := by
      rw [Measure.infinitePi_map_curry (fun _ _ => μ), Measure.infinitePi_eq_pi]; rfl
    have hT ω : T ω = e (S (e.symm ω)) := funext fun k => funext fun i => by
      dsimp [T, N]; change _ = ω k i + if i < 2 ^ m then c k i else 0; split_ifs <;> simp
    have hW ω : ENNReal.ofReal (Real.exp (-G ω - E / 2)) = W (e.symm ω) := by
      symm; dsimp only [W, w]
      rw [prod_congr rfl fun p hp => show .ofReal (Real.exp (-a p * _ - a p ^ 2 / 2)) =
          ENNReal.ofReal (Real.exp (-c p.1 p.2 * ω p.1 p.2 - c p.1 p.2 ^ 2 / 2)) by
          rw [show a p = c p.1 p.2 from if_pos (mem_range.1 (mem_product.1 hp).2)]; rfl,
        ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
      congr 2; dsimp only [I, G, G1, E, N]; rw [sum_sub_distrib, ← sum_div, sum_product,
        sum_product]; simp only [neg_mul, sum_neg_distrib]
    have hFe : Measurable (F ∘ e) := hF.comp e.measurable
    simp_rw [hT, hW]
    rw [← hc, lintegral_map hF e.measurable,
      lintegral_map (f := fun ω => F (e (S (e.symm ω))) * W (e.symm ω))
        ((hFe.comp (hmS.comp e.symm.measurable)).mul (hmW.comp e.symm.measurable)) e.measurable]
    conv_lhs => rw [← heq]
    rw [lintegral_map (f := fun z => F (e z)) hFe hmS, lintegral_withDensity_eq_lintegral_mul _ hmW
      (g := fun z => F (e (S z))) (hFe.comp hmS)]
    exact lintegral_congr fun z => by simp only [Pi.mul_apply, e.symm_apply_apply, mul_comm]
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := Real.toNNReal E)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simp only [integral_id_gaussianReal, sub_zero, Real.coe_toNNReal E hE0] at hv
  refine ⟨T, G, E, hE0, ?_, hmT,
    (memLp_map_measure_iff hid.aestronglyMeasurable hmG.aemeasurable).1 hid, ?_,
    (integral_map hmG.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm.trans
      (hGl.symm ▸ hv), hsh, Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_⟩
  · have hcs k : ∑ i ∈ range (2 ^ m), c k i ^ 2 =
        (2 : ℝ) ^ m * ∑ j ∈ range (2 ^ m), s2_fd (fn k) m j ^ 2 := by
      simp_rw [sq]; exact s2_ib (by simp [s2_fd, s2_d, hf0 k])
        (by simp [s2_fd, s2_d, hf0 k]) (s2_fp _) (s2_fp _) m
    dsimp [E]; simp_rw [hcs, s2_fd, s2_ns, s2_d, Fin.sum_univ_four, ← mul_add, ← sum_add_distrib]
    rfl
  · filter_upwards [hae 0, hae 1, hae 2, hae 3] with _ h0 h1 h2 h3 t _
    exact ⟨Prod.ext (s2_bh m _ (hf0 0) h0 t) (s2_bh m _ (hf0 1) h1 t),
      Prod.ext (s2_bh m _ (hf0 2) h2 t) (s2_bh m _ (hf0 3) h3 t)⟩
  · have h0 := (hsh (A.indicator fun _ => 1)
      (measurable_const.indicator hA)).symm.trans
      (by rw [lintegral_indicator hA, setLIntegral_const, one_mul, hA0])
    have ha0 := (lintegral_eq_zero_iff (((measurable_const.indicator hA).comp hmT).mul
      (by fun_prop))).1 h0
    refine Measure.map_apply hmT hA ▸ measure_mono_null (t := {ω | ¬ω ∉ T ⁻¹' A}) (fun _ h n => n h)
      (ae_iff.1 (ha0.mono fun ω hω (hm : T ω ∈ A) =>
        (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (by
          simpa only [Pi.mul_apply, Pi.zero_apply, Function.comp_apply, Set.indicator_of_mem hm,
            one_mul] using hω)))

section
open MeasureTheory Measure ProbabilityTheory Filter Set Real ENNReal Function Finset Metric MemLp
open Prod
open scoped Topology
private def s3_n:=@uncurry
private def s3_f:=@Measurable
private def s3_c:Set ℝ:=Icc 0 1
private def s3_W:Set ℝ:=Ioo 0 1
private noncomputable def s3_b:=ENNReal.ofReal
private noncomputable def s3_w x:=s3_b (√x)⁻¹
private noncomputable def s3_v:=volume.restrict s3_c
private noncomputable def s3_h:=volume.restrict (s3_c×ˢs3_c)
private noncomputable def s3_I s:=max 0 (min (1:ℝ) s)
private noncomputable def s3_a n (j : ℕ) :=(j:ℝ)/2^n
private noncomputable def s3_q n (x : ℝ) :=⌊x*2^n⌋₊
private noncomputable def s3_M n m:=max 1 (√(s3_a n m))⁻¹
private noncomputable def s3_i (v : ℝ) :=gaussianReal 0 v.toNNReal
private noncomputable def s3_e e x:=exp (-(x^2/(2*e)))
private noncomputable def s3_x:=planarHeatKernel
private noncomputable def s3_l:=logPlusInv
private noncomputable def s3_r b:=bif b then logInv else s3_l
private theorem s3_g:∀{A l}{p:A->Prop},(∀x,p x)->∀ᶠ x in l,p x:=Eventually.of_forall
private theorem s3_B {a b}:a≤b->s3_b a≤s3_b b:=ofReal_le_ofReal
private theorem s3_u {a b c : ℝ}:b≤c->0≤a->a*b≤a*c:=mul_le_mul_of_nonneg_left
private theorem s3_X {n} (f : ℕ → ℝ):∑i:Fin n,f i=∑i∈range n,f i:=Fin.sum_univ_eq_sum_range ..
private theorem s3_z {n}:(0:ℝ)<2^n:=by norm_num
private theorem s3_R {a b : ℝ}:MeasurableSet (Icc a b):=measurableSet_Icc
private theorem s3_Z:s3_f s3_w:=(by fun_prop:Measurable fun x:ℝ=>(√x)⁻¹).ennreal_ofReal
private theorem s3_C:(∀k:ℕ,(0:ℝ)<2⁻¹^k)∧Tendsto ((2⁻¹:ℝ)^·) atTop (𝓝[>]0):=
 let p(k:ℕ):(0:ℝ)<2⁻¹^k:=by norm_num
 ⟨p,tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),s3_g
  p⟩⟩
private theorem s3_H s:s3_I s∈s3_c∧(s∈s3_c->s3_I s=s):=⟨⟨le_max_left ..,max_le zero_le_one (
 min_le_left ..)⟩,fun h=>by simp[s3_I,h.1,h.2]⟩
private theorem s3_N {n j}:j≤2^n->s3_a n j∈s3_c:=fun h=>⟨
 by unfold s3_a;positivity,(div_le_one s3_z).2 (by exact_mod_cast h)⟩
private theorem s3_ah {n j k}:j+k≠0->s3_a n j+s3_a n k=s3_a n (j+k)∧0<s3_a n j+s3_a n k:=fun
 h=>have e:s3_a n j+s3_a n k=s3_a n (j+k):=by simp[s3_a,add_div]
 ⟨e,e▸div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero h)) s3_z⟩
private theorem s3_aF {s t}:s∈s3_c->t∈s3_c->0<s+t->1≤2*(√(s+t))⁻¹:=fun a b p=>(le_mul_inv_iff₀ (
 sqrt_pos.2 p)).2 (by simpa using sqrt_le_iff.2 ⟨zero_le_two,by linarith[a.2,b.2]⟩)
private theorem s3_ae (a : ℝ):∀ᵐs∂volume.restrict (Icc 0 a),s∈Ioo 0 a:=(restrict_congr_set
 Ioo_ae_eq_Icc:_=volume.restrict (Icc 0 a))▸ae_restrict_mem measurableSet_Ioo
private theorem s3_ab {z w} (h : z ≠ w):0<euclidDist z w:=sqrt_pos.2 (not_le.1 fun e=>h (Prod.ext (
 by nlinarith[sq_nonneg (z.2-w.2)]) (by nlinarith[sq_nonneg (z.1-w.1)])))
section
variable {A B : Type*} [MeasurableSpace A] {u : Measure A}
private noncomputable def s3_d:=fun(u:Measure A)(f:A->ℝ)=>∫x,f x^2∂u
private def s3_Q:=fun(u:Measure A)(l:Filter B)(f:B->A->ℝ) g=>
 MemLp g 2 u∧Tendsto (fun i=>s3_d u (f i-g)) l (𝓝 0)
private theorem s3_J:∀{f:A->ℝ},Measurable f->AEStronglyMeasurable f u:=
 Measurable.aestronglyMeasurable
private theorem s3_j:∀{f g:A->ℝ},f=ᵐ[u]g->u[f]=u[g]:=integral_congr_ae
private theorem s3_F r (f : A → ℝ):∫x,r*f x∂u=r*u[f]:=integral_const_mul ..
private theorem s3_m:∀{f:A->ℝ},MemLp f 2 u->Integrable (f ·^2) u:=integrable_sq
private theorem s3_0 [MeasurableSpace B]:∀{v:Measure B}{p:A->Prop}{q:B->Prop},(∀ᵐx∂u,p x)->(∀ᵐy∂v,q
 y)->∀ᵐz∂u.prod v,p z.1∧q z.2:=fun a b=>(quasiMeasurePreserving_fst.ae a).and (
  quasiMeasurePreserving_snd.ae b)
private theorem s3_ag {f}:Integrable f u->(∀x,0≤ f x)->s3_b u[f]=∫⁻x,s3_b (f x)∂u:=fun i
  h=>ofReal_integral_eq_lintegral_ofReal i (s3_g h)
private theorem s3_P [IsFiniteMeasure u]:∀{f:A->ℝ}{M:ℝ},Measurable f->(∀x,f x∈Icc 0 M)->Integrable f
 u:=fun{_ M} m h=>.of_mem_Icc 0 M m.aemeasurable (s3_g h)
private theorem s3_L {f : A → ℝ} (h : MemLp f 2 u):‖h.toLp f‖^2=s3_d u f∧‖h.toLp f‖=√(s3_d u f):=
 have e:=(real_inner_self_eq_norm_sq _).symm.trans ((L2.inner_def ..).trans (s3_j (h.coeFn_toLp.mono
  fun _ q=>by simp[q,sq])));⟨e,(sqrt_sq (norm_nonneg _)).symm.trans (congrArg sqrt e)⟩
private theorem s3_am [IsFiniteMeasure u]:∀{f g:A->ℝ},f ⟂ᵢ[u] g->s3_f f->s3_f g->u[f*g]=u[f]*u[g]∧(
 Integrable f u->Integrable g u->Integrable (f*g) u):=fun i a b=>have c:=a.aemeasurable;have d:=
  b.aemeasurable;have j{v}:=aestronglyMeasurable_id (α:=ℝ) (μ:=v)
  have p:=i.map_prod_eq_prod_map_map c d;have m:=s3_J measurable_mul;⟨by
   simpa[<-integral_prod_mul,<-p,integral_map (c.prodMk d) m]using congrArg₂ (·*·) (integral_map c
    j) (integral_map d j),
   fun x y=>(integrable_map_measure m (c.prodMk d)).1 (p▸((integrable_map_measure j c).2 x).mul_prod
    ((integrable_map_measure j d).2 y))⟩
private theorem s3_ar [IsProbabilityMeasure u] {f : A → ℝ} {C}:0≤C->s3_f f->∫⁻x,s3_b (f x^4)∂u≤s3_b
 C->eLpNorm f 4 u≤s3_b (C^(1/4:ℝ))∧MemLp f 2 u∧s3_d u f≤√C:=fun c m l=>by
 have e:eLpNorm f 4 u≤s3_b (C^(1/4:ℝ)):=by
  rw[eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ofNat_ne_top,s3_b,<-ofReal_rpow_of_nonneg
   c (by norm_num)]
  simpa[s3_b]using ENNReal.rpow_le_rpow (l.trans_eq' (lintegral_congr fun x=>by
   simp[<-enorm_pow,enorm_eq_ofReal (by positivity:0≤ f x^4),s3_b])) (by norm_num)
 have b:=(eLpNorm_le_eLpNorm_of_exponent_le (p:=2) (by norm_num) (s3_J m)).trans e
 have h:MemLp f 2 u:=⟨s3_J m,b.trans_lt ofReal_lt_top⟩;exact⟨e,h,(s3_L h).1▸(pow_le_pow_left₀ (
  norm_nonneg _) (Lp.norm_toLp f h▸toReal_le_of_le_ofReal (by positivity) b) 2).trans_eq (
  by rw[<-Real.rpow_natCast,<-rpow_mul c,sqrt_eq_rpow];norm_num)⟩
private theorem s3_aE {f g}:MemLp f 2 u->MemLp g 2 u->s3_d u (f+g)=s3_d u f+s3_d u g+2*∫x,f x*g
 x∂u:=fun a b=>by
 simpa[s3_d,add_sq',mul_assoc,integral_add (s3_m a) (s3_m b),s3_F]using integral_add ((s3_m a).add (
  s3_m b)) ((a.integrable_mul b).const_mul 2)
private theorem s3_O {l : Filter B} {f g} (m : ∀ i, MemLp (f i) 2 u) (q : MemLp g 2 u):s3_Q u l f g↔
 Tendsto (fun i=>(m i).toLp (f i)) l (𝓝 (q.toLp g)):=((and_iff_right q).trans ⟨fun h=>(sqrt_zero▸
  h.sqrt).congr fun i=>by rw[<-(m i).toLp_sub q,(s3_L _).2],
   fun h=>(by simpa using h.pow 2:Tendsto _ l _).congr fun i=>by
    rw[<-(m i).toLp_sub q,(s3_L _).1]⟩).trans
  tendsto_iff_norm_sub_tendsto_zero.symm
private theorem s3_U [IsProbabilityMeasure u] {l : Filter B} [l.NeBot] {f g}:(∀i,MemLp (f i) 2 u)->
 s3_Q u l f g->(∀k,s3_Q u l f k->g=ᵐ[u]k)∧TendstoInMeasure u f l g∧Tendsto (fun i=>u[f i]) l (𝓝 u[
 g])∧Tendsto (fun i=>s3_d u (f i)) l (𝓝 (s3_d u g)):=fun m h=>have p:=(s3_O m h.1).1 h
 have w{k}(q:MemLp k 2 u):_=u[k]:=(L2.inner_def (Lp.const 2 u (1:ℝ)) (q.toLp k)).trans (s3_j (
  q.coeFn_toLp.mono fun _ b=>by simp[b]));⟨fun _ q=>(h.1.toLp_eq_toLp_iff q.1).1 (
  tendsto_nhds_unique p ((s3_O m q.1).1 q)),(tendstoInMeasure_of_tendsto_Lp p).congr (fun i=>(m
  i).coeFn_toLp) h.1.coeFn_toLp,w h.1▸(((continuous_const.inner continuous_id).tendsto _).comp
  p).congr fun i=>w (m i),(s3_L h.1).1▸(p.norm.pow 2).congr fun i=>(s3_L (m i)).1⟩
end
private theorem s3_y:IsProbabilityMeasure s3_v∧IsProbabilityMeasure s3_h ∧s3_h=s3_v.prod s3_v∧
 ∀ᵐp∂s3_h,p.1∈s3_W∧p.2∈s3_W:=have v:IsProbabilityMeasure s3_v:=⟨by simp[s3_v,s3_c]⟩
  have e:s3_h=s3_v.prod s3_v:=(by rw[s3_h,s3_v,volume_eq_prod,prod_restrict]);⟨v,e▸inferInstance,e,
   e▸s3_0 (s3_ae 1) (s3_ae 1)⟩
private theorem s3_an {a} (h : 0 ≤ a):∫⁻x in Icc 0 a,s3_w x=s3_b (2*√a):=by
 rw[<-restrict_congr_set Ioc_ae_eq_Icc,setLIntegral_congr_fun measurableSet_Ioc fun x m=>
  show s3_w x=s3_b (x^(-2⁻¹:ℝ))by rw[s3_w,sqrt_eq_rpow,<-rpow_neg m.1.le];norm_num,s3_b,<-
  ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1 ((
   ae_restrict_mem measurableSet_Ioc).mono fun _ m=>rpow_nonneg m.1.le _),
  <-intervalIntegral.integral_of_le h,integral_rpow (.inl (by norm_num))];exact congrArg s3_b (
  by rw[sqrt_eq_rpow];norm_num;ring)
private theorem s3_2:s3_f (s3_c.indicator s3_w) ∧∀x,∫⁻u,s3_c.indicator s3_w |u+x|≤s3_b 4:=
 let g:=s3_c.indicator s3_w;have m:s3_f g:=s3_Z.indicator s3_R;⟨m,fun x=>(
  lintegral_add_right_eq_self (g |·|) x).trans_le ((lintegral_mono fun u=>show g |u|≤g u+g (-u)by
   cases le_total 0 u<;>simp[abs_of_nonneg,abs_of_nonpos, *]).trans_eq (by
   rw[lintegral_add_left m,lintegral_neg_eq_self g];dsimp[g,s3_c]
   rw[lintegral_indicator s3_R,s3_an zero_le_one];norm_num[s3_b,<-ofReal_add]))⟩
private theorem s3_az e z w:s3_x e z w=(2*π*e)⁻¹*(s3_e e (z.1-w.1)*s3_e e (z.2-w.2)):=by
 simp only[s3_x,planarHeatKernel,s3_e,<-exp_add];congr 2;ring
private theorem s3_T e:Continuous (s3_n (s3_x e)) ∧∀(_:0<e)(z w),s3_x e z w∈Icc 0 (2*π*e)⁻¹:=⟨
 by unfold s3_n uncurry s3_x planarHeatKernel;fun_prop,fun _ _ _=>
  ⟨by
   unfold s3_x planarHeatKernel;positivity,mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2
    (neg_nonpos.2 (by positivity)))⟩⟩
private theorem s3_Y:(∀b,s3_f (s3_n (s3_r b))) ∧(∀{e},0<e->Continuous (s3_n (regLogPlusInv e))) ∧∀b
 {z w},z≠w->ContinuousAt (s3_n (s3_r b)) (z,w):=
  have d:Continuous (s3_n euclidDist):=by unfold s3_n uncurry euclidDist;fun_prop
  have l{z w}(h:z≠w):=(d.continuousAt.log (a:=(z,w)) (s3_ab h).ne').neg;⟨fun
   b=>by have m:=d.measurable.log.neg;cases b;exacts[measurable_const.max m,m],
   fun _=>continuous_const.max (Continuous.log (by fun_prop) fun _=>by positivity).neg,fun b _ _
   h=>by cases b;exacts[continuousAt_const.max (l h),l h]⟩
private theorem s3_8 {s}:s∈Ico (0:ℝ) 1->(∀n,s3_q n s<2^n)∧Tendsto (fun n=>s3_a n (s3_q n s)) atTop (
 𝓝 s):=fun h=>have:=h.1;⟨fun n=>(Nat.floor_lt (by positivity)).2 (by
  simpa using mul_lt_mul_of_pos_right h.2 (@s3_z n)),tendsto_of_tendsto_of_tendsto_of_le_of_le (by
   simpa using(s3_C.2.mono_right nhdsWithin_le_nhds).const_sub s) tendsto_const_nhds (fun n=>by
    rw[s3_a,s3_q,le_div_iff₀ s3_z];field_simp;linarith[Nat.lt_floor_add_one (s*2^n)])
   fun n=>(div_le_iff₀ s3_z).2 (Nat.floor_le (by positivity))⟩
private theorem s3_au n (g : ℕ → ℕ → ℝ) :
 let F p:=g (s3_q n p.1) (s3_q n p.2);Integrable F s3_h ∧s3_h[F]=(2^n)⁻¹^2*∑j∈range (2^n),∑k∈range (
 2^n),g j k:=by
 intro F;have:=s3_y.1;have:=s3_y.2.1;let B j:=Ico (s3_a n j) (s3_a n (j+1));let r:=range (2^n)
 let S:=r×ˢr;have c j:MeasurableSet (B j):=measurableSet_Ico;have d(u:ℕ×ℕ):=(c u.1).prod (c u.2)
 have m{x}(h:x∈s3_W) j:(x∈B j↔j=s3_q n x)∧s3_q n x<2^n:=⟨by
  simp[B,s3_a,s3_q,div_le_iff₀ s3_z,lt_div_iff₀ s3_z,<-Nat.floor_eq_iff (mul_nonneg h.1.le s3_z.le),
   eq_comm],(s3_8 ⟨h.1.le,h.2⟩).1 n⟩
 have e:(fun q=>∑u∈S,(B u.1×ˢB u.2).indicator (fun _=>g u.1 u.2) q)=ᵐ[s3_h]F:=s3_y.2.2.2.mono fun _⟨
  a,b⟩=>by simp[F,S,r,indicator_apply,<-Prod.mk.injEq,(m a _).1,(m b _).1,(m a 0).2,(m b 0).2]
 have v{j}(h:j∈r):s3_v.real (B j)=(2^n)⁻¹:=(by
  have l:=mem_range.1 h;rw[s3_v,measureReal_restrict_apply (c j),inter_eq_self_of_subset_left (t:=
   s3_c) fun _ q=>⟨(s3_N l.le).1.trans q.1,q.2.le.trans (s3_N l).2⟩];simp[B,s3_a,add_div])
 have f u(_:u∈S):=(integrable_const (μ:=s3_h) (g u.1 u.2)).indicator (d u);refine⟨(
  integrable_finsetSum S f).congr e,(s3_j e.symm).trans ?_⟩
 rw[integral_finsetSum S f,<-sum_product',mul_sum];exact sum_congr rfl fun u h=>by
  obtain⟨a,b⟩:=mem_product.1 h;rw[integral_indicator_const _ (d u),smul_eq_mul,s3_y.2.2.1,
   measureReal_prod_prod,v a,v b];ring
private theorem s3_aw n k:(2^n)⁻¹*∑j∈range (2^n),s3_M n (j+k)≤4:=by
 let r(m:ℕ):ℝ:=√m;have c:=sqrt_pos.2 (@s3_z n);have q m:=sq_sqrt (Nat.cast_nonneg m);have l{a b:ℕ}
 h:r a≤r b:=sqrt_le_sqrt (Nat.cast_le.2 h);refine(s3_u (sum_le_sum fun j _=>show _≤1+3*√(2^n)*(r (j+
  1)-r j)from ?_) (by positivity)).trans_eq (by
  rw[sum_add_distrib,<-mul_sum,sum_range_sub r];simp[r,mul_assoc,mul_self_sqrt s3_z.le];field_simp;
   norm_num)
 have d:=mul_nonneg c.le (sub_nonneg.2 (l j.le_succ));refine max_le (by linarith) ?_
 rw[s3_a,sqrt_div (by positivity),inv_div];by_cases z:j+k=0; · simp[z];linarith
 have:r (j+1)≤2*r (j+k):=sqrt_le_iff.2 ⟨by positivity,by rw[mul_pow,q];norm_cast;omega⟩
 have:1≤3*(r (j+1)-r j)*r (j+k):=(by
  nlinarith[l j.le_succ,l (j.le_add_right k),q (j+1),q j,Nat.cast_add_one (R:=ℝ) j])
 have p:0<r (j+k):=(by positivity);exact(div_le_iff₀ p).2 (by linarith[s3_u this c.le])
private theorem s3_ad {e f} (p : 0 < e) (q : 0 < f) (x y):s3_e e x*s3_e f y∈s3_c:=
 have o{a}(h:0<a) z:s3_e a z∈s3_c:=⟨(exp_pos _).le,exp_le_one_iff.2 (neg_nonpos.2 (by positivity))⟩
 unitInterval.mul_mem (o p x) (o q y)
private theorem s3_ac {v e}:0≤v->0<e->∀y,∫r,s3_e e (r+y)∂s3_i v=√(e/(e+v))*s3_e (e+v) y:=fun a b
 y=>by
 rcases a.eq_or_lt with rfl|a; · simp[s3_i,s3_e,b.ne']
 have:0<e+v:=(by positivity);let c:=(e+v)/(2*e*v);rw[s3_i,integral_gaussianReal_eq_integral_smul (
  by simp[a])];simp_rw[gaussianPDFReal_def,coe_toNNReal _ a.le,sub_zero,smul_eq_mul,mul_assoc,s3_F,
  s3_e,<-exp_add,fun r=>show-r^2/(2*v)+-((r+y)^2/(2*e))=-c*(r+v/(e+v)*y)^2+-(y^2/(2*(e+v)))
   by dsimp[c];field_simp;ring,
  exp_add,integral_mul_const,integral_add_right_eq_self fun r=>exp (-c*r^2),integral_gaussian];rw[<-
  mul_assoc,<-sqrt_inv,<-sqrt_mul (by positivity)];exact congrArg (·*_) (congrArg sqrt (by
   dsimp[c];field_simp))
private noncomputable def s3_E:=fun e f (q:(ℝ×ℝ)×ℝ×ℝ)=>
 ((2*π)^2*((q.1.1+q.1.2+e)*(q.2.1+q.2.2+f)-(min q.1.1 q.2.1+min q.1.2 q.2.2)^2))⁻¹
private noncomputable def s3_V:=fun{n}(c:Fin 4) l (d:Fin 4×Fin (2^n)->ℝ)=>
 ∑r∈range l,if h:r<2^n then d (c,⟨r,h⟩)else 0
private noncomputable def s3_t:=fun{n} b l (d:Fin 4×Fin (2^n)->ℝ)=>
 (s3_V (bif b then 2 else 0) l d,s3_V (bif b then 3 else 1) l d)
private noncomputable def s3_3:=fun(K:ℝ×ℝ->ℝ×ℝ->ℝ) n (d:Fin 4×Fin (2^n)->ℝ)=>
 ∑j,∑k,K (s3_t false j.1 d) (s3_t true k.1 d)*d (0,j)*d (2,k)
private def s3_aG:=Equiv.swap (0:Fin 4) 1*.swap 2 3
section
variable {O : Type*} [MeasurableSpace O] {P : Measure O} {W V : ℝ → O → ℝ × ℝ}
private def s3_k:=@IsIndepPlanarBMs O _
private def s3_aj:=@IsIntersectionLocalTime O _
private noncomputable def s3_s:=@dyadicDoubleSum O
private noncomputable def s3_5:=@approxIntersectionLocalTime O
private def s3_p (W V : ℝ → O → ℝ × ℝ) (c : Fin 4) (t : ℝ) (w : O):ℝ:=match c with
 | ⟨0,_⟩=>(W t w).1 | ⟨1,_⟩=>(W t w).2 | ⟨2,_⟩=>(V t w).1 | ⟨3,_⟩=>(V t w).2
private noncomputable def s3_D:=fun(W V:ℝ->O->ℝ×ℝ) n (w:O)(p:Fin 4×Fin (2^n))=>
 s3_p W V p.1 (s3_a n (p.2.1+1)) w-s3_p W V p.1 (s3_a n p.2.1) w
private def s3_4:=fun(S:∀n,(Fin 4×Fin (2^n)->ℝ)->ℝ) W V (P:Measure O) (g:ℕ->O->ℝ)=>
 ∀n,s3_f (S n)∧MemLp (g n) 2 P∧S n∘s3_D W V n=ᵐ[P]g n
private noncomputable def s3_o:=fun(W V:ℝ->O->ℝ×ℝ)(r:(ℝ×ℝ)×O)=>
 (W (s3_I r.1.1) r.2,V (s3_I r.1.2) r.2)
private def s3_aD K W V (P : Measure O) :=let d:=s3_s K W V;let f:=s3_n K∘s3_o W V;
 s3_4 (s3_3 K) W V P d∧MemLp f 2 (s3_h.prod P)∧(∃I,s3_Q P atTop d I) ∧∀I,s3_Q P atTop d I->P[I]=0∧
 s3_d P I=s3_d (s3_h.prod P) f
private theorem s3_G (h : s3_k W V P) (c : Fin 4):IsStdBrownian (s3_p W V c) P:=by
 fin_cases c;exacts[h.1,h.2.1,h.2.2.1,h.2.2.2.1]
private theorem s3_ak {Y} (h : IsStdBrownian Y P) {s} (a : s ∈ s3_c):P.map (Y s)=s3_i s:=(
 Measure.map_congr (h.2.2.2.1.mono fun _ z=>show Y s _-Y 0 _=_ by rw[z,sub_zero])).symm.trans (by
  simpa[s3_i]using h.2.2.2.2.1 0 s le_rfl a.1 a.2)
private theorem s3_ax {X : O → ℝ} {v}:0≤v->s3_f X->P.map X=s3_i v->MemLp X 2 P∧P[X]=0∧s3_d P X=v:=
 fun p m h=>have l:HasLaw X (s3_i v) P:=⟨m.aemeasurable,h⟩;have z:=l.integral_eq.trans (
  by simp[s3_i]);⟨(memLp_map_measure_iff aestronglyMeasurable_id l.1).1 (h.symm▸
  memLp_id_gaussianReal 2),z,(variance_of_integral_eq_zero l.1 z).symm.trans (l.variance_eq.trans (
  by simp[s3_i,p]))⟩
private theorem s3_9 (h : s3_k W V P) (j : Fin 2) {s t}:s∈s3_c->t∈s3_c->P.map (fun w=>s3_p W V (
 j.castAdd 2) s w-s3_p W V (j.natAdd 2) t w)=s3_i (s+t):=fun a b=>by
 have:=h.1.1;have c:=s3_G h;have o p q(e:p≠q):=gaussianReal_add_gaussianReal_of_indepFun
  (((h.2.2.2.2.indepFun e).comp (measurable_pi_apply s) (measurable_pi_apply t)).neg_right) (s3_ak (
  c p) a) ((Measure.map_map measurable_neg ((c q).2.1 t)).symm.trans (by
   simpa[s3_ak (c q) b,s3_i]using gaussianReal_map_neg (μ:=0)));fin_cases j<;>[
  have:=o 0 2 (by simp);have:=o 1 3 (by simp)]<;>simpa[s3_i,s3_p,Pi.add_def,Pi.neg_def,comp_def,
  sub_eq_add_neg,toNNReal_add a.1 b.1]using this
private theorem s3_aJ (h : s3_k W V P) {s t}:s∈s3_c->t∈s3_c->
 let f w:=((W s w).1-(V t w).1)^2+((W s w).2-(V t w).2)^2;Integrable f P∧P[f]=2*(s+t):=fun a
  b=>let z j:=s3_ax (add_nonneg a.1 b.1) (((s3_G h _).2.1 s).sub ((s3_G h _).2.1 t)) (s3_9 h j a b)
  let i j:=s3_m (z j).1;⟨(i 0).add (i 1),(integral_add (i 0) (i 1)).trans ((congrArg₂ _ (z 0).2.2 (z
   1).2.2).trans (two_mul _).symm)⟩
private theorem s3_aa (h : s3_k W V P) {s t}:s∈s3_c->t∈s3_c->0<s+t->∀x:ℝ,∀ᵐw∂P,(W s w).1-(V t w).1+
 x≠0∧(x=0->W s w≠V t w):=fun a b p
  x=>have:=nullSingletonClass_gaussianReal (μ:=0) (toNNReal_pos.2 p).ne'
  ((ae_map_iff ((h.1.2.1 s).sub (h.2.2.1.2.1 t)).aemeasurable (measurableSet_eq_fun (f:=(·+x)) (
   by fun_prop) measurable_const).compl).1 (by
    have e:P.map (fun w=>(W s w).1-(V t w).1)=_:=s3_9 h 0 a b;rw[Pi.sub_def,e];simp[s3_i,ae_iff,
     add_eq_zero_iff_eq_neg])).mono fun _ n=>⟨n,fun e r=>n (by simp[e,r])⟩
private def s3_A:=fun W V (j:Fin 2)(w:O)=>
 (fun r=>s3_p W V (j.castAdd 2) r w,fun r=>s3_p W V (j.natAdd 2) r w)
private theorem s3_aA (h : s3_k W V P):∀{f g:(ℝ->ℝ)×(ℝ->ℝ)->ℝ},s3_f f->s3_f g->∫w,f (s3_A W V 0 w)*g
 (s3_A W V 1 w)∂P=P[f∘s3_A W V 0]*P[g∘s3_A W V 1]:=fun a b=>have:=h.1.1;
  let k i:=measurable_pi_lambda _ (s3_G h i).2.1;(s3_am ((h.2.2.2.2.indepFun_prodMk_prodMk k 0 2 1 3
   (by simp) (by simp) (by simp) (by simp)).comp a b) (a.comp ((k 0).prodMk (k 2))) (b.comp ((k
   1).prodMk (k 3)))).1
private theorem s3_ay (h : s3_k W V P) {s t a} (c : s ∈ s3_c) (b : t ∈ s3_c) (e : 0 < a) (d) :
 let q:=s+t+a;∫w,s3_x a (W s w+d) (V t w)∂P=(2*π*q)⁻¹*(s3_e q d.1*s3_e q d.2):=by
 intro q;have p:0<q:=by linarith[c.1,b.1]
 let f y(z:(ℝ->ℝ)×(ℝ->ℝ)):=s3_e a (z.1 s-z.2 t+y);have o j y:P[f y∘s3_A W V j]=_:=(integral_map (((
  s3_G h _).2.1 s).sub ((s3_G h _).2.1 t)).aemeasurable (s3_J (by unfold s3_e;fun_prop))).symm.trans
  (s3_9 h j c b▸s3_ac (add_nonneg c.1 b.1) e y);have m y:Measurable (f y):=by unfold f s3_e;fun_prop
 rw[s3_j (s3_g fun w=>show _=(2*π*a)⁻¹*(f d.1 (s3_A W V 0 w)*f d.2 (s3_A W V 1 w))by
  simp[s3_az,f,s3_A,s3_p,add_sub_right_comm]),s3_F,s3_aA h (m _) (m _),o 0,o 1,mul_mul_mul_comm,
  add_comm a,mul_self_sqrt (div_nonneg e.le p.le),<-mul_assoc];exact congrArg (·*_) (by field_simp)
private theorem s3_af (d : s3_k W V P) (b) {s t B}:s∈s3_c->t∈s3_c->0<s+t->1≤B->∀x x',euclidDist x
 x'≤B->let c:=bif b then 1+log B else 1;let v:=(√(s+t))⁻¹;(∫⁻w,s3_b (s3_r b (W s w+x) (V t w+x')^
  4)∂P≤s3_b (2^17*c^4*v))∧MemLp (fun w=>s3_r b (W s w+x) (V t w+x')) 2 P∧s3_d P (fun w=>s3_r b (W s
   w+x) (V t w+x'))≤512*c^2*v:=fun j i m G x x' k=>by
 intro c v;have:=d.1.1;let a:=x-x';have N:=log_nonneg G;have T:=s3_aF j i m;have E:=(d.1.2.1
  s).prodMk (d.2.1.2.1 s);have F:=(d.2.2.1.2.1 t).prodMk (d.2.2.2.1.2.1 t)
 let Z w:=(W s w).1-(V t w).1;have p:s3_f Z:=E.fst.sub F.fst;let f u:=s3_c.indicator s3_w |u+a.1|;
 have o:s3_f f:=s3_2.1.comp (by fun_prop);have iu:∫⁻w,f (Z w)∂P≤s3_b (4*v):=by
  have X:P.map Z=_:=s3_9 d 0 j i
  rw[<-lintegral_map o p,X,s3_i,gaussianReal_of_var_ne_zero _ (toNNReal_pos.2 m).ne',
   lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF ..) o,mul_comm 4,s3_b,ofReal_mul
    (by positivity)]
  refine((lintegral_mono fun u=>mul_le_mul_left (s3_B ?_) _).trans_eq (lintegral_const_mul _
   o)).trans (mul_le_mul_right (s3_2.2 _) _)
  simp only[gaussianPDFReal_def,coe_toNNReal _ m.le,sub_zero,neg_div]
  exact(mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (neg_nonpos.2 (by
   positivity)))).trans (inv_anti₀ (sqrt_pos.2 m) (sqrt_le_sqrt (by nlinarith[two_le_pi])))
 let q(z w:ℝ×ℝ):=(z.1-w.1)^2+(z.2-w.2)^2;let Q z w:=2*q z w+3;have X {z w} (hn:z.1-w.1+a.1≠0):s3_b (
  s3_r b (z+x) (w+x')^4)≤s3_b ((8*c)^4)*(f (z.1-w.1)+s3_b (Q z w)):=by
  let u r:=√(√r);have M{r}(h:0<r):log r≤4*u r:=(by
   linarith[log_le_sub_one_of_pos (by positivity:0<u r),log_sqrt (sqrt_nonneg r),log_sqrt h.le])
  have K{y r}(hr:0≤r)(hy:0≤y)(l:y≤8*c*u r):=(s3_B ((pow_le_pow_left₀ hy l 4).trans_eq (by
   rw[mul_pow,pow_mul (√_) 2 2,sq_sqrt (sqrt_nonneg _),sq_sqrt hr]))).trans_eq (ofReal_mul (by
    positivity))
  let r:=euclidDist (z+x) (w+x');let y:=z.1-w.1+a.1;let C:=z.2-w.2+a.2;have e:=abs_pos.2 hn
  have r2:r^2=y^2+C^2:=(sq_sqrt (by positivity)).trans (by dsimp[y,C,a];ring)
  have D:|y|≤r:=le_of_sq_le_sq (by linarith[sq_abs y,sq_nonneg C]) (sqrt_nonneg _)
  have J:=e.trans_le D;rw[mul_add];rcases lt_or_ge r 1 with h|h
  · have g:=M (inv_pos.2 (sqrt_pos.2 e));rw[log_inv,log_sqrt e.le]at g;have L:=neg_nonneg.2 (
    log_nonpos J.le h.le)
    dsimp only[f];rw[show s3_r b _ _=-log r by
     cases b;exacts[max_eq_right L,rfl],indicator_of_mem (s:=s3_c) ⟨e.le,D.trans h.le⟩];exact(K (
     by positivity) L (by
      nlinarith[log_le_log e D,sqrt_nonneg (√(√|y|)⁻¹),(by cases b<;>simp[c,N]:1≤c)])).trans
       le_self_add
  · cases b; · simp[s3_r,s3_l,logPlusInv,s3_b,show 0≤log (euclidDist ..)from log_nonneg h]
    have db:a.1^2+a.2^2≤B^2:=(by simpa[euclidDist,a]using(sqrt_le_left (by positivity)).1 k)
    have e:0≤q z w:=(by positivity);have k:=zero_lt_one.trans_le G;have g:2*(log r-log B)≤log (Q z
    w):=(by
     simpa[log_div J.ne' k.ne']using log_le_log (by positivity:0<(r/B)^2) (by
      rw[div_pow,div_le_iff₀ (by positivity)];linarith[sq_nonneg (z.1-w.1-a.1),sq_nonneg (
       z.2-w.2-a.2),s3_u (one_le_pow₀ G (n:=2)) e,sq_nonneg B]:_≤Q z w))
    rw[show s3_r _ _ _^4=log r^4 from Even.neg_pow ⟨2,rfl⟩ _];refine(K (by positivity) (log_nonneg
     h) ?_).trans le_add_self
    have e:1≤u (Q z w):=(by simp[u,(by linarith:1≤Q z w)]);dsimp[c];linarith[g,M (
     by linarith:0<Q z w),s3_u e N]
 obtain⟨Y,U⟩:=s3_aJ d j i;have S:=Y.const_mul 2;have H:s3_f fun w=>f (Z w):=o.comp p
 have R:_≤s3_b (2^17*c^4*v):=(lintegral_mono_ae ((s3_aa d j i m a.1).mono fun _ k=>X k.1)).trans (by
  rw[lintegral_const_mul _ (show s3_f fun _=>f _+s3_b (Q _ _)from H.add ((((p.pow_const 2).add ((
   E.snd.sub F.snd).pow_const 2)).const_mul 2).add_const 3).ennreal_ofReal),lintegral_add_left H,<-
   s3_ag (f:=fun w=>Q (W s w) (V t w)) (S.add (integrable_const 3)) fun _=>by positivity]
  refine(mul_le_mul_right (add_le_add iu (s3_B (show _≤11 by
   rw[integral_add S (integrable_const 3),s3_F,U];simp;linarith[j.2,i.2]))) _).trans ?_
  rw[s3_b,<-ofReal_add (by positivity) (by norm_num),<-ofReal_mul (by positivity)];exact s3_B (
   have q:0≤c^4:=by positivity
   by rw[mul_pow];norm_num;dsimp[v];linarith[s3_u T q]))
 obtain⟨_,a,c⟩:=s3_ar (by positivity) ((s3_Y.1 b).comp ((E.add_const _).prodMk (F.add_const _))) R
 exact⟨R,a,c.trans (sqrt_le_iff.2 ⟨by
  positivity,(le_mul_of_one_le_right (by positivity) T).trans_eq (by ring)⟩)⟩
private theorem s3_av (b : s3_k W V P) n :
 let D:=s3_D W V n;s3_f D∧iIndepFun (fun p w=>D w p) P∧(∀p,P.map (D · p)=s3_i (2^n)⁻¹) ∧P.map D=.pi
 fun _=>s3_i (2^n)⁻¹:=by
 intro D;have:=b.1.1;have a:=s3_G b;have m p:s3_f (D · p):=((a p.1).2.1 _).sub ((a p.1).2.1 _)
 have l:Monotone (s3_a n):=fun _ _ h=>by unfold s3_a;gcongr
 have i:=iIndepFun_uncurry' (fun c j=>m (c,j))
  (b.2.2.2.2.comp (fun _ x (j:Fin (2^n))=>x (s3_a n (j+1))-x (s3_a n j)) fun _=>by fun_prop)
  fun c=>(a c).2.2.2.2.2 _ (s3_a n ·.1) (fun _=>s3_N (by omega)) fun _ _ h=>l h
 have g p:P.map (D · p)=s3_i (2^n)⁻¹:=((a p.1).2.2.2.2.1 _ _ (s3_N p.2.2.le).1 (l p.2.1.le_succ) (
  s3_N p.2.2).2).trans (by simp[s3_a,s3_i,add_div])
 exact⟨measurable_pi_lambda _ m,i,g,(i.map_fun_eq_pi_map fun p=>(m p).aemeasurable).trans (by
  simp[g])⟩
private theorem s3_as (a : s3_k W V P) n:∀ᵐw∂P,∀{j},j≤2^n->let d:=s3_D W V n w;s3_t false j d=W (
 s3_a n j) w∧s3_t true j d=V (s3_a n j) w:=(ae_all_iff.2 fun c=>(s3_G a c).2.2.2.1).mono fun w z j
 l=>
 have e c:s3_V c j (s3_D W V n w)=s3_p W V c (s3_a n j) w:=((sum_congr rfl fun _ h=>dif_pos ((
  mem_range.1 h).trans_le l)).trans
 ((sum_range_sub (fun r=>s3_p W V c (s3_a n r) w) j).trans (by simp[s3_a,z c])));⟨Prod.ext (e 0) (e
 1),Prod.ext (e 2) (e 3)⟩
private theorem s3_al {K : ℝ × ℝ → ℝ × ℝ → ℝ} (m : s3_f (s3_n K)) {n j k : ℕ} :
 let G d:=K (s3_t false j d) (s3_t true k d);s3_f G ∧∀b (i:Fin (2^n)),(bif b then k else j)≤ i.1 ->
 ∀d,G (update d (bif b then 2 else 0,i) 0)=G d:=
  have e c l:s3_f (@s3_V n c l):=measurable_sum _ fun _ _=>by split_ifs<;>fun_prop
  ⟨m.comp (((e 0 j).prodMk (e 1 j)).prodMk ((e 2 k).prodMk (e 3 k))),fun b i l d=>
   let a:Fin 4:=bif b then 2 else 0
   have u c {t} (q:c=a->t≤ i.1):s3_V c t (update d (a,i) 0)=s3_V c t d:=sum_congr rfl fun _ h=>by
    split_ifs<;>[exact update_of_ne (by rintro ⟨⟩;exact(mem_range.1 h).not_ge (q rfl)) _ _;rfl]
   have p s t (q:(bif s then 2 else 0)=a->t≤ i.1):s3_t s t (update d (a,i) 0)=s3_t s t d:=Prod.ext (
    u _ q) (u _ (by cases s<;>cases b<;>simp[a]));congrArg₂ K (p false j (
    by cases b<;>simp_all [a])) (p true k (by cases b<;>simp_all [a]))⟩
private theorem s3_ao (G : s3_k W V P) {n}:∀(c:Fin 4) (g:Fin (2^n)->(Fin 4×Fin (2^n)->ℝ)->ℝ),(∀j,
 s3_f (g j)∧MemLp (g j∘s3_D W V n) 2 P∧∀i,j≤ i->∀d,g j (update d (c,i) 0)=g j d)->let D:=s3_D W V n;
  let X w:=∑j,g j (D w)*D w (c,j);MemLp X 2 P∧P[X]=0∧s3_d P X=(2^n)⁻¹*∑j,s3_d P (g j∘D):=fun c g
   z=>by
 intro D;have:=G.1.1;obtain⟨l,N,Q,_⟩:=s3_av G n;have a p:=(measurable_pi_apply p).comp l;refine
  induction_on_max univ (by simp[s3_d]) fun j s lt⟨v,M,E⟩=>?_
 let p:=(c,j);have o:=s3_ax (by positivity) (a p) (Q p);let u:=univ.erase p
 have K:(fun w=>update (D w) p 0) ⟂ᵢ[P] (D · p):=((N.indepFun_finset u {p} (by simp[u]) a).comp (
  measurable_pi_lambda (fun x q=>if r:q∈u then x ⟨q,r⟩else 0) fun _=>by split_ifs<;>fun_prop) (
  measurable_pi_apply ⟨p,by simp⟩)).congr (s3_g fun _=>funext fun q=>by
   by_cases r:q=p<;>simp[u,D,r]) .rfl
 have F {f:(Fin 4×Fin (2^n)->ℝ)->ℝ} (m:s3_f f) (h:∀d,f (update d p 0)=f d):_∧∫w,f (D w)*D w p∂P=0:=
  have i:=(K.comp m measurable_id).congr (s3_g fun w=>h (D w)) .rfl;⟨i,(s3_am i (m.comp l) (a
   p)).1.trans (mul_eq_zero_of_right _ o.2.1)⟩;obtain⟨k,L,C⟩:=z j;have H:=F k (C j le_rfl);
 have b:=(@measurable_id ℝ _).pow_const 2;have y:=s3_am
  (H.1.comp b b) (b.comp (k.comp l)) (b.comp (a p));have t:MemLp (fun w=>g j (D w)*D w p) 2 P:=(
  memLp_two_iff_integrable_sq (s3_J ((k.comp l).mul (a p)))).2 ((y.2 (s3_m L) (s3_m o.1)).congr (
  s3_g fun _=>(mul_pow ..).symm));have J:=(s3_j (s3_g fun _=>mul_right_comm ..)).trans (F (k.mul (
  measurable_sum _ fun i _=>(z i).1.mul (measurable_pi_apply (c,i)))) fun d=>
   congrArg₂ (·*·) (C j le_rfl d) (sum_congr rfl fun i m=>by
    dsimp only[Pi.mul_apply];rw[(z i).2.2 j (lt i m).le,update_of_ne (fun e=>(lt i m).ne (
     Prod.mk.inj e).2) _ _])).2;simp_rw[sum_insert fun m=>(lt j m).false];refine⟨t.add v,(
  integral_add (t.integrable one_le_two) (v.integrable one_le_two)).trans (by simp[M,H.2]),(s3_aE t
  v).trans ?_⟩
 simp_rw[Pi.mul_apply,comp_def,id_eq,s3_d,D]at y o E⊢;dsimp at J;rw[J,E];simp_rw[mul_pow,y.1,o.2.2];
  ring
private theorem s3_aB (c : s3_k W V P):∀{n} (H:Fin (2^n)->Fin (2^n)->(Fin 4×Fin (2^n)->ℝ)->ℝ),(∀j k,
 s3_f (H j k)∧MemLp (H j k∘s3_D W V n) 2 P∧∀b i,(bif b then k.1 else j.1)≤ i.1 ->∀d,H j k (update d
  (bif b then 2 else 0,i) 0)=H j k d)->let D:=s3_D W V n;
   let X w:=∑j,∑k,H j k (D w)*D w (0,j)*D w (2,k);MemLp X 2 P∧P[X]=0∧s3_d P X=(2^n)⁻¹^2*∑j,∑k,s3_d P
    (H j k∘D):=fun H h=>by
 have a k:=s3_ao c 0 (H · k) fun j=>⟨(h j k).1,(h j k).2.1,(h j k).2.2 false⟩
 obtain⟨m,i,q⟩:=s3_ao c 2 (fun k d=>∑j,H j k d*d (0,j)) fun k=>⟨measurable_sum _ fun j _=>(h j
  k).1.mul (by fun_prop),(a k).1,fun i l d=>sum_congr rfl fun j _=>congrArg₂ _ ((h j k).2.2 true i l
   d) (update_of_ne (by simp) _ _)⟩;simp_rw[sum_comm (f:=fun j k=>H j k _*_*_),<-sum_mul];exact⟨m,i,
  q.trans (by
   simp_rw[comp_def,fun k=>(a k).2.2,<-mul_sum,<-mul_assoc,<-sq];rw[Finset.sum_comm];rfl)⟩
private theorem s3_1 (h : s3_k W V P):s3_f (s3_o W V) ∧(∀n,s3_f fun r:(ℝ×ℝ)×O=>(W (s3_a n (s3_q n
 r.1.1)) r.2,V (s3_a n (s3_q n r.1.2)) r.2)) ∧(∀{p},p.1∈s3_W->p.2∈s3_W->∀w,Tendsto (fun n=>(W (s3_a
 n (s3_q n p.1)) w,V (s3_a n (s3_q n p.2)) w)) atTop (𝓝 (s3_o W V (p,w))))∧∀ᵐr∂s3_h.prod P,(s3_o W V
 r).1≠(s3_o W V r).2:=by
 have:=h.1.1;have z:=s3_G h;have g:=@Ioo_subset_Icc_self ℝ _ 0 1;have t n:s3_f (s3_q n):=
  Nat.floor_mono.measurable.comp (by fun_prop);have j c{x}(m:x∈Ico (0:ℝ) 1) w:=let d:=s3_8 m;((z
   c).2.2.1 w _ ⟨m.1,m.2.le⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨d.2,s3_g fun n=>s3_N (d.1
   n).le⟩);have y c n{q:ℝ->ℕ}(hq:s3_f q):=
  (measurable_from_prod_countable_right (f:=fun r:ℕ×O=>s3_p W V c (s3_a n r.1) r.2) fun i=>(z c).2.1
   (s3_a n i)).comp (hq.prodMap measurable_id)
 have s (f:Fin 4->ℝ×O->ℝ)(m:∀c,Measurable (f c)):Measurable fun r:(ℝ×ℝ)×O=>
  ((f 0 (r.1.1,r.2),f 1 (r.1.1,r.2)),f 2 (r.1.2,r.2),f 3 (r.1.2,r.2)):=by fun_prop
 have o:=s (fun c r=>s3_p W V c (s3_I r.1) r.2) fun c=>measurable_of_tendsto_metrizable
  (fun n=>y c n ((measurable_const (a:=2^n)).min ((t n).comp (f:=s3_I) (by unfold s3_I;fun_prop))))
  (tendsto_pi_nhds.2 fun r=>(s3_H r.1).1.2.eq_or_lt.elim (fun e=>tendsto_const_nhds.congr fun n=>by
   simp[e,s3_q,s3_a,min_eq_left (Nat.le_floor (by norm_cast:((2^n:ℕ):ℝ)≤2^n))])
   fun l=>let m:=⟨(s3_H r.1).1.1,l⟩;(j c m r.2).congr fun n=>by
    simp[min_eq_right ((s3_8 m).1 n).le]);exact⟨o,fun n=>s _ fun c=>y c n (t n),fun{p} a b w=>by
  let u c:=j c ⟨a.1.le,a.2⟩ w;let v c:=j c ⟨b.1.le,b.2⟩ w;simpa[s3_o,s3_p,(s3_H p.1).2 (g a),(s3_H
   p.2).2 (g b)]using((u 0).prodMk_nhds (u 1)).prodMk_nhds ((v 2).prodMk_nhds (v 3)),
  (ae_prod_iff_ae_ae (measurableSet_eq_fun o.fst o.snd).compl).2 (s3_y.2.2.2.mono fun p⟨a,b⟩=>(s3_aa
   h (g a) (g b) (add_pos a.1 b.1) 0).mono fun _ k=>by
    simpa[s3_o,s3_p,Prod.ext_iff,(s3_H p.1).2 (g a),(s3_H p.2).2 (g b)]using k.2 rfl)⟩
private theorem s3_aq:s3_k W V P->∀{K:ℝ×ℝ->ℝ×ℝ->ℝ},s3_f (s3_n K)->(∀{z w},z≠w->ContinuousAt (s3_n K)
 (z,w))->∀{C},K 0 0^4≤C->(∀{s t},s∈s3_c->t∈s3_c->0<s+t->∫⁻w,s3_b (K (W s w) (V t w)^4)∂P≤s3_b (C*(√(
  s+t))⁻¹))->s3_aD K W V P:=fun o {K} v d {C} i a=>by
 have:=o.1.1;have:=s3_y.2.1;have l:=(by positivity:0≤K 0 0^4).trans i;let u:=s3_h.prod P;
 obtain⟨_,b,g,e⟩:=s3_1 o
 let D n(r:(ℝ×ℝ)×O):=K (W (s3_a n (s3_q n r.1.1)) r.2) (V (s3_a n (s3_q n r.1.2)) r.2);have Z n:=
  v.comp (b n);have S n:=s3_J (u:=u) (Z n);have y {n j k} (hj:j≤2^n) (hk:k≤2^n):∫⁻w,s3_b (K (W (s3_a
  n j) w) (V (s3_a n k) w)^4)∂P≤s3_b (C*s3_M n (j+k)):=if h:j+k=0 then(lintegral_congr_ae ((
  ae_all_iff.2 fun c=>(s3_G o c).2.2.2.1).mono fun w z=>
   show _=s3_b (K 0 0^4)by
    simp[add_eq_zero.1 h,s3_a,(Prod.ext (z 0) (z 1):W 0 w=0),(Prod.ext (z 2) (z 3):V 0 w=
     0)])).trans_le (by simpa[s3_M,h,s3_a]using s3_B i)
  else(a (s3_N hj) (s3_N hk) (s3_ah h).2).trans (s3_B (s3_u ((s3_ah h).1▸le_max_right ..) l))
 let B:=(4*C+1)^(1/4:ℝ);have m:0<B:=(by positivity);have p n:=by
  obtain⟨t,E⟩:=s3_au n fun j k=>s3_M n (j+k);have i{x}(h:x∈s3_W):=((s3_8 ⟨h.1.le,h.2⟩).1 n).le
  refine(s3_ar (C:=4*C+1) (by positivity) (Z n) ((lintegral_prod _ ((Z n).pow_const
   4).ennreal_ofReal.aemeasurable).trans_le (((lintegral_mono_ae (s3_y.2.2.2.mono fun _⟨a,b⟩=>y (i
   a) (i b))).trans_eq (s3_ag (t.const_mul C) fun _=>by unfold s3_M;positivity).symm).trans (s3_B
    ?_)))).1
  rw[s3_F,E,Finset.sum_comm,sq,mul_assoc,mul_sum]
  have:=s3_u (sum_le_sum (s:=range (2^n)) fun k _=>s3_aw n k) (inv_pos.2 (@s3_z n)).le;simp at this;
   linarith[s3_u this l]
 have ae:=(e.and (quasiMeasurePreserving_fst.ae s3_y.2.2.2)).mono fun r⟨n,a,b⟩=>(d n).tendsto.comp (
  g a b r.2);have T:UniformIntegrable D 2 u:=⟨S,fun e N=>⟨(e/B)^4,by positivity,fun n s d ms=>
  (eLpNorm_indicator_eq_eLpNorm_restrict (f:=D n) d▸(eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q:=4)
   (by norm_num) (S n).restrict).trans (mul_le_mul' ((eLpNorm_mono_measure _ restrict_le_self).trans
    (p n)) (ENNReal.rpow_le_rpow (by simpa) (by norm_num)))).trans_eq (by
   rw[s3_b,ofReal_pow (by positivity),<-ENNReal.rpow_natCast,<-ENNReal.rpow_mul];norm_num
   rw[<-ofReal_mul m.le,mul_div_cancel₀ e m.ne'])⟩,B.toNNReal,
  fun n=>(eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (S n)).trans (p n)⟩;have M:=
  T.memLp_of_ae_tendsto ae;have J:=T.memLp;have E:=@s3_al _ v;have t:=(
  Lp.tendsto_Lp_iff_tendsto_eLpNorm'' D J _ M).2 (tendsto_Lp_finite_of_tendsto_ae one_le_two
  ofNat_ne_top S M T.2.1 ae);have S(a m:ℕ)(c:ℝ):=by
  let b:=a+m;let d:=2^m;let X w:=s3_s K W V b w-c*s3_s K W V a w
  have Q(j:Fin (2^b)):=(Nat.div_mul_le_self j.1 d).trans j.2.le
  have F(i:ℕ):(i:ℝ)/2^a=s3_a b (i*d):=(by simp[b,d,s3_a,pow_add,mul_div_mul_right])
  have G(f g:ℕ->ℝ):∑i∈range (2^a),g i*(f ((i+1)*d)-f (i*d)) =∑j∈range (2^b),g (j/d)*(f (j+1)-f j):=
   by
   rw[show 2^b=2^a*d from pow_add ..];induction 2^a with
   | zero=>simp
   | succ k h=>
    rw[sum_range_succ,h,add_mul,one_mul,sum_range_add,show f (k*d+d)-f (k*d)=_ by
     simpa only[add_zero]using(sum_range_sub (fun r=>f (k*d+r)) d).symm,mul_sum];exact congrArg (
     _+·) (sum_congr rfl fun _ q=>by
      rw[mul_comm k,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt (mem_range.1 q),add_zero,
       add_assoc])
  let H(j k:Fin (2^b))(x:Fin 4×Fin (2^b)->ℝ):=K (s3_t false j x) (s3_t true k x)-c*K (s3_t false (j/
   d*d) x) (s3_t true (k/d*d) x)
  let Y j k w:=K (W (s3_a b j) w) (V (s3_a b k) w)-c*K (W (s3_a b (j/d*d)) w) (V (s3_a b (k/d*d)) w)
  let U:=s3_D W V b;have g:=(s3_as o b).mono fun w e (j k:Fin (2^b))=>show H j k (U w)=Y j k w by
   simp[U,H,Y,(e j.2.le).1,(e k.2.le).2,(e (Q j)).1,(e (Q k)).2]
  have l{j k}(p:j≤2^b)(q:k≤2^b):=(s3_ar (by unfold s3_M;positivity) (v.comp (((o.1.2.1 _).prodMk (
   o.2.1.2.1 _)).prodMk ((o.2.2.1.2.1 _).prodMk (o.2.2.2.1.2.1 _)))) (y p q)).2.1
  have r:=s3_aB o H fun j k=>⟨E.1.sub (E.1.const_mul c),((l j.2.le k.2.le).sub ((l (Q j) (Q
   k)).const_mul c)).ae_eq (g.mono fun _ e=>(e j k).symm),fun s i l x=>congrArg₂ (·-c*·) (E.2 s i l
   x) (E.2 s i (by cases s<;>exact(Nat.div_mul_le_self ..).trans l) x)⟩
  have R:=g.mono fun w e=>show∑j,∑k,H j k (U w)*U w (0,j)*U w (2,k)=X w by
   let x r:=W (s3_a b r) w;let y r:=V (s3_a b r) w
   have o:s3_s K W V a w=∑j∈range (2^b),∑k∈range (2^b),K (x (j/d*d)) (y (k/d*d))*((x (j+1)).1-(x
    j).1)*((y (k+1)).1-(y k).1):=by
    simp_rw[s3_s,dyadicDoubleSum,<-Nat.cast_add_one,F]
    refine((sum_congr rfl fun i _=>G (fun r=>(y r).1) fun l=>K (x (i*d)) (y (l*d))*_).trans
     sum_comm).trans ((sum_congr rfl fun k _=>?_).trans sum_comm)
    rw[<-sum_mul,G (fun r=>(x r).1) fun i=>K (x (i*d)) (y (k/d*d)),sum_mul]
   dsimp only[X];rw[o]
   simp[e,U,x,y,s3_s,dyadicDoubleSum,<-s3_X,mul_sum,<-sum_sub_distrib,Y,s3_D,s3_p,s3_a,sub_mul,
    mul_assoc]
  exact And.intro (fun z:c=0=>R.mono fun w h=>show s3_3 K b (U w)=s3_s K W V b w by
   simpa[X,z,H,s3_3]using h) (And.intro (r.1.ae_eq R) (And.intro ((s3_j R).symm.trans r.2.1) (show
    s3_d P X=s3_d u fun r=>D b r-c*D a r from((s3_j (R.mono fun _=>congrArg (·^2))).symm.trans
     r.2.2).trans (by
      rw[s3_d,integral_prod (fun _=>(_-_)^2) (s3_m ((J b).sub ((J a).const_mul c))),<-s3_j (f:=fun
       p=>s3_d P (Y (s3_q b p.1) (s3_q b p.2))) (s3_g fun _=>by
        simp only[s3_d,D,Y,<-F,s3_q,b,pow_add,<-mul_assoc,(by simp[d]:(2:ℝ)^m=d),
         Nat.mul_cast_floor_div_cancel (by positivity:d≠0)];rfl),
       (s3_au b fun j k=>s3_d P (Y j k)).2];simp_rw[<-s3_X];exact congrArg (_*·) (sum_congr rfl fun
       j _=>sum_congr rfl fun k _=>s3_j (g.mono fun _ e=>congrArg (·^2) (e j k)))))))
 have F n:=S n 0 0;have L n:MemLp (s3_s K W V n) 2 P:=(by simpa using(F n).2.1);exact⟨fun n=>⟨
  measurable_sum _ fun _ _=>measurable_sum _ fun _ _=>(E.1.mul (by fun_prop)).mul (by
   fun_prop),L n,(F n).1 rfl⟩,M,
   let⟨G,h⟩:=cauchySeq_tendsto_of_complete (u:=fun n=>(L n).toLp _) (cauchySeq_iff'.2 fun e N=>
    (cauchySeq_iff'.1 t.cauchySeq e N).imp fun N b a a=>by
     obtain⟨m,rfl⟩:=Nat.exists_eq_add_of_le a;have q:s3_d P _=_:=(by simpa using(S N m 1).2.2.2)
     simpa[dist_eq_norm,<-toLp_sub,(s3_L _).2,Pi.sub_def,q]using b _ a)
   ⟨G,(s3_O L (Lp.memLp G)).2 (by simpa using h)⟩,fun _ a=>let⟨p,q⟩:=(s3_U L a).2.2
    ⟨tendsto_nhds_unique p (tendsto_const_nhds.congr fun n=>by simpa using(F n).2.2.1.symm),
     tendsto_nhds_unique q ((s3_L M).1▸(t.norm.pow 2).congr fun n=>(s3_L (J n)).1.trans (by
      simpa using(F n).2.2.2.symm))⟩⟩
private theorem s3_K (d : s3_k W V P) (b : Bool):s3_aD (s3_r b) W V P:=s3_aq d (s3_Y.1 b) (s3_Y.2.2
 b) (C:=2^17) (by
  cases b<;>simp[s3_r,s3_l,logInv,logPlusInv,euclidDist])
  fun a c p=>by simpa using(s3_af d b a c p le_rfl 0 0 (by simp[euclidDist])).1
private theorem s3_exists_doubleLogIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ}
    (hW : IsIndepPlanarBMs W W' P) : ∃ I : Ω → ℝ, IsDoubleLogIntegral W W' P I :=
 (s3_K hW false).2.2.1
private theorem s3_doubleLogIntegral_props {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I) :
    (∀ I' : Ω → ℝ, IsDoubleLogIntegral W W' P I' → I =ᵐ[P] I') ∧
    (∫ ω, I ω ∂P = 0) ∧ (0 < ∫ ω, (I ω) ^ 2 ∂P) ∧
    (∫ ω, (I ω) ^ 2 ∂P = ∫ s in Set.Icc (0 : ℝ) 1, ∫ t in Set.Icc (0 : ℝ) 1,
      ∫ ω, (logPlusInv (W s ω) (W' t ω)) ^ 2 ∂P) := by
 have:=hW.1.1;obtain⟨G,F,d,z⟩:=s3_y;obtain⟨C,f,_,v⟩:=s3_K hW false
 have j:∀ᵐp∂s3_h,∀w,s3_n s3_l (s3_o W W' (p,w))^2=s3_l (W p.1 w) (W' p.2 w)^2:=z.mono fun p⟨a,b⟩
  w=>by simp[s3_n,s3_o,(s3_H p.1).2 ⟨a.1.le,a.2.le⟩,(s3_H p.2).2 ⟨b.1.le,b.2.le⟩]
 have m:=j.mono fun _ h=>s3_j (u:=P) (s3_g h);have i:=(s3_m f).integral_prod_left.congr m
 obtain⟨y,x⟩:=v I hI;have g:=x.trans ((integral_prod _ (s3_m f)).trans (s3_j m));refine⟨(s3_U (fun
  n=>(C n).2.1) hI).1,y,(integral_nonneg fun _=>sq_nonneg _).lt_of_ne' fun e=>?_,g.trans (d▸
  integral_prod _ (d▸i))⟩
 let U:=Ioo (0:ℝ) 4⁻¹;have c:U⊆s3_c:=fun _ q=>⟨q.1.le,by linarith[q.2]⟩;obtain⟨⟨s,t⟩,⟨q,D,E⟩,a,b⟩:=(
  (((integral_eq_zero_iff_of_nonneg_ae (s3_g fun _=>integral_nonneg fun _=>sq_nonneg _) i).1 (
  g.symm.trans e)).and ((s3_m f).prod_right_ae.and j)).and_frequently (frequently_ae_iff.2 (by
   rw[d,prod_prod,s3_v,Measure.restrict_apply measurableSet_Ioo,inter_eq_self_of_subset_left c];
    simp[U]:s3_h (U×ˢU)≠0))).exists;obtain⟨r,o⟩:=s3_aJ hW (c a) (c b);
 have le:=(integral_mono_ae (integrable_const 1) r ((((integral_eq_zero_iff_of_nonneg_ae (s3_g fun
  _=>sq_nonneg _) (D.congr (s3_g E))).1 q).and (s3_aa hW (c a) (c b) (add_pos a.1 b.1) 0)).mono fun
  _⟨k,_,n⟩=>by
   simpa[euclidDist]using le_of_not_gt fun l=>(log_neg (s3_ab (n rfl)) l).not_ge (neg_nonpos.1 (
    sq_eq_zero_iff.1 k▸le_max_right ..)))).trans_eq o;simp at le;linarith[a.2,b.2]
private theorem s3_exists_regKernelIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} (hW : IsIndepPlanarBMs W W' P)
    {K : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hK_cont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => K p.1 p.2))
    (hK_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z w : ℝ × ℝ, |K z w| ≤ M) :
    ∃ IK : Ω → ℝ, IsDoubleKernelIntegral K W W' P IK := by
 have:=hW.1.1;obtain⟨M,m,b⟩:=hK_bdd;have q z w:K z w^4≤M^4:=(Even.pow_abs ⟨2,rfl⟩ _).symm.trans_le (
  pow_le_pow_left₀ (abs_nonneg _) (b z w) 4);exact(s3_aq hW hK_cont.measurable (fun
  _=>hK_cont.continuousAt) (C:=M^4*2) (by
   linarith[q 0 0,pow_nonneg m 4])
   fun x y p=>((lintegral_mono fun _=>s3_B (q _ _)).trans_eq (by simp:_=s3_b (M^4))).trans (s3_B (
    by linarith[s3_u (s3_aF x y p) (pow_nonneg m 4)]))).2.2.1
private theorem s3_regLogPlusInv_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I)
    (Iε : ℝ → Ω → ℝ)
    (hIε : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      IsDoubleKernelIntegral (regLogPlusInv ε) W W' P (Iε ε)) :
    Filter.Tendsto (fun ε : ℝ => ∫ ω, (Iε ε ω - I ω) ^ 2 ∂P)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
 have:=hW.1.1;have:=s3_y.2.1;obtain⟨s,t,_⟩:=s3_K hW false;obtain⟨x,_,_,ne⟩:=s3_1 hW
 let D e z w:=regLogPlusInv e z w-s3_l z w;have q{e z w}(h:z≠w):D e z w^2≤s3_l z w^2:=by
  have:regLogPlusInv e z w≤s3_l z w:=max_le_max_left 0 (neg_le_neg (log_le_log (s3_ab h) (
   sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg e)))))
  nlinarith[show 0≤regLogPlusInv e z w from le_max_left ..]
 have d:=s3_Y.2;have m{e}(h:0<e):=(d.1 h).measurable.sub (s3_Y.1 false);have o:=
  tendsto_integral_filter_of_dominated_convergence (l:=𝓝[>](0:ℝ)) (f:=fun _=>0) _ (
  eventually_mem_nhdsWithin.mono fun _ h=>(((m h).comp x).pow_const 2).aestronglyMeasurable) (s3_g
  fun _=>ne.mono fun _ h=>(norm_of_nonneg (sq_nonneg _)).trans_le (q h)) (s3_m t) (ne.mono fun r
  h=>by
   let z:=s3_o W W' r;have v:ContinuousAt (fun e=>s3_n (regLogPlusInv e) z) 0:=
    continuousAt_const.max ((Continuous.continuousAt (by fun_prop)).log (by
     simpa[euclidDist]using(s3_ab h).ne')).neg;simpa[s3_n,uncurry,regLogPlusInv,s3_r,s3_l,
    logPlusInv,euclidDist]using((v.tendsto.sub_const (s3_l z.1 z.2)).pow 2).mono_left
    nhdsWithin_le_nhds);rw[integral_zero]at o;refine o.congr' (eventually_of_mem (Ioo_mem_nhdsGT
  one_half_pos) fun e c=>?_)
 have j:=s3_aq (K:=D e) hW (m c.1) (fun h=>(d.1 c.1).continuousAt.sub (d.2 false h))
  (C:=2^17+D e 0 0^4) (by norm_num) fun a b p=>(lintegral_mono_ae ((s3_aa hW a b p 0).mono fun _ k=>
   s3_B (by simpa[s3_r,<-pow_mul]using pow_le_pow_left₀ (sq_nonneg _) (q (k.2 rfl)) 2))).trans ((
   s3_af hW false a b p le_rfl 0 0 (by simp[euclidDist])).1.trans (s3_B (
    by dsimp;rw[one_pow,mul_one];gcongr;rw[le_add_iff_nonneg_right];positivity)));have c':=hIε e c;
 have g n:=(j.1 n).2.1;have i n:=(s n).2.1;simp_rw[IsDoubleKernelIntegral,show dyadicDoubleSum (
  regLogPlusInv e) W W'=fun n=>s3_s (D e) W W' n+s3_s s3_l W W' n from
  by ext;simp[s3_s,dyadicDoubleSum,D,sub_mul,sum_sub_distrib]]at c';exact(j.2.2.2 _ ((s3_O g (
  c'.1.sub hI.1)).2 (by
   simpa[<-toLp_sub,toLp_add]using((s3_O (fun n=>(g n).add (i n)) c'.1).1 c').sub ((s3_O i hI.1).1
    hI)))).2.symm
private theorem s3_exists_doubleRawLogIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ}
    (hW : IsIndepPlanarBMs W W' P) :
    ∃ Iraw : Ω → ℝ, IsDoubleRawLogIntegral W W' P Iraw := (s3_K hW true).2.2.1
private def s3_S:=fun(W:ℝ->O->ℝ×ℝ) t w=>(W t w).swap
private theorem s3_aH (a : s3_k W V P):s3_k (s3_S W) (s3_S V) P:=⟨a.2.1,a.1,a.2.2.2.1,a.2.2.1,(
 a.2.2.2.2.precomp s3_aG.injective).congr fun c=>by fin_cases c<;>rfl⟩
private theorem s3_7 (m : s3_k W V P) :
 let c:=(2*π)⁻¹;s3_4 (fun n d=>c*(s3_3 s3_l n d+s3_3 s3_l n (d∘.map s3_aG id))) W V P
 (fun n w=>c*(s3_s s3_l W V n w+dyadicDoubleSumSecond s3_l W V n w)) ∧∃I1 I2,IsDoubleLogIntegral W V
 P I1∧IsDoubleLogIntegral (s3_S W) (s3_S V) P I2 ∧IsMutualAmpereanIto W V P (fun w=>c*(I1 w+I2 w)):=
 by
 intro c;obtain⟨e,_,⟨I1,g⟩,_⟩:=s3_K m false;obtain⟨j,_,⟨I2,f⟩,_⟩:=s3_K (s3_aH m) false
 have o:dyadicDoubleSumSecond logPlusInv W V=s3_s s3_l (s3_S W) (s3_S V):=(by
  ext;simp[s3_S,s3_s,dyadicDoubleSumSecond,dyadicDoubleSum,s3_l,logPlusInv,euclidDist,add_comm])
 simp_rw[IsMutualAmpereanIto,s3_l,o];have l n:=(e n).2.1;have k n:=(j n).2.1;have h n:=((l n).add (k
  n)).const_smul c;exact⟨fun n=>⟨((e n).1.add ((e n).1.comp (by fun_prop))).const_mul c,h n,((e
  n).2.2.and (j n).2.2).mono fun _⟨a,b⟩=>by
   dsimp[s3_r,s3_l]at a b⊢;rw[a,<-b];congr 3;ext ⟨i,_⟩;fin_cases i<;>rfl⟩,
  I1,I2,g,f,(s3_O h ((g.1.add f.1).const_smul c)).2 (by
   simpa[<-toLp_add,<-toLp_const_smul]using(((s3_O l g.1).1 g).add ((s3_O k f.1).1 f)).const_smul
    c)⟩
private theorem s3_exists_mutualAmpereanIto {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ}
    (hW : IsIndepPlanarBMs W W' P) :
    ∃ Idot : Ω → ℝ, IsMutualAmpereanIto W W' P Idot := let ⟨_, _, _, _, _, h⟩ := s3_7 hW; ⟨_, h⟩
private theorem s3_mutualAmpereanIto_decomp {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {Idot : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hId : IsMutualAmpereanIto W W' P Idot) :
    ∃ I1 I2 : Ω → ℝ, IsDoubleLogIntegral W W' P I1 ∧
      IsDoubleLogIntegral (fun t ω => ((W t ω).2, (W t ω).1))
        (fun t ω => ((W' t ω).2, (W' t ω).1)) P I2 ∧
      (Idot =ᵐ[P] fun ω => (2 * Real.pi)⁻¹ * (I1 ω + I2 ω)) :=
 have:=hW.1.1;let⟨m,I1,I2,a,b,h⟩:=s3_7 hW;⟨I1,I2,a,b,(s3_U (fun n=>(m n).2.1) hId).1 _ h⟩
private theorem s3_6 (D : s3_k W V P) {e} (E : 0 < e) :
 let A:=s3_5 W V;(∀w,A e w=∫p,s3_n (s3_x e) (s3_o W V (p,w))∂s3_h) ∧MemLp (A e) 2 P∧(∀w,0≤A e w) ∧P[
 A e]=∫s in s3_c,∫t in s3_c,(2*π*(s+t+e))⁻¹ ∧∀{f},0< f->∫w,A e w*A f w∂P=(s3_h.prod s3_h)[s3_E e
 f]:=by
 have:=D.1.1;obtain⟨i1,i2,J,_⟩:=s3_y;have G:=(s3_T e).2 E;have d{r}(h:r∈s3_c):=(s3_H r).2 h
 have T a:=(s3_T a).1.measurable.comp (s3_1 D).1
 have c{a}(ha:0<a) w:s3_5 W V a w=∫p,s3_n (s3_x a) (s3_o W V (p,w))∂s3_h:=(setIntegral_congr_fun
  s3_R fun _ x=>setIntegral_congr_fun s3_R fun _ y=>by
   simp[s3_n,s3_x,s3_o,d x,d y]).trans (J▸(integral_prod _ (J▸s3_P (u:=s3_h) ((T a).comp
   measurable_prodMk_right) fun _=>(s3_T a).2 ha _ _)).symm);have q:∀ᵐ_∂s3_h,_:=ae_restrict_mem (
  s3_R.prod s3_R);have M:=s3_P (u:=s3_h.prod P) (T e) (fun _=>G _
  _);have H:=c E;refine⟨H,(memLp_congr_ae (s3_g fun w=>(H w).symm)).1 (.of_bound
  M.integral_prod_right.1 (2*π*e)⁻¹ (s3_g fun _=>(norm_integral_le_of_norm_le_const (s3_g fun _=>(
  norm_of_nonneg (G _ _).1).trans_le (G _ _).2)).trans_eq (by simp))),fun w=>H w▸integral_nonneg fun
  _=>(G _ _).1,(s3_j (s3_g H)).trans ((integral_prod_symm _ M).symm.trans ((integral_prod _ M).trans
  ((s3_j (q.mono fun p⟨a,b⟩=>(s3_j (s3_g fun _=>by simp[s3_n,s3_o,d a,d b])).trans ((s3_ay D a b E
   0).trans (show _=(2*π*(p.1+p.2+e))⁻¹ by simp[s3_e])))).trans (J▸integral_prod _ (J▸
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) (.inv₀ (by fun_prop) fun _⟨
     a,b⟩=>by nlinarith[a.1,b.1,two_le_pi])))))),
  fun{f} K=>?_⟩
 have i:=(s3_T f).2 K;simp_rw[H,c K,<-integral_prod_mul];have g a{k:(ℝ×ℝ)×ℝ×ℝ->ℝ×ℝ}(m:s3_f k):=(T
  a).comp ((m.comp measurable_snd).prodMk measurable_fst);have c:=s3_P (u:=P.prod (s3_h.prod s3_h))
  ((g e measurable_fst).mul (g f measurable_snd)) fun _=>
   let p:=G _ _;let q:=i _ _;⟨mul_nonneg p.1 q.1,mul_le_mul p.2 q.2 q.1 (by positivity)⟩;rw[
   integral_integral_swap c];have(r:ℝ):IsProbabilityMeasure (s3_i r):=by unfold s3_i;infer_instance
 have m {Y} (h:IsStdBrownian Y P) {x y a b} (c:x∈s3_c) (g:y∈s3_c) (pa:0<a) (pb:0<b) (p q:ℝ):∫w,s3_e
  a (Y x w+p)*s3_e b (Y y w+q)∂P=let r:=min x y;let a':=a+(x-r);let b':=b+(y-r);√(a/a')*√(b/b')*∫z,
   s3_e a' (z+p)*s3_e b' (z+q)∂s3_i r:=by
  wlog l:x≤y generalizing x y a b p q
  · simpa[min_comm,mul_comm,mul_left_comm]using this g c pb pa q p (le_of_not_ge l)
  let F(z:ℝ×ℝ):=s3_e a (z.1+p)*s3_e b (z.2+(z.1+q));have n:Measurable F:=by dsimp[F,s3_e];fun_prop
  have Z:=(h.2.1 x).aemeasurable (μ:=P);have i:AEMeasurable (fun w=>Y y w-Y x w) P:=((h.2.1 y).sub (
   h.2.1 x)).aemeasurable;rw[<-(integral_map (Z.prodMk i) (s3_J n)).trans (s3_j (s3_g fun
   _=>by simp[F,<-add_assoc])),(((h.2.2.2.2.2 2 ![0,x,y] (
   by simp[Fin.forall_fin_succ,c.1,c.2,g.1,g.2]) (Fin.monotone_iff_le_succ.2 (
    by simp[Fin.forall_fin_succ,c.1,l]))).indepFun Fin.zero_ne_one).congr (h.2.2.2.1.mono fun _
     z=>by simp[z]) .rfl).map_prod_eq_prod_map_map Z i,
   s3_ak h c,h.2.2.2.2.1 x y c.1 l g.2,integral_prod _ (s3_P n fun _=>s3_ad pa pb _ _),min_eq_left
    l];have z:=s3_ac (sub_nonneg.2 l) pb;dsimp[s3_i]at z;simp[F,s3_F,z,pa.ne',mul_left_comm _ (√_)]
 have L:=s3_G D;let g i w r:=s3_p W V i r w;have k i:=(measurable_pi_lambda _ (L
  i).2.1).aemeasurable (μ:=P);refine s3_j ((s3_0 q q).mono fun⟨⟨s,t⟩,u,v⟩ ⟨⟨S,R⟩,Q,N⟩=>?_)
 let x:=min s u;let y:=min t v;let X:=e+(s-x);let U:=f+(u-x);let A:=X+(t-y);let B:=U+(v-y);
 let C:=A*B/(A+B);have pa:0<X:=(by linarith[min_le_left s u]);have pb:0<U:=(
  by linarith[min_le_right s u]);have:0<A:=(by linarith[min_le_left t v]);have:0<B:=(
  by linarith[min_le_right t v]);have i:=le_min S.1 Q.1;have h:=le_min R.1 N.1
 let F(z:(ℝ->ℝ)×(ℝ->ℝ)):=s3_e e (z.1 s+-z.2 t)*s3_e f (z.1 u+-z.2 v)
 have n:Measurable F:=by dsimp[F,s3_e];fun_prop
 have o j:P[F∘s3_A W V j]=√(e*f/(A*B+(x+y)*(A+B))):=by
  let a:=j.castAdd 2;let b:=j.natAdd 2
  have c:=s3_P (u:=(P.map (g a)).prod (P.map (g b))) n fun _=>s3_ad E K _ _
  dsimp only[comp_def,s3_A];rw[<-integral_map ((k a).prodMk (k b)) (s3_J n),(D.2.2.2.2.indepFun (
   by fin_cases j<;>simp[a,b])).map_prod_eq_prod_map_map (k a) (k b),integral_prod_symm _ c,
   integral_map (k b) c.integral_prod_right.1]
  simp_rw[g,fun r=>integral_map (k a) (s3_J (f:=(F ⟨·,r⟩)) (by fun_prop)),F,m (L _) S Q E K,s3_F]
  rw[integral_integral_swap];swap
  · exact s3_P (by have:=(L b).2.1;dsimp[uncurry,s3_e];fun_prop) fun _=>s3_ad pa pb _ _
  rw[s3_j (s3_g fun z=>((s3_j (s3_g fun _=>by simp only[s3_e];congr 1<;>congr 3<;>ring)).trans (m (L
   b) R N pa pb (-z) (-z))).trans (congrArg (_*·) ((s3_j (s3_g fun _=>show _=s3_e C _ by
    simp only[s3_e,<-exp_add];congr 1;dsimp[C,A,B,y]at *;field_simp;ring)).trans (s3_ac h (by
     positivity) (-z))))),
   s3_F,s3_F,show∫z,s3_e _ (-z)∂_=_ by simpa[s3_e]using s3_ac i (by positivity:0<C+y) 0]
  dsimp[C,A,B,X,U,x,y]at *;simp_rw[<-mul_assoc];repeat rw[<-sqrt_mul (by positivity)]
  exact congrArg sqrt (by field_simp;ring)
 dsimp only;rw[s3_j (s3_g fun w=>show _=(2*π*e)⁻¹*(2*π*f)⁻¹*(F (s3_A W V 0 w)*F (s3_A W V 1 w))by
  simp[s3_n,s3_o,d S,d R,d Q,d N,s3_az,F,s3_A,s3_p,sub_eq_add_neg];ring),s3_F,s3_aA D n n,o 0,o 1,
  mul_self_sqrt (by positivity)];dsimp[s3_E];rw[show(s+t+e)*(u+v+f)-(x+y)^2=A*B+(x+y)*(A+B)by ring];
 field_simp
private theorem s3_shifted_box_heat_le {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} (hW : IsIndepPlanarBMs W W' P)
    {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hε : 0 < ε)
    {g g' : ℝ → ℝ × ℝ} (hg : ContinuousOn g (Set.Icc 0 1))
    (hg' : ContinuousOn g' (Set.Icc 0 1)) :
    ∫⁻ ω, ENNReal.ofReal (∫ s in Set.Icc (0 : ℝ) τ, ∫ t in Set.Icc (0 : ℝ) τ,
      planarHeatKernel ε ((W s ω).1 + (g s).1, (W s ω).2 + (g s).2)
        ((W' t ω).1 + (g' t).1, (W' t ω).2 + (g' t).2)) ∂P ≤ ENNReal.ofReal τ := by
 have:=hW.1.1;have:Fact (volume (Icc 0 τ) < ∞):=⟨measure_Icc_lt_top⟩;have d:=(s3_T ε).2 hε
 have n{f:ℝ->ℝ×ℝ}(h:ContinuousOn f s3_c):=(h.comp_continuous (by unfold s3_I;fun_prop) fun x=>(s3_H
  x).1).measurable
 let F(r:(ℝ×ℝ)×Ω):=s3_x ε ((s3_o W W' r).1+(g (s3_I r.1.1)-g' (s3_I r.1.2))) (s3_o W W' r).2
 have o:=(s3_1 hW).1;have e:=(s3_T ε).1.measurable.comp ((o.fst.add (((n hg).comp
  measurable_fst.fst).sub ((n hg').comp measurable_fst.snd))).prodMk o.snd)
 have i{s}(h:s∈Icc 0 τ):s∈s3_c:=⟨h.1,h.2.trans hτ1⟩;have c{s} h:=(s3_H s).2 (i h)
 let h x:=s3_b 2⁻¹*s3_w x;have l:=s3_Z.const_mul (s3_b 2⁻¹);refine((lintegral_congr fun w=>
  let m:=s3_P (f:=fun p=>F (p,w)) (e.comp measurable_prodMk_right) fun _=>d _ _;(congrArg s3_b ((
   setIntegral_congr_fun s3_R fun _ a=>setIntegral_congr_fun s3_R fun _ b=>
   show _=F ((_,_),w)by
    simp only[F,s3_x,s3_o,c a,c b,planarHeatKernel,Prod.fst_add,Prod.snd_add,fst_sub,snd_sub];congr
     3;ring).trans
   (integral_prod _ m).symm)).trans (s3_ag m fun _=>(d _ _).1)).trans
  (lintegral_lintegral_swap (f:=fun w p=>s3_b (F (p,w))) (e.comp
   measurable_swap).ennreal_ofReal.aemeasurable)).trans_le ?_
 refine(lintegral_mono_ae ((s3_0 (s3_ae τ) (s3_ae τ)).mono fun z ⟨⟨k,a⟩,j,b⟩=>show∫⁻w,s3_b (F (z,
  w))∂P≤h z.1*h z.2 by
  rcases z with⟨s,t⟩;dsimp at *;have p:s∈Icc 0 τ:=⟨k.le,a.le⟩;have q:t∈Icc 0 τ:=⟨j.le,b.le⟩;rw[<-
   s3_ag (f:=fun w=>F ((s,t),w)) (s3_P (e.comp measurable_prodMk_left) fun _=>d _ _) fun _=>(d _
   _).1,(s3_j (s3_g fun _=>by simp[F,s3_o,c p,c q])).trans (s3_ay hW (i p) (i q) hε (g s-g' t))]
  exact(s3_B ((mul_le_of_le_one_right (by positivity) (s3_ad (by positivity) (by positivity) _
   _).2).trans (inv_anti₀ (by positivity) (by
    nlinarith[sq_nonneg (√s-√t),sq_sqrt k.le,sq_sqrt j.le,two_le_pi]:2*√s*(2*√t)≤_)))).trans_eq (
    by simp[h,s3_w,s3_b,ofReal_mul,inv_nonneg.2,sqrt_nonneg,mul_assoc];ring))).trans_eq ?_
 rw[lintegral_prod_mul l.aemeasurable l.aemeasurable,lintegral_const_mul _ s3_Z,s3_an hτ0.le,s3_b,<-
  ofReal_mul (by norm_num)];simp[<-ofReal_mul (sqrt_nonneg τ),hτ0.le]
private theorem s3_exists_intersectionLocalTime {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ}
    (hW : IsIndepPlanarBMs W W' P) :
    ∃ J : Ω → ℝ, IsIntersectionLocalTime W W' P J := by
 have:=hW.1.1;obtain⟨i1,i2,o,F⟩:=s3_y;let N:=𝓝[>](0:ℝ);have:N.NeBot:=nhdsWithin_Ioi_neBot le_rfl;
 let M:=s3_h.prod s3_h;let h(p:ℝ×ℝ):=s3_w (min p.1 p.2 *|p.1-p.2|);have L:Measurable h:=s3_Z.comp (
 by fun_prop);have Y:∫⁻p,h p∂s3_h < ∞:=by
  let k(p:ℝ×ℝ):=s3_w p.1*s3_c.indicator s3_w |p.2+-p.1|
  have G:s3_f k:=(s3_Z.comp measurable_fst).mul (s3_2.1.comp (by fun_prop))
  have V:=(o▸lintegral_prod _ G.aemeasurable).trans_lt ((lintegral_mono fun x=>(lintegral_const_mul
   _ (s3_2.1.comp (by fun_prop))).trans_le (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans
    (s3_2.2 (-x))) _)).trans_lt ((lintegral_mul_const _ s3_Z).trans_lt (mul_lt_top (
    by simp[s3_v,s3_c,s3_an zero_le_one,s3_b]) ofReal_lt_top)))
  refine(lintegral_mono_ae (F.mono fun⟨x,y⟩ ⟨a,b⟩=>show _≤k _+k (y,x)by
   have d:|x-y|∈s3_c:=⟨abs_nonneg _,abs_le.2 ⟨by linarith[a.1,b.2],by linarith[a.2,b.1]⟩⟩;simp only[
    h,k,s3_w,s3_b,sqrt_mul (lt_min a.1 b.1).le,mul_inv,ofReal_mul (by positivity:0≤(√_)⁻¹),<-
    sub_eq_add_neg,abs_sub_comm y,indicator_of_mem d]
   rcases le_total x y with l|l<;>simp[l])).trans_lt ((lintegral_add_left G _).trans_lt (
   add_lt_top.2 ⟨V,(o▸measurePreserving_swap.lintegral_comp G).trans_lt V⟩))
 have T x:∀ᵐy∂s3_v,x≠y:=ae_restrict_of_ae (by simp[ae_iff])
 have C:∀ᵐq∂M,(∀{e f},0≤e->0≤ f->0<s3_E e f q∧s3_E e f q≤s3_E 0 0 q) ∧s3_b (s3_E 0 0 q)≤h (q.1.1,
  q.2.1)*h (q.1.2,q.2.2):=((s3_0 F F).and ((ae_prod_iff_ae_ae (p:=fun q:(ℝ×ℝ)×ℝ×ℝ=>q.1.1≠q.2.1∧
  q.1.2≠q.2.2) ((isOpen_ne_fun (by fun_prop) (by fun_prop)).inter (isOpen_ne_fun (by fun_prop) (by
   fun_prop))).measurableSet).2 (s3_g fun x=>o▸s3_0 (T x.1) (T x.2)))).mono fun⟨⟨s,t⟩,u,v⟩ ⟨⟨⟨a,b⟩,
   c,d⟩,m,n⟩=>by
   have U{x y:ℝ}(p:0<x)(q:0<y)(z:x≠y):=And.intro (mul_pos (lt_min p q) (abs_pos.2 (sub_ne_zero.2
    z))) (show x*y=min x y^2+min x y*|x-y| by
     rcases le_total x y with l|l<;>[rw[min_eq_left l,abs_of_nonpos (by linarith)];rw[min_eq_right
      l,abs_of_nonneg (by linarith)]]<;>ring);obtain⟨S,i⟩:=U a.1 c.1 m;obtain⟨R,g⟩:=U b.1 d.1 n
   let E:=min s u *|s-u|;let D:=min t v *|t-v|;let z:=(s+t)*(u+v)-(min s u+min t v)^2;have:E+D≤z:=by
    nlinarith[i,g,mul_le_mul (min_le_left s u) (min_le_right t v) (le_min b.1.le d.1.le) a.1.le,
     mul_le_mul (min_le_right s u) (min_le_left t v) (le_min b.1.le d.1.le) c.1.le]
   have i:0<(2*π)^2:=(by positivity);refine⟨fun{e f} g
    r=>have:0≤e*(u+v)+f*(s+t+e):=by nlinarith[a.1,b.1,c.1,d.1,mul_nonneg g r]
    ⟨inv_pos.2 (mul_pos i (by dsimp only;linarith)),inv_anti₀ (mul_pos i (by linarith)) (s3_u (
     by dsimp only;linarith) i.le)⟩, ?_⟩
   have a:=mul_le_mul (by nlinarith[two_le_pi]:4≤(2*π)^2) this (add_nonneg S.le R.le) i.le;dsimp[
    s3_E,h,s3_w,s3_b,E,D,z]at *;rw[<-ofReal_mul (by positivity),<-mul_inv];exact s3_B (inv_anti₀ (
    by positivity) (by nlinarith[a,sq_nonneg (√E-√D),sq_sqrt S.le,sq_sqrt R.le]))
 have X(e f:ℝ):=s3_J (u:=M) (f:=s3_E e f) (by unfold s3_E;fun_prop);have K:Ioi (0:ℝ)∈N:=
  self_mem_nhdsWithin;have i:=prod_mem_prod K K
 have H:Tendsto (fun p:ℝ×ℝ=>M[s3_E p.1 p.2]) (N×ˢN) (𝓝 _):=
  tendsto_integral_filter_of_dominated_convergence (s3_E 0 0) (s3_g fun _=>X _ _) (eventually_of_mem
   i fun _⟨g,r⟩=>C.mono fun _ q=>(norm_of_nonneg (q.1 g.le r.le).1.le).trans_le (q.1 g.le r.le).2)
   ⟨X 0 0,(hasFiniteIntegral_iff_ofReal (C.mono fun _ q=>(q.1 le_rfl le_rfl).1.le)).2 ((
    lintegral_mono_ae (C.mono fun _ q=>q.2)).trans_lt (by
     have j:=(L.lintegral_prod_right' (ν:=s3_v)).aemeasurable (μ:=s3_v)
     have a b:AEMeasurable (h ⟨b, ·⟩) s3_v:=(L.comp (by fun_prop)).aemeasurable;rw[lintegral_prod _
      (by fun_prop)];simp_rw[o,fun p:ℝ×ℝ=>lintegral_prod_mul (a p.1) (a p.2)];rw[lintegral_prod_mul
      j j,<-lintegral_prod _ L.aemeasurable,<-o];exact mul_lt_top Y Y))⟩
   (C.mono fun z q=>(show ContinuousAt (fun p:ℝ×ℝ=>s3_E p.1 p.2 z) 0 from(Continuous.continuousAt (
    by fun_prop)).inv₀ (inv_pos.1 (q.1 le_rfl le_rfl).1).ne').tendsto.mono_left (
     by rw[<-nhdsWithin_prod_eq];exact nhdsWithin_le_nhds));let j:=@s3_6 _ _ _ _ _ hW;
 let f e:Lp ℝ 2 P:=if q:0<e then(j q).2.1.toLp _ else 0;have Q:=((H.comp (tendsto_fst.prodMk
  tendsto_fst)).add (H.comp (tendsto_snd.prodMk tendsto_snd))).sub (H.const_mul 2);rw[<-two_mul,
  sub_self]at Q;obtain⟨J,b⟩:=(cauchy_map_iff_exists_tendsto (f:=f)).1 (cauchy_map_iff'.2 (
  uniformity_basis_dist.tendsto_right_iff.2 fun c Z=>
  (((tendsto_order.1 Q).2 _ (sq_pos_of_pos Z)).and i).mono fun⟨e,d⟩ ⟨u,(g:0<e),(r:0<d)⟩=>by
   dsimp[f];rw[dist_eq_norm,dif_pos g,dif_pos r,<-toLp_sub,(s3_L _).2,sqrt_lt' Z,sub_eq_add_neg,
    s3_aE (j g).2.1 (j r).2.1.neg];simpa[sub_eq_add_neg,s3_d,sq,integral_neg,(j g).2.2.2.2 g,(j
    g).2.2.2.2 r,(j r).2.2.2.2 r]using u));have m:=Lp.memLp J;
 have a:Tendsto (fun e=>s3_d P (s3_5 W W' e-J)) N (𝓝 0):=(
  by simpa using(tendsto_iff_norm_sub_tendsto_zero.1 b).pow 2:Tendsto _ N _).congr' (
   eventually_of_mem K fun e (q:0<e)=>by
    dsimp[f];rw[dif_pos q,<-(s3_L ((j q).2.1.sub m)).1,toLp_sub,Lp.toLp_coeFn];exact m)
 obtain⟨_,_,b⟩:=(s3_U (fun k=>(j (s3_C.1 k)).2.1) ⟨m,a.comp s3_C.2⟩).2.1.exists_seq_tendsto_ae;exact
  ⟨J,m,b.mono fun w q=>ge_of_tendsto' q fun _=>(j (s3_C.1 _)).2.2.1 w,a⟩
section
open intervalIntegral
private theorem s3_intersectionLocalTime_props {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hJ : IsIntersectionLocalTime W W' P J) :
    (∀ J' : Ω → ℝ, IsIntersectionLocalTime W W' P J' → J =ᵐ[P] J') ∧
    (∫ ω, J ω ∂P = Real.log 2 / Real.pi) := by
 have:=hW.1.1;have c:=s3_U (fun k=>(s3_6 hW (s3_C.1 k)).2.1) ⟨hJ.1,hJ.2.2.comp s3_C.2⟩;refine⟨fun _
  h=>c.1 _ ⟨h.1,h.2.2.comp s3_C.2⟩,tendsto_nhds_unique c.2.2.1 ?_⟩
 let g x:=x*log x-x;let G e:=(2*π)⁻¹*(g (2+e)-2*g (1+e)+g e);have:=continuous_mul_log;rw[(
  by simp[G,g];ring:log 2/π=G 0)];refine(((by fun_prop:Continuous G).continuousAt.mono_left
  nhdsWithin_le_nhds).comp s3_C.2).congr fun k=>?_
 let e:ℝ:=2⁻¹^k;have f d:IntervalIntegrable _ _ 0 1:=(by
  simpa using(intervalIntegrable_log' (a:=d) (b:=1+d)).comp_add_right d);dsimp only[comp_def];rw[(
  s3_6 hW (s3_C.1 k)).2.2.2.1];simp only[s3_c,<-restrict_congr_set Ioc_ae_eq_Icc,<-integral_of_le
  zero_le_one,mul_inv,intervalIntegral.integral_const_mul];rw[integral_congr fun s m=>by
  have p:0<s+e:=add_pos_of_nonneg_of_pos (by simpa using m.1) (s3_C.1 k);exact(integral_congr fun t
   _=>congrArg (·⁻¹) (by ring:_=t+(s+e))).trans ((integral_comp_add_right (·⁻¹) (s+e)).trans (by
    rw[zero_add,add_left_comm,integral_inv_of_pos p (by linarith),log_div (by linarith) p.ne'])),
  integral_sub (f _) (f _)];simp only[integral_comp_add_right log,G,g,zero_add,integral_log,(
  by ring:1+(1+e)=2+e)];ring
end
private theorem s3_aC {S g X J}:s3_k W V P->s3_4 S W V P g->s3_Q P atTop g X->s3_aj W V P J->∀L,
 let h u:=charFunDual u L;
  let U k(n:ℕ) d:=(S n d,(2^n)⁻¹^2*∑j:Fin (2^n),∑r:Fin (2^n),s3_x (2⁻¹^k) (s3_t false j d) (s3_t
   true r d));let f k:=h (P.map fun w=>(X w,s3_5 W V (2⁻¹^k) w));Tendsto f atTop (𝓝 (h (P.map fun
    w=>(X w,J w))))∧∀k,Tendsto (fun n=>h ((Measure.pi fun _=>s3_i (2^n)⁻¹).map (U k n))) atTop (𝓝 (f
     k)):=fun i q K H L=>by
 intro h U _;have:=i.1.1;have:=s3_y.2.1;have E k:=s3_6 i (s3_C.1 k)
 have c:Continuous fun x=>Complex.exp (L x*.I):=(by fun_prop);have y{v}:=c.aestronglyMeasurable (μ:=
  v)
 have t {F:ℕ->O->ℝ×ℝ} {Z} (m:∀n,AEMeasurable (F n) P) (sb:∀{s},Tendsto s atTop atTop->∃u:ℕ->ℕ,∀ᵐw∂P,
  Tendsto (fun n=>F (s (u n)) w) atTop (𝓝 (Z w))):Tendsto (fun n=>h (P.map (F n))) atTop (𝓝 (h (
  P.map Z))):=tendsto_of_subseq_tendsto fun _ e=>(sb e).imp fun _ l=>by
   simp_rw[h,charFunDual_apply,fun n=>integral_map (m _) y,integral_map (
    aemeasurable_of_tendsto_metrizable_ae _ (fun _=>m _) l) y];exact
    tendsto_integral_of_dominated_convergence _ (fun _=>y.comp_aemeasurable (m _)) (integrable_const
    1) (fun _=>s3_g fun _=>by simp[Complex.norm_exp]) (l.mono fun _=>(c.tendsto _).comp)
 refine⟨t (fun k=>K.1.aemeasurable.prodMk (E k).2.1.aemeasurable) fun e=>((s3_U (fun k=>(E k).2.1) ⟨
  H.1,H.2.2.comp s3_C.2⟩).2.1.comp e).exists_seq_tendsto_ae.imp fun _ h=>h.2.mono fun
   _=>tendsto_const_nhds.prodMk_nhds,fun k=>?_⟩
 obtain⟨_,C,D,_⟩:=s3_1 i;obtain⟨o,N⟩:=s3_T (2⁻¹^k);have p:=s3_av i;have M:=N (s3_C.1 k)
 have G n:s3_f (U k n):=(q n).1.prodMk ((measurable_sum _ fun _ _=>measurable_sum _ fun _ _=>(s3_al
  o.measurable).1).const_mul _);have Q:=(ae_all_iff.2 (s3_as i)).mono fun w z=>show Tendsto (fun
  n=>(U k n _).2) _ (𝓝 _)from(E k).1 w▸(tendsto_integral_of_dominated_convergence _ (fun n=>s3_J ((
   o.measurable.comp (C n)).comp measurable_prodMk_right)) (integrable_const _) (fun _=>s3_g fun
   _=>(norm_of_nonneg (M _ _).1).trans_le (M _ _).2) (s3_y.2.2.2.mono fun _⟨a,b⟩=>(o.tendsto _).comp
   (D a b w))).congr fun n=>(s3_au n fun j r=>s3_x _ (W (s3_a n j) w) (V (s3_a n r) w)).2.trans (
    by simp_rw[<-s3_X,<-fun j:Fin _=>(z n j.2.le).1,<-fun r:Fin _=>(z n r.2.le).2];rfl);exact(t (fun
  n=>((G n).comp (p n).1).aemeasurable) fun e=>(((s3_U (fun n=>(q n).2.1) K).2.1.congr (fun n=>(q
  n).2.2.symm) .rfl).comp e).exists_seq_tendsto_ae.imp fun _⟨l,x⟩=>(x.and Q).mono fun _⟨a,
   b⟩=>a.prodMk_nhds (b.comp (e.comp l.tendsto_atTop))).congr
  fun n=>by rw[<-(p n).2.2.2,Measure.map_map (G n) (p n).1]
end
private theorem s3_ap {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]:∀{d:Measure A}{c:Measure
 B}{W1 W1' W2 W2' I1 J1 I2 J2 S g1 g2},s3_k W1 W1' d->s3_k W2 W2' c->s3_4 S W1 W1' d g1->s3_4 S W2
  W2' c g2->s3_Q d atTop g1 I1->s3_Q c atTop g2 I2->s3_aj W1 W1' d J1->s3_aj W2 W2' c J2->d.map (fun
 w=>(I1 w,J1 w))=c.map (fun w=>(I2 w,J2 w)):=fun f e h g m l j i=>have:=f.1.1;have:=e.1.1;
 let a:=s3_aC f h m j;let b:=s3_aC e g l i;ext_of_charFunDual (funext fun L=>tendsto_nhds_unique (a
  L).1 ((b L).1.congr fun k=>congrArg (charFunDual · L) (ext_of_charFunDual (funext fun
  R=>tendsto_nhds_unique ((b R).2 k) ((a R).2 k)))))
private theorem s3_joint_law_eq {Ω1 Ω2 : Type*} [MeasurableSpace Ω1] [MeasurableSpace Ω2]
    {P1 : MeasureTheory.Measure Ω1} {P2 : MeasureTheory.Measure Ω2}
    {W1 W1' : ℝ → Ω1 → ℝ × ℝ} {W2 W2' : ℝ → Ω2 → ℝ × ℝ}
    {I1 J1 : Ω1 → ℝ} {I2 J2 : Ω2 → ℝ}
    (hW1 : IsIndepPlanarBMs W1 W1' P1) (hI1 : IsDoubleLogIntegral W1 W1' P1 I1)
    (hJ1 : IsIntersectionLocalTime W1 W1' P1 J1)
    (hW2 : IsIndepPlanarBMs W2 W2' P2) (hI2 : IsDoubleLogIntegral W2 W2' P2 I2)
    (hJ2 : IsIntersectionLocalTime W2 W2' P2 J2) :
    P1.map (fun ω => (I1 ω, J1 ω)) = P2.map (fun ω => (I2 ω, J2 ω)) :=
 s3_ap hW1 hW2 (s3_K hW1 false).1 (s3_K hW2 false).1 hI1 hI2 hJ1 hJ2
private theorem s3_joint_law_raw_eq {Ω1 Ω2 : Type*} [MeasurableSpace Ω1] [MeasurableSpace Ω2]
    {P1 : MeasureTheory.Measure Ω1} {P2 : MeasureTheory.Measure Ω2}
    {W1 W1' : ℝ → Ω1 → ℝ × ℝ} {W2 W2' : ℝ → Ω2 → ℝ × ℝ}
    {I1 J1 : Ω1 → ℝ} {I2 J2 : Ω2 → ℝ}
    (hW1 : IsIndepPlanarBMs W1 W1' P1) (hI1 : IsDoubleRawLogIntegral W1 W1' P1 I1)
    (hJ1 : IsIntersectionLocalTime W1 W1' P1 J1)
    (hW2 : IsIndepPlanarBMs W2 W2' P2) (hI2 : IsDoubleRawLogIntegral W2 W2' P2 I2)
    (hJ2 : IsIntersectionLocalTime W2 W2' P2 J2) :
    P1.map (fun ω => (I1 ω, J1 ω)) = P2.map (fun ω => (I2 ω, J2 ω)) :=
 s3_ap hW1 hW2 (s3_K hW1 true).1 (s3_K hW2 true).1 hI1 hI2 hJ1 hJ2
private theorem s3_joint_law_amperean_eq {Ω1 Ω2 : Type*}
    [MeasurableSpace Ω1] [MeasurableSpace Ω2]
    {P1 : MeasureTheory.Measure Ω1} {P2 : MeasureTheory.Measure Ω2}
    {W1 W1' : ℝ → Ω1 → ℝ × ℝ} {W2 W2' : ℝ → Ω2 → ℝ × ℝ}
    {I1 J1 : Ω1 → ℝ} {I2 J2 : Ω2 → ℝ}
    (hW1 : IsIndepPlanarBMs W1 W1' P1) (hI1 : IsMutualAmpereanIto W1 W1' P1 I1)
    (hJ1 : IsIntersectionLocalTime W1 W1' P1 J1)
    (hW2 : IsIndepPlanarBMs W2 W2' P2) (hI2 : IsMutualAmpereanIto W2 W2' P2 I2)
    (hJ2 : IsIntersectionLocalTime W2 W2' P2 J2) :
    P1.map (fun ω => (I1 ω, J1 ω)) = P2.map (fun ω => (I2 ω, J2 ω)) :=
 s3_ap hW1 hW2 (s3_7 hW1).1 (s3_7 hW2).1 hI1 hI2 hJ1 hJ2
private theorem s3_shifted_doubleSum_l2 {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} (hW : IsIndepPlanarBMs W W' P) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n : ℕ) (g g' : ℝ → ℝ × ℝ) (B : ℝ), 1 ≤ B →
      g 0 = (0, 0) → g' 0 = (0, 0) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, euclidDist (g s) (g' t) ≤ B) →
      let Wg : ℝ → Ω → ℝ × ℝ := fun s ω => ((W s ω).1 + (g s).1, (W s ω).2 + (g s).2)
      let W'g : ℝ → Ω → ℝ × ℝ := fun t ω => ((W' t ω).1 + (g' t).1, (W' t ω).2 + (g' t).2)
      let dsum1 : (ℝ × ℝ → ℝ × ℝ → ℝ) → Ω → ℝ := fun K ω =>
        ∑ j ∈ Finset.range (2 ^ n), ∑ k ∈ Finset.range (2 ^ n),
          K (Wg ((j : ℝ) / (2 : ℝ) ^ n) ω) (W'g ((k : ℝ) / (2 : ℝ) ^ n) ω) *
            ((g (((j : ℝ) + 1) / (2 : ℝ) ^ n)).1 - (g ((j : ℝ) / (2 : ℝ) ^ n)).1) *
            ((g' (((k : ℝ) + 1) / (2 : ℝ) ^ n)).1 - (g' ((k : ℝ) / (2 : ℝ) ^ n)).1)
      let dsum2 : (ℝ × ℝ → ℝ × ℝ → ℝ) → Ω → ℝ := fun K ω =>
        ∑ j ∈ Finset.range (2 ^ n), ∑ k ∈ Finset.range (2 ^ n),
          K (Wg ((j : ℝ) / (2 : ℝ) ^ n) ω) (W'g ((k : ℝ) / (2 : ℝ) ^ n) ω) *
            ((g (((j : ℝ) + 1) / (2 : ℝ) ^ n)).2 - (g ((j : ℝ) / (2 : ℝ) ^ n)).2) *
            ((g' (((k : ℝ) + 1) / (2 : ℝ) ^ n)).2 - (g' ((k : ℝ) / (2 : ℝ) ^ n)).2)
      let Eg1 : ℝ := (2 : ℝ) ^ n * ∑ j ∈ Finset.range (2 ^ n),
        ((g (((j : ℝ) + 1) / (2 : ℝ) ^ n)).1 - (g ((j : ℝ) / (2 : ℝ) ^ n)).1) ^ 2
      let Eg'1 : ℝ := (2 : ℝ) ^ n * ∑ k ∈ Finset.range (2 ^ n),
        ((g' (((k : ℝ) + 1) / (2 : ℝ) ^ n)).1 - (g' ((k : ℝ) / (2 : ℝ) ^ n)).1) ^ 2
      let Eg2 : ℝ := (2 : ℝ) ^ n * ∑ j ∈ Finset.range (2 ^ n),
        ((g (((j : ℝ) + 1) / (2 : ℝ) ^ n)).2 - (g ((j : ℝ) / (2 : ℝ) ^ n)).2) ^ 2
      let Eg'2 : ℝ := (2 : ℝ) ^ n * ∑ k ∈ Finset.range (2 ^ n),
        ((g' (((k : ℝ) + 1) / (2 : ℝ) ^ n)).2 - (g' ((k : ℝ) / (2 : ℝ) ^ n)).2) ^ 2
      (MeasureTheory.MemLp (fun ω => dyadicDoubleSum logPlusInv Wg W'g n ω - dsum1 logPlusInv ω)
        2 P ∧
        ∫ ω, (dyadicDoubleSum logPlusInv Wg W'g n ω - dsum1 logPlusInv ω) ^ 2 ∂P ≤
          C0 * (1 + Eg1 + Eg'1)) ∧
      (MeasureTheory.MemLp
        (fun ω => dyadicDoubleSumSecond logPlusInv Wg W'g n ω - dsum2 logPlusInv ω) 2 P ∧
        ∫ ω, (dyadicDoubleSumSecond logPlusInv Wg W'g n ω - dsum2 logPlusInv ω) ^ 2 ∂P ≤
          C0 * (1 + Eg2 + Eg'2)) ∧
      (MeasureTheory.MemLp (fun ω => dyadicDoubleSum logInv Wg W'g n ω - dsum1 logInv ω) 2 P ∧
        ∫ ω, (dyadicDoubleSum logInv Wg W'g n ω - dsum1 logInv ω) ^ 2 ∂P ≤
          C0 * (1 + Real.log B) ^ 2 * (1 + Eg1 + Eg'1)) ∧
      (∀ (s t : ℝ) (Δ : ℝ × ℝ), s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
        0 < s + t → euclidDist Δ (0, 0) ≤ B →
        (MeasureTheory.MemLp
          (fun ω => logPlusInv ((W s ω).1 + Δ.1, (W s ω).2 + Δ.2) (W' t ω)) 2 P ∧
          ∫ ω, (logPlusInv ((W s ω).1 + Δ.1, (W s ω).2 + Δ.2) (W' t ω)) ^ 2 ∂P ≤
            C0 * (s + t) ^ (-(1 / 2 : ℝ))) ∧
        (MeasureTheory.MemLp
          (fun ω => logInv ((W s ω).1 + Δ.1, (W s ω).2 + Δ.2) (W' t ω)) 2 P ∧
          ∫ ω, (logInv ((W s ω).1 + Δ.1, (W s ω).2 + Δ.2) (W' t ω)) ^ 2 ∂P ≤
            C0 * (1 + Real.log B) ^ 2 * (s + t) ^ (-(1 / 2 : ℝ)))) := by
 refine⟨6144,by norm_num,fun n g g' B hB g0 v gb=>?_⟩
 have:=hW.1.1;let T:=s3_a n;let d(f:ℝ->ℝ×ℝ) j:=(f (T (j+1))).1-(f (T j)).1
 let E f:=2^n*∑j∈range (2^n),d f j^2;have Q {Y Z} (h:s3_k Y Z P) {p q:ℝ->ℝ×ℝ} (p0:p 0=0) (q0:q 0=0)
  (pb:∀s∈s3_c,∀t∈s3_c,euclidDist (p s) (q t)≤B) (b:Bool):=by
  let K:=s3_r b;let c:=bif b then 1+log B else 1;let M:=512*c^2;have C:0≤M:=(by positivity)
  let U:=s3_D Y Z n;have R:=s3_as h n
  let H(j k:Fin (2^n))(x:Fin 4×Fin (2^n)->ℝ):=K (s3_t false j x+p (T j)) (s3_t true k x+q (T k))
  let G u(k j:Fin (2^n)):=bif u then H k j else H j k
  have i j k:=@s3_al (fun z w=>K (z+p (T j)) (w+q (T k)))
   ((s3_Y.1 b).comp ((measurable_add_const _).prodMap (measurable_add_const _))) n j k
  let Y' s w:=Y s w+p s;let Z' t w:=Z t w+q t
  have o(j k:Fin (2^n)):MemLp (H j k∘U) 2 P∧s3_d P (H j k∘U)≤M*s3_M n (j+k):=if z:j.1+k.1=0 then by
   cases b<;>simp[comp_def,add_eq_zero.1 z,H,s3_t,s3_V,K,s3_r,T,s3_a,p0,q0,s3_d,s3_M,C,s3_l,
    logPlusInv,logInv,euclidDist]
   else
    let a:H j k∘U=ᵐ[P]fun w=>K (Y' (T j) w) (Z' (T k) w):=R.mono fun _ e=>by
     dsimp[H];rw[(e j.2.le).1,(e k.2.le).2]
    have N:=s3_N j.2.le;have L:=s3_N k.2.le;
     let⟨l,r⟩:=(s3_af h b N L (s3_ah z).2 hB _ _ (pb _ N _ L)).2
    ⟨l.ae_eq a.symm,(s3_j (a.mono fun _=>congrArg (·^2))).trans_le (r.trans (s3_u ((s3_ah z).1▸
     le_max_right ..) C))⟩
  have y u(k:Fin (2^n)):(2^n)⁻¹*∑j,s3_d P (G u k j∘U)≤4*M:=(s3_u (sum_le_sum fun(j:Fin _) _=>show _≤
   M*s3_M n (j+k)by cases u;exacts[(o j k).2,add_comm k.1 j.1▸(o k j).2]) (inv_pos.2 s3_z).le).trans
    (by rw[<-mul_sum,s3_X fun j=>s3_M n (j+k),mul_left_comm];linarith[s3_u (s3_aw n k) C])
  obtain⟨J,_,C⟩:=s3_aB h H fun j k=>⟨(i _ _).1,(o j k).1,(i _ _).2⟩
  let S u f w:=∑k:Fin (2^n),d f k*∑j,G u k j (U w)*U w (bif u then 2 else 0,j)
  have a u f:MemLp (S u f) 2 P∧s3_d P (S u f)≤4*M*E f:=by
   have r k:=s3_ao h (bif u then 2 else 0) (G u k) fun j=>by
    cases u;exacts[⟨(i j k).1,(o j k).1,(i j k).2 false⟩,⟨(i k j).1,(o k j).1,(i k j).2 true⟩]
   have m:=memLp_finsetSum univ fun k _=>(r k).1.const_mul (d f k)
   refine⟨m,(integral_mono (s3_m m) ((integrable_finsetSum _ fun k _=>s3_m (r k).1).const_mul _) fun
    _=>sum_mul_sq_le_sq_mul_sq univ (fun k:Fin _=>d f k) _).trans ?_⟩
   rw[s3_F,integral_finsetSum _ fun k _=>s3_m (r k).1]
   exact(s3_u (sum_le_sum fun k _=>(r k).2.2.trans_le (y u k)) (by positivity)).trans_eq (by
    simp[E,<-s3_X];ring)
  obtain⟨F,s1⟩:=a false q;obtain⟨D,s2⟩:=a true p
  have a:=R.mono fun w e=>show(∑j,∑k,H j k (U w)*U w (0,j)*U w (2,k))+S false q w+S true p w =s3_s K
   Y' Z' n w - ∑j∈range (2^n),∑k∈range (2^n),K (Y' (T j) w) (Z' (T k) w)*d p j*d q k by
   simp only[S,G,Y',Z',s3_s,dyadicDoubleSum,cond_false,cond_true,<-s3_X,mul_sum]
   rw[sum_comm (f:=fun k j:Fin _=>d q k*_),eq_sub_iff_add_eq]
   simp_rw[<-sum_add_distrib];exact sum_congr rfl fun j _=>sum_congr rfl fun k _=>by
    simp[H,(e j.2.le).1,(e k.2.le).2,d,U,s3_D,s3_p,T,s3_a];ring
  have a2:_≤4*M:=C.trans_le (by
   rw[sq,mul_assoc,mul_sum];simpa[G]using s3_u (sum_le_sum (s:=univ) fun j _=>y true j) (inv_pos.2 (
    @s3_z n)).le);have e{x y z:ℝ}:(x+y+z)^2≤3*(x^2+y^2+z^2):=by
   nlinarith[sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  have X:=(s3_m J).add (s3_m F);have V:=(J.add F).add D;exact And.intro (V.ae_eq a) ((s3_j (a.mono
   fun _ h=>congrArg (·^2) h.symm)).trans_le ((integral_mono (s3_m V) ((X.add (s3_m D)).const_mul 3)
   fun _=>e).trans ((s3_F _ _).trans_le ((s3_u (integral_add X (s3_m D)).le (by norm_num)).trans (
    show _≤6144*c^2*(1+E p+E q)
     by rw[integral_add' (s3_m J) (s3_m F)];dsimp[M,s3_d]at *;linarith)))))
 have a:=Q hW g0 v gb;have i:=a false;have e:=a true;have h:=Q (s3_aH hW) (p:=.swap∘g) (q:=.swap∘g')
  (by simp[g0]) (by simp[v]) (fun s a t b=>by simpa[euclidDist,add_comm]using gb s a t b) false
 simp only[s3_s,s3_r,s3_l,T,s3_a,d,E,Nat.cast_add,Nat.cast_one,one_pow,mul_one,cond_false,cond_true]
  at i e h⊢;have d z w:logPlusInv z.swap w.swap=logPlusInv z w:=(
  by simp[logPlusInv,euclidDist,add_comm]);refine⟨i,
  by simpa[s3_S,dyadicDoubleSum,dyadicDoubleSumSecond,<-swap_add,d,<-mk_add_mk]using h,
  e,fun s t x a c p q=>?_⟩
 have m b:=let⟨l,r⟩:=(s3_af hW b a c p hB x 0 q).2
  And.intro l (r.trans (show _≤6144*_*_ by gcongr;norm_num));simp only[s3_r,s3_l,s3_d,add_zero]at m
 rw[rpow_neg p.le,<-sqrt_eq_rpow];exact⟨by simpa[<-mk_add_mk]using m false,m true⟩
end

private noncomputable def s4_bound (lam : ℝ) : ℝ :=
  let δ : ℝ := (1 - 3 * Real.pi * |lam|) / 2
  Real.exp (4 * lam ^ 2 / δ) * (1 - 9 * Real.pi ^ 2 * lam ^ 2 / (1 - δ)) ^ (-(1 / 4 : ℝ))

section
open MeasureTheory ProbabilityTheory Filter Set Finset
open Real (exp sqrt exp_pos exp_add exp_mul pi_pos sq_sqrt toNNReal norm_of_nonneg dist_eq)
open ENNReal (ofReal ofReal_le_ofReal ofReal_mul ofReal_pos ofReal_ne_top ofReal_lt_top ofReal_zero
  continuous_ofReal measurable_ofReal lintegral_mul_le_Lp_mul_Lq)
variable {O : Type*} [MeasurableSpace O] {P : Measure O} {W W' : ℝ → O → ℝ × ℝ}
private noncomputable def s4_e (x : ℝ) : ENNReal := ofReal (exp x)
private theorem s4_pa {I : Type*} {E : I → Type*} [∀ i, MeasurableSpace (E i)] (i : I) :
    Measurable fun f : ∀ j, E j => f i := measurable_pi_apply i
private theorem s4_pl {A I : Type*} {E : I → Type*} [MeasurableSpace A]
    [∀ i, MeasurableSpace (E i)] {f : A → ∀ i, E i} (h : ∀ i, Measurable fun a => f a i) :
    Measurable f := measurable_pi_lambda f h
private theorem s4_e1 : Measurable s4_e := measurable_ofReal.comp Real.continuous_exp.measurable
private theorem s4_e2 (a b : ℝ) : s4_e (a + b) = s4_e a * s4_e b := by
  rw [s4_e, s4_e, s4_e, exp_add, ofReal_mul (exp_pos _).le]
private theorem s4_e3 {a b : ℝ} (h : a ≤ b) : s4_e a ≤ s4_e b :=
  ofReal_le_ofReal (Real.exp_le_exp.mpr h)
private theorem s4_e4 (x p : ℝ) : s4_e x ^ p = s4_e (x * p) := by
  rw [s4_e, s4_e, ENNReal.ofReal_rpow_of_pos (exp_pos _), exp_mul]
private theorem s4_ms {A ι : Type*} [MeasurableSpace A] (s : Finset ι) {f : ι → A → ℝ} (hf : ∀ i ∈
    s, Measurable (f i)) : Measurable (fun a => ∑ i ∈ s, f i a) := by
  simpa using Finset.measurable_sum s hf
private theorem s4_av {m : ℕ} (c : ℝ) : ((1 : ℝ) / 2 ^ m) * ∑ _ : Fin (2 ^ m), c = c := by simp
private theorem s4_mn {f g : O → ℝ}
    (hm : AEStronglyMeasurable f P) (hg : Integrable g P) (h0 : ∀ w, 0 ≤ f w)
    (h : ∀ w, f w ≤ g w) : Integrable f P ∧ ∫ w, f w ∂P ≤ ∫ w, g w ∂P :=
  have hi := hg.mono' hm (ae_of_all _ fun w => (norm_of_nonneg (h0 w)).trans_le (h w))
  ⟨hi, integral_mono hi hg h⟩
private theorem s4_ib [IsProbabilityMeasure P]
    {f : O → ℝ} (hm : AEStronglyMeasurable f P) {B : ℝ} (h0 : 0 ≤ B) (hb : ∀ w, |f w| ≤ B) :
    Integrable (fun w => f w ^ 2) P ∧ ∫ w, f w ^ 2 ∂P ≤ B ^ 2 := by
  obtain ⟨hi, hl⟩ := s4_mn (hm.pow 2) (integrable_const (B ^ 2)) (fun _ => sq_nonneg _)
    fun _ => sq_le_sq.mpr (by rw [abs_of_nonneg h0]; exact hb _)
  exact ⟨hi, hl.trans_eq (by simp)⟩
private theorem s4_cl {A B : Type*} [MeasurableSpace A] [MeasurableSpace
    B] [IsProbabilityMeasure P] {Z : O → A} {V : O → B} (hZ : Measurable Z) (hV :
    Measurable V) (zv : IndepFun Z V P) {F : A × B → ENNReal} (hF : Measurable F) {C : ENNReal} (hb
    : ∀ z, ∫⁻ w, F (z, V w) ∂P ≤ C) : ∫⁻ w, F (Z w, V w) ∂P ≤ C := by
  rw [← lintegral_map hF (hZ.prodMk hV),
    (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hV.aemeasurable).mp zv,
    lintegral_prod F hF.aemeasurable]
  have : IsProbabilityMeasure (P.map Z) := Measure.isProbabilityMeasure_map hZ.aemeasurable
  exact (lintegral_mono fun z => (lintegral_map
    (hF.comp (measurable_const.prodMk measurable_id)) hV).trans_le (hb z)).trans_eq (by simp)
private theorem s4_ci {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [IsProbabilityMeasure P] {Z : O → A} {V : O → B} (hZ : Measurable Z) (hV :
    Measurable V) (zv : IndepFun Z V P) {F : A × B → ℝ} (hF : Measurable F) (h0 : ∀ p, 0 ≤ F p) {C
    : ℝ} (hC : 0 ≤ C) (hb : ∀ z, Integrable (fun w => F (z, V w)) P ∧ ∫ w, F (z, V w) ∂P ≤ C) :
    Integrable (fun w => F (Z w, V w)) P ∧ ∫ w, F (Z w, V w) ∂P ≤ C := by
  have hl : ∫⁻ w, ofReal (F (Z w, V w)) ∂P ≤ ofReal C := s4_cl hZ hV zv
    (measurable_ofReal.comp hF) fun z => (ofReal_integral_eq_lintegral_ofReal (hb z).1
      (ae_of_all _ fun _ => h0 _)).symm.trans_le (ofReal_le_ofReal (hb z).2)
  have hi : Integrable (fun w => F (Z w, V w)) P := ⟨(hF.comp (hZ.prodMk hV)).aestronglyMeasurable,
    by rw [hasFiniteIntegral_def, lintegral_congr fun _ => Real.enorm_eq_ofReal (h0 _)]
       exact hl.trans_lt ofReal_lt_top⟩
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hC).mp
    ((ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => h0 _)).trans_le hl)⟩
private theorem s4_bp {lam : ℝ} (hl : |lam| < 1 / (3 * Real.pi)) :
    let d : ℝ := (1 - 3 * Real.pi * |lam|) / 2
    0 < d ∧ 0 < 1 - d ∧ 9 * Real.pi ^ 2 * lam ^ 2 / (1 - d) < 1 ∧
      0 < 1 - 9 * Real.pi ^ 2 * lam ^ 2 / (1 - d) ∧ 1 ≤ s4_bound lam := by
  have := pi_pos; have : 0 ≤ 3 * Real.pi * |lam| := by positivity
  have : 3 * Real.pi * |lam| < 1 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 3 * Real.pi)).mp hl]
  set d := (1 - 3 * Real.pi * |lam|) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have d5 : 0 < 1 - d := by dsimp [d]; linarith
  have hr : 9 * Real.pi ^ 2 * lam ^ 2 / (1 - d) < 1 := (div_lt_one d5).mpr (by
    rw [show 9 * Real.pi ^ 2 * lam ^ 2 = (3 * Real.pi * |lam|) ^ 2 by rw [mul_pow, sq_abs]; ring]
    dsimp [d]; nlinarith)
  have : 0 ≤ 9 * Real.pi ^ 2 * lam ^ 2 / (1 - d) := by positivity
  have r9 : 0 < 1 - 9 * Real.pi ^ 2 * lam ^ 2 / (1 - d) := by linarith
  refine ⟨hd, d5, hr, r9, one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) ?_⟩
  rw [Real.rpow_neg r9.le]; exact (one_le_inv₀ (Real.rpow_pos_of_pos r9 _)).mpr
    (Real.rpow_le_one r9.le (by linarith) (by norm_num))
private theorem s4_q3 {g q l w1 w2 w3 : ℝ} (h1 : 0 < w1) (h2 : 0 < w2) (h3 : 0 < w3) (hw : w1 + w2 +
    w3 = 1) : (g - q + l / 2) ^ 2 ≤ g ^ 2 / w1 + q ^ 2 / w2 + l ^ 2 / (4 * w3) := by
  have hid : w1 * w2 * w3 * (g ^ 2 / w1 + q ^ 2 / w2 + l ^ 2 / (4 * w3) - (g - q + l / 2) ^ 2) =
      w3 * (w2 * g + w1 * q) ^ 2 + w2 * (w3 * g - w1 * (l / 2)) ^ 2 +
      w1 * (w3 * q + w2 * (l / 2)) ^ 2 := by
    field_simp; rw [show w3 = 1 - w1 - w2 by linarith]; ring
  nlinarith [show 0 < w1 * w2 * w3 by positivity, show 0 ≤ w1 * w2 * w3 *
    (g ^ 2 / w1 + q ^ 2 / w2 + l ^ 2 / (4 * w3) - (g - q + l / 2) ^ 2) by rw [hid]; positivity]
private theorem s4_gm (v : NNReal) (t : ℝ) : ∫⁻ x, s4_e (t * x) ∂gaussianReal 0 v = s4_e ((v : ℝ) *
    t ^ 2 / 2) := by
  simp_rw [s4_e]; rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t)
    (ae_of_all _ fun _ => (exp_pos _).le)]
  simpa [mgf, s4_e] using congrArg ofReal
    (mgf_gaussianReal (Measure.map_id (μ := gaussianReal 0 v)) t)
private theorem s4_hs [IsProbabilityMeasure P] {Q :
    O → ℝ} (hQ : Measurable Q) {s : ℝ} (hm : ∀ u, ∫⁻ w, s4_e (u * Q w) ∂P ≤ s4_e (s ^ 2 * u ^ 2 /
    2)) {c : ℝ} (hc0 : 0 ≤ c) (hc : 2 * s ^ 2 * c < 1) : ∫⁻ w, s4_e (c * Q w ^ 2) ∂P ≤ ofReal ((1 -
    2 * s ^ 2 * c) ^ (-(1 / 2 : ℝ))) := by
  have pt : ∀ w, s4_e (c * Q w ^ 2) =
      ∫⁻ z, s4_e (sqrt (2 * c) * z * Q w) ∂gaussianReal 0 1 := fun w => by
    have h1 := s4_gm 1 (sqrt (2 * c) * Q w)
    rw [NNReal.coe_one, one_mul, mul_pow, sq_sqrt (by positivity)] at h1
    rw [show 2 * c * Q w ^ 2 / 2 = c * Q w ^ 2 by ring] at h1
    simpa only [mul_assoc, mul_comm (Q w)] using h1.symm
  simp_rw [pt]
  have hpm : Measurable fun p : O × ℝ => s4_e (sqrt (2 * c) * p.2 * Q p.1) :=
    s4_e1.comp ((measurable_const.mul measurable_snd).mul (hQ.comp measurable_fst))
  rw [lintegral_lintegral_swap hpm.aemeasurable]
  set a := s ^ 2 * c; have hb : 0 < (1 - 2 * a) / 2 := by linarith
  have h12 : 0 < 1 - 2 * a := by linarith
  have := pi_pos
  refine (lintegral_mono (g := fun z => s4_e (a * z ^ 2)) fun z =>
    (hm (sqrt (2 * c) * z)).trans_eq (by
      dsimp [a]; rw [s4_e, s4_e]; congr 2; rw [mul_pow, sq_sqrt (by positivity)]
      ring)).trans_eq ?_
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
      (by unfold s4_e; fun_prop)]
  have hf : ∀ x, (gaussianPDF 0 1 * fun x => s4_e (a * x ^ 2)) x =
      ofReal ((sqrt (2 * Real.pi))⁻¹ * exp (-((1 - 2 * a) / 2) * x ^ 2)) := fun x => by
    rw [Pi.mul_apply, s4_e, gaussianPDF_def, ← ofReal_mul (gaussianPDFReal_nonneg 0 1 x),
      gaussianPDFReal_def]; congr 1; simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← exp_add]; congr 2; ring
  simp_rw [hf]
  have hg : Integrable fun x : ℝ => exp (-((1 - 2 * a) / 2) * x ^ 2) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 0)
  rw [← ofReal_integral_eq_lintegral_ofReal (hg.const_mul _)
    (ae_of_all _ fun _ => by positivity), integral_const_mul, integral_gaussian]
  congr 1; rw [show Real.pi / ((1 - 2 * a) / 2) = 2 * Real.pi / (1 - 2 * a) by field_simp,
    Real.sqrt_div (by positivity), div_eq_mul_inv,
    inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (by positivity)).ne', Real.sqrt_eq_rpow,
    ← Real.rpow_neg_one, ← Real.rpow_mul h12.le]; exact congrArg₂ _ (by ring) (by ring)
private noncomputable def s4_gc : ℝ :=
  max (∫ z, (z ^ 2 - 1) ^ 2 ∂gaussianReal 0 1) (∫ z, z ^ 6 ∂gaussianReal 0 1)
private theorem s4_mm {X : O → ℝ} {v : ℝ} (hv : 0 ≤
    v) (x1 : Measurable X) (hX : P.map X = gaussianReal 0 (toNNReal v)) : Integrable (fun w => X w
    ^ 2) P ∧ Integrable (fun w => (X w ^ 2 - v) ^ 2) P ∧ Integrable (fun w => X w ^ 6) P ∧ ∫ w, X w
    ∂P = 0 ∧ ∫ w, X w ^ 2 ∂P = v ∧ ∫ w, (X w ^ 2 - v) ^ 2 ∂P ≤ s4_gc * v ^ 2 ∧ ∫ w, X w ^ 6 ∂P ≤
    s4_gc * v ^ 3 := by
  let g0 := gaussianReal 0 1; set s := sqrt v; have s2 : s ^ 2 = v := sq_sqrt hv
  have mp : P.map X = g0.map (s * ·) := by
    rw [hX, gaussianReal_map_const_mul]; congr 1
    · ring
    · ext; simp [s, sq_sqrt hv, hv]
  have tr : ∀ {f : ℝ → ℝ}, Continuous f → Integrable (fun z => f (s * z)) g0 →
      Integrable (fun w => f (X w)) P ∧ ∫ w, f (X w) ∂P = ∫ z, f (s * z) ∂g0 := fun hf hi =>
    ⟨(integrable_map_measure hf.aestronglyMeasurable x1.aemeasurable).mp
      (mp ▸ (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mpr hi), by
      rw [← integral_map x1.aemeasurable hf.aestronglyMeasurable, mp,
        integral_map (by fun_prop) hf.aestronglyMeasurable]⟩
  have hk : ∀ k : ℕ, k ≠ 0 → Integrable (fun z => z ^ (2 * k)) g0 := fun k _ =>
    ((memLp_id_gaussianReal (μ := 0) (v := 1) ((2 * k : ℕ) : NNReal)).integrable_norm_rpow
      (by positivity) ENNReal.coe_ne_top).congr (ae_of_all _ fun z => by
        dsimp; rw [show (↑(2 * k) : ENNReal).toReal = ((2 * k : ℕ) : ℝ) by simp,
          Real.rpow_natCast, (even_two_mul k).pow_abs])
  have t2 := tr (continuous_pow 2) (((hk 1 one_ne_zero).const_mul v).congr
    (ae_of_all _ fun _ => by dsimp; rw [mul_pow, s2]))
  have t4 := tr (f := fun x => (x ^ 2 - v) ^ 2) (((continuous_pow 2).sub continuous_const).pow 2)
    (((((hk 2 (by norm_num)).sub ((hk 1 one_ne_zero).const_mul 2)).add
      (integrable_const 1)).const_mul (v ^ 2)).congr
      (ae_of_all _ fun _ => by dsimp; rw [mul_pow, s2]; ring))
  have t6 := tr (continuous_pow 6) (((hk 3 (by norm_num)).const_mul (v ^ 3)).congr
    (ae_of_all _ fun _ => by dsimp; rw [mul_pow, show s ^ 6 = (s ^ 2) ^ 3 by ring, s2]))
  refine ⟨t2.1, t4.1, t6.1, ?_, ?_, ?_, ?_⟩
  · rw [← integral_map (f := fun x => x) x1.aemeasurable aestronglyMeasurable_id, hX]
    exact integral_id_gaussianReal
  · have hv1 := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hv1
    simp only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv1
    rw [t2.2]; simp_rw [mul_pow, s2]; rw [integral_const_mul, hv1, mul_one]
  · rw [t4.2]; simp_rw [mul_pow, s2,
      show ∀ z : ℝ, (v * z ^ 2 - v) ^ 2 = v ^ 2 * (z ^ 2 - 1) ^ 2 from fun _ => by ring]
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg v)
  · rw [t6.2]; simp_rw [mul_pow, show s ^ 6 = (s ^ 2) ^ 3 by ring, s2]
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hv 3)
private theorem s4_ip {E : Type*} [MeasurableSpace E]
    [IsProbabilityMeasure P] {U : O → E} (hU : Measurable U) {N : ℕ} {D : Fin N → O → ℝ} (hD : ∀ i,
    Measurable (D i)) (ud : IndepFun U (fun w i => D i w) P) (d3 : iIndepFun D P) (k : Fin N) :
    IndepFun (fun w => (U w, fun i : Fin k.1 => D ⟨i.1, i.2.trans k.2⟩ w)) (D k) P := by
  let Pk : O → Fin k.1 → ℝ := fun w i => D ⟨i.1, i.2.trans k.2⟩ w
  have pk : Measurable Pk := by fun_prop
  have d1 : Measurable fun w i => D i w := by fun_prop
  let S : Finset (Fin N) := univ.filter fun j => j.1 < k.1
  let T : Finset (Fin N) := {k}
  have pd : IndepFun Pk (D k) P :=
    (d3.indepFun_finset S T (by rw [Finset.disjoint_singleton_right]; simp [S]) hD).comp
      (s4_pl fun i : Fin k.1 =>
        s4_pa (⟨⟨i.1, i.2.trans k.2⟩, mem_filter.mpr ⟨mem_univ _, i.2⟩⟩ : S))
      (s4_pa (⟨k, mem_singleton_self k⟩ : T))
  let sp : (Fin N → ℝ) → (Fin k.1 → ℝ) × ℝ := fun d => (fun i => d ⟨i.1, i.2.trans k.2⟩, d k)
  have hsp : Measurable sp := by fun_prop
  have h1 : P.map (fun w => (U w, sp fun i => D i w)) =
      (P.map U).prod ((P.map Pk).prod (P.map (D k))) :=
    ((indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable (hsp.comp d1).aemeasurable).mp
      (ud.comp measurable_id hsp)).trans (congrArg _
      ((indepFun_iff_map_prod_eq_prod_map_map pk.aemeasurable (hD k).aemeasurable).mp pd))
  have h2 : P.map (fun w => (U w, Pk w)) = (P.map U).prod (P.map Pk) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable pk.aemeasurable).mp
      (ud.comp measurable_id (by fun_prop : Measurable fun d : Fin N → ℝ =>
        fun i : Fin k.1 => d ⟨i.1, i.2.trans k.2⟩))
  have : IsProbabilityMeasure (P.map U) := Measure.isProbabilityMeasure_map hU.aemeasurable
  have : IsProbabilityMeasure (P.map Pk) := Measure.isProbabilityMeasure_map pk.aemeasurable
  have : IsProbabilityMeasure (P.map (D k)) := Measure.isProbabilityMeasure_map (hD k).aemeasurable
  have : IsProbabilityMeasure (P.map fun w => (U w, Pk w)) :=
    Measure.isProbabilityMeasure_map (hU.prodMk pk).aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map (hU.prodMk pk).aemeasurable (hD k).aemeasurable]
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  rw [Measure.map_apply (by fun_prop) (hA.prod hB)]
  let Q : Set (E × (Fin k.1 → ℝ) × ℝ) := {q | (q.1, q.2.1) ∈ A ∧ q.2.2 ∈ B}
  have hQ : MeasurableSet Q :=
    ((measurable_fst.prodMk measurable_snd.fst) hA).inter (measurable_snd.snd hB)
  change P ((fun w => (U w, sp fun i => D i w)) ⁻¹' Q) = _
  rw [← Measure.map_apply (by fun_prop) hQ, h1, Measure.prod_apply hQ]
  have hs : ∀ u, ((P.map Pk).prod (P.map (D k))) (Prod.mk u ⁻¹' Q) =
      P.map Pk (Prod.mk u ⁻¹' A) * P.map (D k) B := fun u =>
    Measure.prod_prod (Prod.mk u ⁻¹' A) B
  simp_rw [hs]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hA), ← Measure.prod_apply hA, ← h2]
private noncomputable def s4_t (m k : ℕ) : ℝ := (k : ℝ) / 2 ^ m
private noncomputable def s4_d {X : Type*} (B : ℝ → X → ℝ) (m k : ℕ) (w : X) : ℝ :=
  B (s4_t m (k + 1)) w - B (s4_t m k) w
private theorem s4_ts (m k : ℕ) : s4_t m (k + 1) = ((k : ℝ) + 1) / 2 ^ m := by
  simp [s4_t, Nat.cast_add]
private theorem s4_tm {m k : ℕ} (hk : k ≤ 2 ^ m) : s4_t m k ∈ Icc (0 : ℝ) 1 :=
  ⟨by unfold s4_t; positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩
private theorem s4_di {B : ℝ → O → ℝ} (hB :
    IsStdBrownian B P) (m : ℕ) : (∀ j : Fin (2 ^ m), Measurable (s4_d B m j)) ∧ (∀ j : Fin (2 ^ m),
    P.map (s4_d B m j) = gaussianReal 0 (toNNReal ((1 : ℝ) / 2 ^ m))) ∧ iIndepFun (fun j : Fin (2 ^
    m) => s4_d B m j) P ∧ (∀ᵐ w ∂P, ∀ j : Fin (2 ^ m), B (s4_t m j) w = ∑ i : Fin j.1, s4_d B m i w)
    := by
  refine ⟨fun _ => (hB.2.1 _).sub (hB.2.1 _), fun j => ?_, ?_, ?_⟩
  · have hh : s4_t m (j.1 + 1) - s4_t m j.1 = (1 : ℝ) / 2 ^ m := by rw [s4_ts, s4_t]; ring
    rw [← hh]; exact hB.2.2.2.2.1 _ _ (s4_tm j.2.le).1
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr j.1.le_succ) (by positivity)) (s4_tm j.2).2
  · exact hB.2.2.2.2.2 (2 ^ m) (fun i => s4_t m i) (fun i => s4_tm (Nat.le_of_lt_succ i.2))
      fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  · filter_upwards [hB.2.2.2.1] with w h0 j
    suffices ∀ k, B (s4_t m k) w - B 0 w = ∑ i : Fin k, s4_d B m i w by simpa [h0] using this j
    intro k; induction k with
    | zero => simp [s4_t]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]; dsimp only [s4_d, Fin.val_castSucc, Fin.val_last] at ih ⊢
      linarith
private theorem s4_em {E : Type*} [MeasurableSpace E] {B : ℝ →
    O → ℝ} (hB : IsStdBrownian B P) {U : O → E} (hU : Measurable U) (bu : IndepFun (fun w t => B t
    w) U P) (m : ℕ) (g : (j : Fin (2 ^ m)) → E × (Fin j.1 → ℝ) → ℝ) (hg : ∀ j, Measurable (g j)) :
    ∫⁻ w, s4_e (∑ j : Fin (2 ^ m), (g j (U w, fun i => s4_d B m i w) * s4_d B m j w - (1 : ℝ) / 2 ^
    m / 2 * g j (U w, fun i => s4_d B m i w) ^ 2)) ∂P = 1 := by
  have : IsProbabilityMeasure P := hB.1; set h : ℝ := (1 : ℝ) / 2 ^ m
  obtain ⟨d1, d2, d3, -⟩ := s4_di hB m
  have ud : IndepFun U (fun w (j : Fin (2 ^ m)) => s4_d B m j w) P :=
    (bu.comp (s4_pl fun _ =>
      (s4_pa _).sub (s4_pa _)) measurable_id).symm
  suffices ∀ (k : ℕ) (hk : k ≤ 2 ^ m), ∫⁻ w, s4_e (∑ j : Fin k,
      (g ⟨j.1, j.2.trans_le hk⟩ (U w, fun i => s4_d B m i w) * s4_d B m j w -
        h / 2 * g ⟨j.1, j.2.trans_le hk⟩ (U w, fun i => s4_d B m i w) ^ 2)) ∂P = 1 from
    this (2 ^ m) le_rfl
  intro k; induction k with
  | zero => intro _; simp [s4_e]
  | succ k ih =>
    intro hk; have lt : k < 2 ^ m := Nat.lt_of_succ_le hk
    let X : O → E × (Fin k → ℝ) := fun w => (U w, fun i => s4_d B m i w)
    have x1 : Measurable X := hU.prodMk (s4_pl fun i => d1 ⟨i.1, i.2.trans lt⟩)
    let Fp : E × (Fin k → ℝ) → ℝ := fun p => ∑ j : Fin k,
      (g ⟨j.1, j.2.trans lt⟩ (p.1, fun i => p.2 ⟨i.1, i.2.trans j.2⟩) * p.2 j -
        h / 2 * g ⟨j.1, j.2.trans lt⟩ (p.1, fun i => p.2 ⟨i.1, i.2.trans j.2⟩) ^ 2)
    have hFm : Measurable Fp := s4_ms univ fun j _ => by
      have hj := (hg ⟨j.1, j.2.trans lt⟩).comp (by fun_prop : Measurable fun p : E × (Fin k → ℝ) =>
        (p.1, fun i : Fin j.1 => p.2 ⟨i.1, i.2.trans j.2⟩))
      exact (hj.mul (by fun_prop)).sub (measurable_const.mul (hj.pow_const 2))
    let gk := g ⟨k, lt⟩; have : Measurable gk := hg _
    let F : (E × (Fin k → ℝ)) × ℝ → ENNReal := fun q =>
      s4_e (Fp q.1) * (s4_e (-(h / 2) * gk q.1 ^ 2) * s4_e (gk q.1 * q.2))
    have hFM : Measurable F := ((s4_e1.comp (by fun_prop)).mul
      ((s4_e1.comp (by fun_prop)).mul (s4_e1.comp (by fun_prop))))
    have rw : ∀ w, s4_e (∑ j : Fin (k + 1), (g ⟨j.1, j.2.trans_le hk⟩
        (U w, fun i => s4_d B m i w) * s4_d B m j w - h / 2 * g ⟨j.1, j.2.trans_le hk⟩
        (U w, fun i => s4_d B m i w) ^ 2)) = F (X w, s4_d B m k w) := fun _ => by
      rw [Fin.sum_univ_castSucc]; dsimp only [F, Fp, X, gk, Fin.val_castSucc, Fin.val_last]
      rw [← s4_e2, ← s4_e2]; congr 1; ring
    simp_rw [rw]
    rw [← lintegral_map hFM (x1.prodMk (d1 ⟨k, lt⟩)),
      (indepFun_iff_map_prod_eq_prod_map_map x1.aemeasurable (d1 ⟨k, lt⟩).aemeasurable).mp
        (s4_ip hU d1 ud d3 ⟨k, lt⟩), d2 ⟨k, lt⟩, lintegral_prod F hFM.aemeasurable]
    have hn : ∀ x, ∫⁻ y, F (x, y) ∂gaussianReal 0 (toNNReal h) = s4_e (Fp x) := fun x => by
      have hm1 : Measurable fun y : ℝ => s4_e (gk x * y) :=
        s4_e1.comp (measurable_const.mul measurable_id)
      dsimp only [F]; rw [lintegral_const_mul _ (hm1.const_mul _), lintegral_const_mul _ hm1,
        s4_gm, Real.coe_toNNReal h (by positivity), ← s4_e2,
        show -(h / 2) * gk x ^ 2 + h * gk x ^ 2 / 2 = 0 by ring,
        show s4_e 0 = 1 by simp [s4_e], mul_one]
    exact (lintegral_congr hn).trans ((lintegral_map (s4_e1.comp hFm) x1).trans (ih lt.le))
private theorem s4_im [IsProbabilityMeasure P] {X Y
    : O → ℝ} (h : IndepFun X Y P) (x1 : Measurable X) (y1 : Measurable Y) (x3 : Integrable X P)
    (y3 : Integrable Y P) : Integrable (fun w => X w * Y w) P ∧ ∫ w, X w * Y w ∂P = (∫ w, X w ∂P) *
    ∫ w, Y w ∂P := by
  have hp := (indepFun_iff_map_prod_eq_prod_map_map x1.aemeasurable y1.aemeasurable).mp h
  have hc : Continuous fun p : ℝ × ℝ => p.1 * p.2 := continuous_fst.mul continuous_snd
  refine ⟨(integrable_map_measure hc.aestronglyMeasurable (x1.prodMk y1).aemeasurable).mp
    (hp ▸ ((integrable_map_measure aestronglyMeasurable_id x1.aemeasurable).mpr x3).mul_prod
      ((integrable_map_measure aestronglyMeasurable_id y1.aemeasurable).mpr y3)), ?_⟩
  rw [← integral_map (x1.prodMk y1).aemeasurable hc.aestronglyMeasurable, hp,
    integral_prod_mul (f := fun x : ℝ => x) (g := fun y : ℝ => y),
    integral_map (f := fun x => x) x1.aemeasurable aestronglyMeasurable_id,
    integral_map (f := fun y => y) y1.aemeasurable aestronglyMeasurable_id]
private theorem s4_aq {E : Type*} [MeasurableSpace E]
    [IsProbabilityMeasure P] {U : O → E} (hU : Measurable U) {N : ℕ} {D : Fin N → O → ℝ} (hD : ∀ i,
    Measurable (D i)) (ud : IndepFun U (fun w i => D i w) P) (d3 : iIndepFun D P) {q : ℝ → ℝ} (hq
    : Measurable q) {v : ℝ} (hq2 : ∀ k, Integrable (fun w => q (D k w) ^ 2) P) (hq0 : ∀ k, ∫ w, q (D
    k w) ∂P = 0) (hqv : ∀ k, ∫ w, q (D k w) ^ 2 ∂P ≤ v) (g : (k : Fin N) → E × (Fin k.1 → ℝ) → ℝ)
    (hg : ∀ k, Measurable (g k)) (hg2 : ∀ k : Fin N, Integrable (fun w => g k (U w, fun i => D ⟨i.1,
    i.2.trans k.2⟩ w) ^ 2) P) : Integrable (fun w => (∑ k : Fin N, g k (U w, fun i => D ⟨i.1,
    i.2.trans k.2⟩ w) * q (D k w)) ^ 2) P ∧ ∫ w, (∑ k : Fin N, g k (U w, fun i => D ⟨i.1, i.2.trans
    k.2⟩ w) * q (D k w)) ^ 2 ∂P ≤ v * ∑ k : Fin N, ∫ w, g k (U w, fun i => D ⟨i.1, i.2.trans k.2⟩ w)
    ^ 2 ∂P := by
  let A (k : Fin N) (w : O) := g k (U w, fun i => D ⟨i.1, i.2.trans k.2⟩ w)
  let Y (k : Fin N) (w : O) := q (D k w)
  suffices ∀ (n : ℕ) (hn : n ≤ N), Integrable (fun w => (∑ j : Fin n, A ⟨j.1, j.2.trans_le hn⟩ w *
        Y ⟨j.1, j.2.trans_le hn⟩ w) ^ 2) P ∧
      ∫ w, (∑ j : Fin n, A ⟨j.1, j.2.trans_le hn⟩ w * Y ⟨j.1, j.2.trans_le hn⟩ w) ^ 2 ∂P ≤
        ∑ j : Fin n, v * ∫ w, A ⟨j.1, j.2.trans_le hn⟩ w ^ 2 ∂P by rw [mul_sum]; exact this N le_rfl
  intro n; induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn; have lt : n < N := Nat.lt_of_succ_le hn; let kn : Fin N := ⟨n, lt⟩
    obtain ⟨hSi, hSb⟩ := ih lt.le
    have hI := (s4_ip hU hD ud d3 kn).comp measurable_id hq
    have hI2 := hI.comp ((hg kn).pow_const 2) (measurable_id.pow_const 2)
    obtain ⟨hti, hte⟩ := s4_im (X := fun w => A kn w ^ 2) (Y := fun w => Y kn w ^ 2) hI2
      (((hg kn).comp (by fun_prop)).pow_const 2) ((hq.comp (hD kn)).pow_const 2) (hg2 kn) (hq2 kn)
    simp_rw [← mul_pow] at hti hte
    have htb : ∫ w, (A kn w * Y kn w) ^ 2 ∂P ≤ v * ∫ w, A kn w ^ 2 ∂P :=
      hte.trans_le (mul_comm _ (∫ w, Y kn w ^ 2 ∂P) ▸
        mul_le_mul_of_nonneg_right (hqv kn) (integral_nonneg fun _ => sq_nonneg _))
    let cf : E × (Fin n → ℝ) → ℝ := fun p => 2 * ((∑ j : Fin n,
      g ⟨j.1, j.2.trans lt⟩ (p.1, fun i => p.2 ⟨i.1, i.2.trans j.2⟩) * q (p.2 j)) * g kn p)
    have cm : Measurable cf := measurable_const.mul ((s4_ms univ fun j _ =>
      ((hg _).comp (by fun_prop)).mul (by fun_prop)).mul (hg kn))
    let C (w : O) := cf (U w, fun i => D ⟨i.1, i.2.trans lt⟩ w)
    have hCi : Integrable C P := (hSi.add (hg2 kn)).mono'
      (cm.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun w => by
        change |2 * ((∑ j : Fin n, A ⟨j.1, j.2.trans lt⟩ w * Y ⟨j.1, j.2.trans lt⟩ w) *
          A kn w)| ≤ (∑ j : Fin n, A ⟨j.1, j.2.trans lt⟩ w * Y ⟨j.1, j.2.trans lt⟩ w) ^ 2 +
          A kn w ^ 2
        set s := ∑ j : Fin n, A ⟨j.1, j.2.trans lt⟩ w * Y ⟨j.1, j.2.trans lt⟩ w
        rw [abs_mul, abs_of_nonneg zero_le_two, abs_mul]
        nlinarith [sq_abs s, sq_abs (A kn w), sq_nonneg (|s| - |A kn w|)])
    have hY1 : Integrable (Y kn) P := ((hq2 kn).add (integrable_const 1)).mono'
      (hq.comp (hD kn)).aestronglyMeasurable (ae_of_all _ fun w => by
        change |Y kn w| ≤ Y kn w ^ 2 + 1; nlinarith [sq_abs (Y kn w), sq_nonneg (|Y kn w| - 1)])
    obtain ⟨hci, hce⟩ := s4_im (X := C) (Y := Y kn) (hI.comp cm measurable_id)
      (cm.comp (by fun_prop)) (hq.comp (hD kn)) hCi hY1
    have rw : (fun w => (∑ j : Fin (n + 1), A ⟨j.1, j.2.trans_le hn⟩ w *
        Y ⟨j.1, j.2.trans_le hn⟩ w) ^ 2) = fun w =>
        (∑ j : Fin n, A ⟨j.1, j.2.trans lt⟩ w * Y ⟨j.1, j.2.trans lt⟩ w) ^ 2 +
        (A kn w * Y kn w) ^ 2 + C w * Y kn w := funext fun _ => by
      rw [Fin.sum_univ_castSucc]; dsimp [C, cf, A, Y, kn]; ring
    rw [rw]; refine ⟨(hSi.add hti).add hci, ?_⟩
    have h12 : Integrable (fun w => (∑ j : Fin n, A ⟨j.1, j.2.trans lt⟩ w *
        Y ⟨j.1, j.2.trans lt⟩ w) ^ 2 + (A kn w * Y kn w) ^ 2) P := hSi.add hti
    rw [Fin.sum_univ_castSucc, integral_add h12 hci, integral_add hSi hti,
      hce, hq0 kn, mul_zero, add_zero]
    exact add_le_add hSb htb
private def s4_p4 {X : Type*} (W W' : ℝ → X → ℝ × ℝ) (c : Fin 4) (w : X) (t : ℝ) : ℝ := match c with
    | ⟨0, _⟩ => (W t w).1 | ⟨1, _⟩ => (W t w).2 | ⟨2, _⟩ => (W' t w).1 | ⟨3, _⟩ => (W' t w).2
private theorem s4_ic (hW
    : IsIndepPlanarBMs W W' P) : (∀ c, Measurable (s4_p4 W W' c)) ∧ (∀ t, Measurable (W t)) ∧ (∀ t,
    Measurable (W' t)) ∧ (∀ w, ContinuousOn (fun t => W' t w) (Icc 0 1)) ∧ IndepFun (s4_p4 W W' 0)
    (fun w (i : Fin 3) => s4_p4 W W' i.succ w) P ∧ IndepFun (s4_p4 W W' 3) (s4_p4 W W' 2) P ∧
    IndepFun (s4_p4 W W' 1) (s4_p4 W W' 3) P ∧ IndepFun (fun w => (s4_p4 W W' 0 w, s4_p4 W W' 1 w))
    (fun w t => W' t w) P := by
  have hm : ∀ c, Measurable (s4_p4 W W' c) := fun c => by
    fin_cases c; exacts [s4_pl hW.1.2.1, s4_pl hW.2.1.2.1,
      s4_pl hW.2.2.1.2.1, s4_pl hW.2.2.2.1.2.1]
  have hi : iIndepFun (s4_p4 W W') P := hW.2.2.2.2
  refine ⟨hm, fun t => (hW.1.2.1 t).prodMk (hW.2.1.2.1 t),
    fun t => (hW.2.2.1.2.1 t).prodMk (hW.2.2.2.1.2.1 t),
    fun w => (hW.2.2.1.2.2.1 w).prodMk (hW.2.2.2.1.2.2.1 w),
    by let S : Finset (Fin 4) := {0}; let T : Finset (Fin 4) := {1, 2, 3}
       exact (hi.indepFun_finset S T (by simp [S, T]) hm).comp
         (s4_pa ⟨0, by simp [S]⟩) (s4_pl fun i : Fin 3 =>
           s4_pa ⟨i.succ, by fin_cases i <;> simp [T]⟩),
    hi.indepFun (by intro h; cases h), hi.indepFun (by intro h; cases h),
    by let S : Finset (Fin 4) := {0, 1}; let T : Finset (Fin 4) := {2, 3}
       exact (hi.indepFun_finset S T (by simp [S, T]) hm).comp
         ((s4_pa ⟨0, by simp [S]⟩).prodMk (s4_pa ⟨1, by simp [S]⟩))
         (s4_pl fun t => ((s4_pa t).comp
           (s4_pa ⟨2, by simp [T]⟩)).prodMk
           ((s4_pa t).comp (s4_pa ⟨3, by simp [T]⟩)))⟩
private theorem s4_iw (hW :
    IsIndepPlanarBMs W W' P) (s : ℝ) : IndepFun (W s) (fun w t => W' t w) P :=
  (s4_ic hW).2.2.2.2.2.2.2.comp (((s4_pa s).comp measurable_fst).prodMk
    ((s4_pa s).comp measurable_snd)) measurable_id
private theorem s4_it (hW : IsIndepPlanarBMs W W' P) (m : ℕ) (e : Fin (2 ^ m) → O → ℝ)
    (ef : ∀ j : Fin (2 ^ m), ∃ f : ℝ × (Fin 3 → ℝ → ℝ) → ℝ, Measurable f ∧
      e j = fun w => f ((W (s4_t m j) w).1, fun i => s4_p4 W W' i.succ w))
    (he2 : ∀ j, Integrable (fun w => e j w ^ 2) P) :
    let D := s4_d (fun t w => (W t w).1) m
    Integrable (fun w => (∑ j : Fin (2 ^ m), e j w * D j w) ^ 2) P ∧
    ∫ w, (∑ j : Fin (2 ^ m), e j w * D j w) ^ 2 ∂P ≤
      ((1 : ℝ) / 2 ^ m) * ∑ j : Fin (2 ^ m), ∫ w, e j w ^ 2 ∂P := by
  have : IsProbabilityMeasure P := hW.1.1; obtain ⟨d1, d2, d3, d4⟩ := s4_di hW.1 m
  obtain ⟨hFm, -, -, -, h0, -, -, -⟩ := s4_ic hW; choose f hfm f2 using ef
  let D := s4_d (fun t w => (W t w).1) m
  have ae : ∀ j : Fin (2 ^ m), (fun w => f j (∑ i : Fin j.1, D i w,
      fun i => s4_p4 W W' i.succ w)) =ᵐ[P] e j := fun j =>
    d4.mono fun w hn => by dsimp; rw [f2 j]; dsimp; rw [hn j]
  have ho := s4_aq (by fun_prop) d1 ((h0.comp (s4_pl fun _ =>
    (s4_pa _).sub (s4_pa _)) measurable_id).symm) d3 measurable_id
    (fun j => (s4_mm (by positivity) (d1 j) (d2 j)).1)
    (fun j => (s4_mm (by positivity) (d1 j) (d2 j)).2.2.2.1)
    (fun j => (s4_mm (by positivity) (d1 j) (d2 j)).2.2.2.2.1.le)
    (fun j p => f j (∑ i : Fin j.1, p.2 i, p.1))
    (fun j => (hfm j).comp ((s4_ms univ fun _ _ => by fun_prop).prodMk measurable_fst))
    (fun j => (he2 j).congr ((ae j).mono fun _ h => congrArg (· ^ 2) h.symm))
  have hs : (fun w => (∑ j : Fin (2 ^ m), f j (∑ i : Fin j.1, D i w,
      fun i => s4_p4 W W' i.succ w) * D j w) ^ 2) =ᵐ[P]
      fun w => (∑ j : Fin (2 ^ m), e j w * D j w) ^ 2 :=
    d4.mono fun w hn => by
      dsimp; congr 1; exact sum_congr rfl fun j _ => by rw [f2 j]; dsimp; rw [hn j]
  exact ⟨ho.1.congr hs, (integral_congr_ae hs).symm.trans_le (ho.2.trans_eq (congrArg _
    (sum_congr rfl fun j _ => integral_congr_ae ((ae j).mono fun _ h => congrArg (· ^ 2) h))))⟩
private theorem s4_Kc {e d : ℝ} (he : e ∈ Set.Ioo 0 (1 / 2)) (hd : d ∈ Set.Ioo 0 (1 / 8)) :
    Continuous (s1_Ksmooth e d) := by
  obtain ⟨kx, qy, fx, fy, fz, M, -, -, -, -, -, -, -, -, ht, -⟩ := s1_Ksmooth_taylor2 he hd
  refine continuous_iff_continuousAt.mpr fun z => ?_
  let p (w : ℝ × ℝ) := kx z * (z - w).1 + qy z * (z - w).2 -
    (fx z * (z - w).1 ^ 2 + 2 * fy z * (z - w).1 * (z - w).2 + fz z * (z - w).2 ^ 2) / 2
  have hp : Tendsto p (nhds z) (nhds 0) := by
    simpa [p] using (show Continuous p by fun_prop).tendsto z
  have hr : Tendsto (fun w => -(s1_Ksmooth e d w) + s1_Ksmooth e d z - p w) (nhds z) (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => abs_nonneg _)
      (fun w => by simpa [p, sub_sub_cancel] using ht z (z - w)) (by
        have hc : Continuous fun w : ℝ × ℝ => M * (|(z - w).1| ^ 3 + |(z - w).2| ^ 3) := by fun_prop
        simpa using hc.tendsto z))
  simpa only [ContinuousAt, add_zero, sub_zero] using
    ((tendsto_const_nhds (x := s1_Ksmooth e d z)).sub (hr.add hp)).congr fun _ => by ring
private theorem s4_dyadic_riemann_abs_le {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (r : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hosc : ∀ (k : ℕ),
      k < 2 ^ r → ∀ t ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ r) (((k : ℝ) + 1) / (2 : ℝ) ^ r),
      |f ((k : ℝ) / (2 : ℝ) ^ r) - f t| ≤ η) :
    |((1 : ℝ) / (2 : ℝ) ^ r) * ∑ k ∈ Finset.range (2 ^ r), f ((k : ℝ) / (2 : ℝ) ^ r) -
      ∫ t in Set.Icc (0 : ℝ) 1, f t| ≤ η := by
  have _ := hη; have h2r : (0 : ℝ) < 2 ^ r := by positivity
  have hab : ∀ k, s4_t r k ≤ s4_t r (k + 1) := fun k =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr k.le_succ) h2r.le
  have hi : ∀ k < 2 ^ r, IntervalIntegrable f volume (s4_t r k) (s4_t r (k + 1)) := fun k hk =>
    (hf.mono (Icc_subset_Icc (s4_tm hk.le).1 (s4_tm hk).2)).intervalIntegrable_of_Icc (hab k)
  have hp := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [show s4_t r 0 = 0 by simp [s4_t], show s4_t r (2 ^ r) = 1 by simp [s4_t],
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hp
  have hs : ((1 : ℝ) / 2 ^ r) * ∑ k ∈ range (2 ^ r), f ((k : ℝ) / 2 ^ r) =
      ∑ k ∈ range (2 ^ r), ∫ _ in s4_t r k..s4_t r (k + 1), f (s4_t r k) := by
    rw [mul_sum]; refine sum_congr rfl fun _ _ => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, s4_ts, s4_t]; ring
  rw [← hp, hs, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => η * ((1 : ℝ) / 2 ^ r))
    fun k hk => ?_).trans_eq (by simp [mul_comm η]))
  have hkl := mem_range.mp hk
  rw [← intervalIntegral.integral_sub intervalIntegrable_const (hi k hkl), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η) fun t ht => ?_).trans_eq ?_
  · rw [uIoc_of_le (hab k), s4_ts] at ht; exact hosc k hkl t ⟨ht.1.le, ht.2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (hab k)), s4_ts, s4_t]; ring
private theorem s4_rb {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {d e : ℝ} (he : 0 ≤ e)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist s t < d → |f s - f t| ≤ e) {r : ℕ}
    (hr : (1 : ℝ) / 2 ^ r < d) : |((1 : ℝ) / 2 ^ r) * ∑ k ∈ range (2 ^ r), f (s4_t r k) -
    ∫ t in Icc (0 : ℝ) 1, f t| ≤ e := by
  refine s4_dyadic_riemann_abs_le hf r he fun k hk t ht => hc _ (s4_tm hk.le) _
    ⟨(s4_tm hk.le).1.trans ht.1, ht.2.trans (s4_ts r k ▸ (s4_tm hk).2)⟩ ?_
  rw [dist_eq, s4_t, abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub]
  exact (show t - (k : ℝ) / 2 ^ r ≤ (1 : ℝ) / 2 ^ r by linarith [ht.2,
    show ((k : ℝ) + 1) / 2 ^ r - (k : ℝ) / 2 ^ r = (1 : ℝ) / 2 ^ r by ring]).trans_lt hr
private theorem s4_pw {d : ℝ} (hd : 0 < d) : ∃ R, ∀ r ≥ R, (1 : ℝ) / 2 ^ r < d :=
  let ⟨R, hR⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℝ) < 1)
  ⟨R, fun _ hr => lt_of_le_of_lt (by simpa [one_div] using
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hr)) hR⟩
private theorem s4_rt {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (fun r => ((1 : ℝ) / 2 ^ r) * ∑ k ∈ range (2 ^ r), f (s4_t r k))
      atTop (nhds (∫ t in Icc (0 : ℝ) 1, f t)) := Metric.tendsto_atTop.mpr fun e he =>
  let ⟨_, hd, hc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (e / 2) (half_pos he)
  let ⟨R, hR⟩ := s4_pw hd
  ⟨R, fun r hr => (s4_rb hf (half_pos he).le (fun s hs t ht h => (hc s hs t ht h).le)
    (hR r hr)).trans_lt (half_lt_self he)⟩
private noncomputable def s4_ri (f : ℝ × ℝ → ℝ) (B : ℝ) (z : ℝ × ℝ) (u : ℝ → ℝ × ℝ) : ℝ :=
  (liminf (fun r : ℕ => ofReal (((1 : ℝ) / 2 ^ r) *
    ∑ k ∈ range (2 ^ r), f (z - u (s4_t r k)) + B)) atTop).toReal - B
private theorem s4_rm {f : ℝ × ℝ → ℝ} (hf : Continuous f) (B : ℝ) : Measurable fun p : (ℝ × ℝ) × (ℝ
    → ℝ × ℝ) => s4_ri f B p.1 p.2 :=
  (Measurable.liminf fun _ => measurable_ofReal.comp ((measurable_const.mul
    (s4_ms _ fun _ _ => hf.measurable.comp (by fun_prop))).add
    measurable_const)).ennreal_toReal.sub measurable_const
private theorem s4_re {f : ℝ × ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ z, -B ≤ f z) (z : ℝ × ℝ)
    {u : ℝ → ℝ × ℝ} (hu : ContinuousOn u (Icc 0 1)) : s4_ri f B z u = ∫ t in Icc (0 : ℝ) 1, f (z - u
    t) := by
  have hc : ContinuousOn (fun t => f (z - u t)) (Icc (0 : ℝ) 1) :=
    hf.comp_continuousOn (continuousOn_const.sub hu)
  have ge : -B ≤ ∫ t in Icc (0 : ℝ) 1, f (z - u t) := by
    simpa [integral_const] using setIntegral_mono_on (integrableOn_const (μ := volume) (by simp))
      hc.integrableOn_Icc measurableSet_Icc fun _ _ => hB _
  have ht : Tendsto (fun r => ofReal (((1 : ℝ) / 2 ^ r) *
      ∑ k ∈ range (2 ^ r), f (z - u (s4_t r k)) + B)) atTop
      (nhds (ofReal ((∫ t in Icc (0 : ℝ) 1, f (z - u t)) + B))) :=
    (continuous_ofReal.tendsto _).comp ((s4_rt hc).add_const B)
  rw [s4_ri, ht.liminf_eq, ENNReal.toReal_ofReal (by linarith), add_sub_cancel_right]
private noncomputable def s4_qs (qy : ℝ × ℝ → ℝ) (m : ℕ) (z : ℝ × ℝ) (u : ℝ → ℝ × ℝ) : ℝ :=
  ∑ k ∈ range (2 ^ m), qy (z - u (s4_t m k)) * ((u (s4_t m (k + 1))).2 - (u (s4_t m k)).2)
private theorem s4_lm (hW : IsIndepPlanarBMs W W' P) {f : ℝ × ℝ → ℝ} (hf : Continuous f) {B : ℝ}
    (hb : ∀ z, -B ≤ f z) (s : ℝ) :
    Measurable fun w => ∫ t in Icc (0 : ℝ) 1, f (W s w - W' t w) := by
  obtain ⟨-, h1, h2, h3, -⟩ := s4_ic hW
  convert (s4_rm hf B).comp ((h1 s).prodMk (s4_pl h2)) using 1
  ext w; exact (s4_re hf hb _ (h3 w)).symm
private theorem s4_qe (hW :
    IsIndepPlanarBMs W W' P) {qy : ℝ × ℝ → ℝ} (qc : Continuous qy) (qb : ∀ z, |qy z| ≤ Real.pi /
    2) (m : ℕ) (z0 : ℝ × ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc : Real.pi ^ 2 * c / 2 < 1) : ∫⁻ w, s4_e (c *
    (∑ k ∈ range (2 ^ m), qy (z0 - W' (s4_t m k) w) * s4_d (fun t w => (W' t w).2) m k w) ^ 2) ∂P ≤
    ofReal ((1 - Real.pi ^ 2 * c / 2) ^ (-(1 / 2 : ℝ))) := by
  have : IsProbabilityMeasure P := hW.1.1; obtain ⟨hFm, -, u1, -, -, h32, -, -⟩ := s4_ic hW
  let DY := s4_d (fun t w => (W' t w).2) m
  let Q (w : O) := s4_qs qy m z0 fun t => W' t w
  have q1 : Measurable Q := s4_ms _ fun _ _ =>
    (qc.measurable.comp (measurable_const.sub (u1 _))).mul
      ((hW.2.2.2.1.2.1 _).sub (hW.2.2.2.1.2.1 _))
  refine (s4_hs q1 (s := Real.pi / 2) (fun u => ?_) hc0 (by linarith)).trans_eq (by congr 2; ring)
  set a := (Real.pi / 2) ^ 2 * u ^ 2 / 2
  let g (k : Fin (2 ^ m)) (p : (ℝ → ℝ) × (Fin k.1 → ℝ)) :=
    u * qy (z0.1 - p.1 (s4_t m k), z0.2 - ∑ i : Fin k.1, p.2 i)
  have hm := s4_em hW.2.2.2.1 (hFm 2) h32 m g fun _ => measurable_const.mul
    (qc.measurable.comp ((measurable_const.sub ((s4_pa _).comp
      measurable_fst)).prodMk (measurable_const.sub (s4_ms univ fun _ _ => by fun_prop))))
  have hle : (∫⁻ w, s4_e (u * Q w) ∂P) * s4_e (-a) ≤ 1 := by
    rw [← lintegral_mul_const (f := fun w => s4_e (u * Q w)) _ (by unfold s4_e; fun_prop)]
    refine (lintegral_mono_ae ((s4_di hW.2.2.2.1 m).2.2.2.mono fun w hn => ?_)).trans_eq hm
    rw [← s4_e2]; refine s4_e3 ?_
    have h1 : u * Q w = ∑ k : Fin (2 ^ m), g k (s4_p4 W W' 2 w, fun i => DY i w) * DY k w := by
      dsimp only [Q, s4_qs, g, s4_p4]; rw [← Fin.sum_univ_eq_sum_range, mul_sum]
      exact sum_congr rfl fun k _ => by rw [← hn k, mul_assoc]; rfl
    have h2 : ∑ k : Fin (2 ^ m), (1 : ℝ) / 2 ^ m / 2 *
        g k (s4_p4 W W' 2 w, fun i => DY i w) ^ 2 ≤ a :=
      (sum_le_sum (g := fun _ => (1 : ℝ) / 2 ^ m / 2 * (u ^ 2 * (Real.pi / 2) ^ 2)) fun _ _ =>
        mul_le_mul_of_nonneg_left (by
          dsimp only [g]; rw [mul_pow]; exact mul_le_mul_of_nonneg_left
            (sq_le_sq.mpr ((qb _).trans (le_abs_self _))) (sq_nonneg u))
          (by positivity)).trans_eq (by simp [a]; field_simp)
    rw [h1, sum_sub_distrib]; linarith
  calc ∫⁻ w, s4_e (u * Q w) ∂P
      = (∫⁻ w, s4_e (u * Q w) ∂P) * s4_e (-a) * s4_e a := by
        rw [mul_assoc, ← s4_e2, neg_add_cancel, s4_e, Real.exp_zero, ENNReal.ofReal_one, mul_one]
    _ ≤ 1 * s4_e a := mul_le_mul_left hle _
    _ = s4_e a := one_mul _
private noncomputable def s4_ds {X : Type*} (W W' : ℝ → X → ℝ × ℝ) (K qy lp : ℝ × ℝ → ℝ)
    (m : ℕ) (w : X) : ℝ :=
  ∑ j ∈ range (2 ^ m), ((-(K (W (s4_t m j) w - W' 1 w)) + K (W (s4_t m j) w - W' 0 w)) -
      s4_qs qy m (W (s4_t m j) w) (fun t => W' t w) +
      (∫ t in Icc (0 : ℝ) 1, lp (W (s4_t m j) w - W' t w)) / 2) * s4_d (fun t w => (W t w).1) m j w
private theorem s4_pt {lam d a b q l p : ℝ} (hd : 0 < d) (hd1 : 0 < 1 - d)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hl : |l| ≤ p) :
    s4_e (2 * lam ^ 2 * ((-a + b) - q + l / 2) ^ 2) ≤ s4_e (8 * lam ^ 2 / d) *
      (s4_e (2 * lam ^ 2 / ((1 - d) / 3) * q ^ 2) *
       s4_e (lam ^ 2 / (2 * (2 * (1 - d) / 3)) * p ^ 2)) := by
  rw [← s4_e2, ← s4_e2]; refine s4_e3 ?_
  have hB : (-a + b) ^ 2 ≤ 4 := (show _ ≤ (2 : ℝ) ^ 2 from sq_le_sq.mpr (by
    rw [abs_of_pos (zero_lt_two' ℝ)]; exact (abs_add_le _ _).trans
      (by rw [abs_neg]; linarith))).trans_eq (by norm_num)
  have hL : l ^ 2 ≤ p ^ 2 := sq_le_sq.mpr (hl.trans (le_abs_self _))
  have hw2 : 0 < (1 - d) / 3 := by positivity
  have hw3 : 0 < 2 * (1 - d) / 3 := by positivity
  have h3 := (s4_q3 hd hw2 hw3 (by ring) (g := -a + b) (q := q) (l := l)).trans
    (add_le_add (add_le_add (div_le_div_of_nonneg_right hB hd.le) le_rfl)
      (div_le_div_of_nonneg_right hL (mul_pos (by norm_num) hw3).le))
  exact (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * lam ^ 2)).trans_eq
    (by field_simp; ring)
private theorem s4_h3 {lam d C0 : ℝ} (k0 : 0 < C0)
    {G Q L : O → ℝ} (qm : Measurable Q) (lm : Measurable L)
    (hQb : ∫⁻ w, s4_e (6 * lam ^ 2 / ((1 - d) / 3) * Q w ^ 2) ∂P ≤ ofReal C0)
    (hLb : ∫⁻ w, s4_e (3 * lam ^ 2 / (4 * (2 * (1 - d) / 3)) * L w ^ 2) ∂P ≤ ofReal C0)
    (pt : ∀ w, s4_e (2 * lam ^ 2 * G w ^ 2) ≤ s4_e (8 * lam ^ 2 / d) *
      (s4_e (2 * lam ^ 2 / ((1 - d) / 3) * Q w ^ 2) *
       s4_e (lam ^ 2 / (2 * (2 * (1 - d) / 3)) * L w ^ 2))) :
    ∫⁻ w, s4_e (2 * lam ^ 2 * G w ^ 2) ∂P ≤ ofReal (exp (8 * lam ^ 2 / d) * C0) := by
  let fq (w : O) := s4_e (2 * lam ^ 2 / ((1 - d) / 3) * Q w ^ 2)
  let fl (w : O) := s4_e (lam ^ 2 / (2 * (2 * (1 - d) / 3)) * L w ^ 2)
  have fq1 : Measurable fq := s4_e1.comp (measurable_const.mul (qm.pow_const 2))
  have fl1 : Measurable fl := s4_e1.comp (measurable_const.mul (lm.pow_const 2))
  have hh := lintegral_mul_le_Lp_mul_Lq P
    (Real.holderConjugate_iff.mpr (by norm_num) : Real.HolderConjugate 3 (3 / 2))
    fq1.aemeasurable fl1.aemeasurable
  have e1 : ∀ x, 2 * lam ^ 2 / ((1 - d) / 3) * x * 3 = 6 * lam ^ 2 / ((1 - d) / 3) * x :=
    fun _ => by ring
  have e2 : ∀ x, lam ^ 2 / (2 * (2 * (1 - d) / 3)) * x * (3 / 2) =
      3 * lam ^ 2 / (4 * (2 * (1 - d) / 3)) * x := fun _ => by
    simp only [div_eq_mul_inv, mul_inv]; ring
  simp_rw [fq, fl, s4_e4, e1, e2, show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at hh
  refine ((lintegral_mono pt).trans_eq (lintegral_const_mul _ (fq1.mul fl1))).trans
    ((mul_le_mul_right (hh.trans (mul_le_mul' (ENNReal.rpow_le_rpow hQb (by norm_num))
      (ENNReal.rpow_le_rpow hLb (by norm_num)))) _).trans_eq ?_)
  rw [← ENNReal.rpow_add _ _ (ofReal_pos.mpr k0).ne' ofReal_ne_top,
    show (1 : ℝ) / 3 + 2 / 3 = 1 by norm_num, ENNReal.rpow_one, s4_e, ofReal_mul (exp_pos _).le]
private theorem s4_qb (hW : IsIndepPlanarBMs W W' P) {qy : ℝ × ℝ → ℝ} (qc : Continuous qy)
    (qb : ∀ z, |qy z| ≤ Real.pi / 2) {c2 r0 : ℝ} (hc2p : 0 ≤ c2)
    (hc2 : Real.pi ^ 2 * c2 / 2 = r0) (hr : r0 < 1) (m : ℕ) (sj : ℝ) :
    ∫⁻ w, s4_e (c2 * (∑ k ∈ range (2 ^ m), qy (W sj w - W' (s4_t m k) w) *
      ((W' (s4_t m (k + 1)) w).2 - (W' (s4_t m k) w).2)) ^ 2) ∂P ≤
      ofReal ((1 - r0) ^ (-(1 / 2 : ℝ))) := by
  have : IsProbabilityMeasure P := hW.1.1; obtain ⟨_, u0, u1, -, -, -, -, -⟩ := s4_ic hW
  let Fq (p : (ℝ × ℝ) × (ℝ → ℝ × ℝ)) := ∑ k ∈ range (2 ^ m),
    qy (p.1 - p.2 (s4_t m k)) * ((p.2 (s4_t m (k + 1))).2 - (p.2 (s4_t m k)).2)
  have qm : Measurable Fq := s4_ms _ fun _ _ => (qc.measurable.comp (by fun_prop)).mul (by fun_prop)
  exact s4_cl (u0 sj) (s4_pl u1) (s4_iw hW sj) (F := fun p => s4_e (c2 * Fq p ^ 2))
    (s4_e1.comp (measurable_const.mul (qm.pow_const 2))) fun z0 => by
      simpa [Fq, s4_qs, s4_d, hc2] using s4_qe hW qc qb m z0 hc2p (hc2.trans_lt hr)
private noncomputable def s4_pr (ps : ℝ → ℝ) (y : ℝ) (v : ℝ → ℝ) : ℝ :=
  (liminf (fun r : ℕ => ofReal (((1 : ℝ) / 2 ^ r) *
    ∑ k ∈ range (2 ^ r), ps (y - v (s4_t r k)))) atTop).toReal
private theorem s4_pm {ps : ℝ → ℝ} (hpc : Continuous ps) :
    Measurable fun p : ℝ × (ℝ → ℝ) => s4_pr ps p.1 p.2 :=
  (Measurable.liminf fun r => measurable_ofReal.comp (measurable_const.mul (s4_ms _ fun k _ =>
    hpc.measurable.comp (measurable_fst.sub
      ((s4_pa (s4_t r k)).comp measurable_snd))))).ennreal_toReal
private theorem s4_pe (hW : IsIndepPlanarBMs W W' P) {ps : ℝ → ℝ} (hpc : Continuous ps)
    (hp0 : ∀ y, 0 ≤ ps y) (y : ℝ) (w : O) :
    s4_pr ps y (fun t => (W' t w).2) = ∫ t in Icc (0 : ℝ) 1, ps (y - (W' t w).2) := by
  have h := s4_re (f := fun z : ℝ × ℝ => ps z.2) (hpc.comp continuous_snd)
    (B := 0) (fun z => neg_zero.trans_le (hp0 z.2)) (0, y)
    ((continuousOn_const (c := (0 : ℝ))).prodMk (hW.2.2.2.1.2.2.1 w))
  unfold s4_ri at h; unfold s4_pr; simpa only [Prod.snd_sub, add_zero, sub_zero] using h
private theorem s4_lo (hW : IsIndepPlanarBMs W W' P) {ps : ℝ → ℝ} (hpc : Continuous ps)
    (hp0 : ∀ y, 0 ≤ ps y) {Mp : ℝ} (p0 : 0 ≤ Mp) (pb : ∀ y, ps y ≤ Mp) (hpi : Integrable ps)
    {al r0 : ℝ} (halp : 0 ≤ al) (hal : 2 * al * (∫ y, ps y) ^ 2 = r0) (hr : r0 < 1) (y : ℝ) :
    ∫⁻ w, s4_e (al * s4_pr ps y (fun t => (W' t w).2) ^ 2) ∂P ≤
      ofReal ((1 - r0) ^ (-(1 / 2 : ℝ))) := by
  refine (lintegral_congr fun w => ?_).trans_le ((s1_occupation_sq_exp_le hW.2.2.2.1 hpc hp0
    ⟨Mp, p0, pb⟩ hpi halp (hal.trans_lt hr) y).trans_eq ?_)
  · dsimp only [s4_e]; rw [s4_pe hW hpc hp0 y w]
  · rw [hal]
private theorem s4_i13 (hW : IsIndepPlanarBMs W W' P) (sj : ℝ) :
    Measurable (fun w => (W sj w).2) ∧ Measurable (fun w t => (W' t w).2) ∧
    IndepFun (fun w => (W sj w).2) (fun w t => (W' t w).2) P := by
  refine ⟨hW.2.1.2.1 sj, s4_pl fun t => hW.2.2.2.1.2.1 t, ?_⟩
  have h := (hW.2.2.2.2.indepFun (show (⟨1, by omega⟩ : Fin 4) ≠ ⟨3, by omega⟩ by
    intro e; exact absurd (congrArg Fin.val e) (by norm_num))).comp (s4_pa sj) measurable_id
  exact h
private theorem s4_lb0 {B : Type*} [MeasurableSpace B] [IsProbabilityMeasure P]
    {Z : O → ℝ} {V : O → B} {pr : ℝ → B → ℝ} {al : ℝ} {C : ENNReal}
    (hZ : Measurable Z) (hV : Measurable V) (hi : IndepFun Z V P)
    (pm : Measurable fun p : ℝ × B => pr p.1 p.2)
    (hlo : ∀ y, ∫⁻ w, s4_e (al * pr y (V w) ^ 2) ∂P ≤ C) :
    Measurable (fun w => pr (Z w) (V w)) ∧ ∫⁻ w, s4_e (al * pr (Z w) (V w) ^ 2) ∂P ≤ C :=
  ⟨pm.comp (hZ.prodMk hV),
    s4_cl hZ hV hi (s4_e1.comp (measurable_const.mul (pm.pow_const 2))) hlo⟩
private theorem s4_lb (hW : IsIndepPlanarBMs W W' P) {ps : ℝ → ℝ} (hpc : Continuous ps)
    (hp0 : ∀ y, 0 ≤ ps y) {Mp : ℝ} (p0 : 0 ≤ Mp) (pb : ∀ y, ps y ≤ Mp) (hpi : Integrable ps)
    {al r0 : ℝ} (halp : 0 ≤ al) (hal : 2 * al * (∫ y, ps y) ^ 2 = r0) (hr : r0 < 1) (sj : ℝ) :
    Measurable (fun w => s4_pr ps (W sj w).2 (fun t => (W' t w).2)) ∧
    (∀ y w, s4_pr ps y (fun t => (W' t w).2) = ∫ t in Icc (0 : ℝ) 1, ps (y - (W' t w).2)) ∧
    ∫⁻ w, s4_e (al * s4_pr ps (W sj w).2 (fun t => (W' t w).2) ^ 2) ∂P ≤
      ofReal ((1 - r0) ^ (-(1 / 2 : ℝ))) :=
  have := hW.1.1; let ⟨hm1, hm3, hi⟩ := s4_i13 hW sj
  let ⟨m0, b0⟩ := s4_lb0 hm1 hm3 hi (s4_pm hpc) (s4_lo hW hpc hp0 p0 pb hpi halp hal hr)
  ⟨m0, s4_pe hW hpc hp0, b0⟩
private theorem s4_tl (hW : IsIndepPlanarBMs W W' P) {Ks qy lp : ℝ × ℝ → ℝ} {ps : ℝ → ℝ}
    (kb : ∀ z, |Ks z| ≤ 1) (hpc : Continuous ps) (hp0 : ∀ y, 0 ≤ ps y) {Mp : ℝ} (p0 : 0 ≤ Mp)
    (pb : ∀ y, ps y ≤ Mp) (hpi : Integrable ps) (hpm : ∫ y, ps y = 2 * Real.pi)
    (qc : Continuous qy) (lc : Continuous lp) (qb : ∀ z, |qy z| ≤ Real.pi / 2)
    (ll : ∀ z, |lp z| ≤ ps z.2) {lam : ℝ} (hl : |lam| < 1 / (3 * Real.pi)) (m : ℕ) (sj : ℝ) :
    let d := (1 - 3 * Real.pi * |lam|) / 2
    let C0 := (1 - 9 * Real.pi ^ 2 * lam ^ 2 / (1 - d)) ^ (-(1 / 2 : ℝ))
    ∫⁻ w, s4_e (2 * lam ^ 2 * ((-(Ks (W sj w - W' 1 w)) + Ks (W sj w - W' 0 w)) -
      (∑ k ∈ range (2 ^ m), qy (W sj w - W' (s4_t m k) w) *
        ((W' (s4_t m (k + 1)) w).2 - (W' (s4_t m k) w).2)) +
      s4_ri lp Mp (W sj w) (fun t => W' t w) / 2) ^ 2) ∂P ≤
      ofReal (exp (8 * lam ^ 2 / d) * C0) := by
  intro d C0; have : IsProbabilityMeasure P := hW.1.1
  obtain ⟨hd, d5, hr, r9, -⟩ := s4_bp hl; set w2 := (1 - d) / 3; set w3 := 2 * (1 - d) / 3
  set r0 := 9 * Real.pi ^ 2 * lam ^ 2 / (1 - d); set c2 := 6 * lam ^ 2 / w2
  set al := 3 * lam ^ 2 / (4 * w3); have k0 : 0 < C0 := Real.rpow_pos_of_pos r9 _
  have hc2 : Real.pi ^ 2 * c2 / 2 = r0 := by dsimp [c2, w2, r0]; field_simp; ring
  have hal : 2 * al * (∫ y, ps y) ^ 2 = r0 := by rw [hpm]; dsimp [al, w3, r0]; field_simp; ring
  obtain ⟨_, u0, u1, u2, -, -, -, -⟩ := s4_ic hW
  have wm : Measurable fun w t => W' t w := s4_pl u1
  have lb : ∀ z, -Mp ≤ lp z := fun z => neg_le_of_abs_le ((ll z).trans (pb z.2))
  let Fq (p : (ℝ × ℝ) × (ℝ → ℝ × ℝ)) := ∑ k ∈ range (2 ^ m),
    qy (p.1 - p.2 (s4_t m k)) * ((p.2 (s4_t m (k + 1))).2 - (p.2 (s4_t m k)).2)
  have qm : Measurable Fq := s4_ms _ fun _ _ => (qc.measurable.comp (by fun_prop)).mul (by fun_prop)
  have hQb : ∫⁻ w, s4_e (c2 * Fq (W sj w, fun t => W' t w) ^ 2) ∂P ≤ ofReal C0 :=
    s4_qb hW qc qb (by positivity) hc2 hr m sj
  obtain ⟨plm, pe, hLb⟩ := s4_lb hW hpc hp0 p0 pb hpi (by positivity) hal hr sj
  exact s4_h3 k0 (qm.comp ((u0 sj).prodMk wm)) plm hQb hLb
    fun w => s4_pt hd d5 (kb _) (kb _) (by
      rw [s4_re lc lb _ (u2 w), pe, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        (lc.comp_continuousOn (continuousOn_const.sub (u2 w))).norm.integrableOn_Icc
        (hpc.comp_continuousOn (continuousOn_const.sub (hW.2.2.2.1.2.2.1 w))).integrableOn_Icc
        measurableSet_Icc fun _ _ => ll _))
private theorem s4_de0 (hW : IsIndepPlanarBMs W W' P) {Ks qy lp : ℝ × ℝ → ℝ} {ps : ℝ → ℝ}
    (k1 : Continuous Ks) (kb : ∀ z, |Ks z| ≤ 1)
    (hp : Continuous ps ∧ (∀ y, 0 ≤ ps y) ∧ (∃ M, 0 ≤ M ∧ ∀ y, ps y ≤ M) ∧
      Integrable ps ∧ ∫ y, ps y = 2 * Real.pi)
    (qc : Continuous qy) (lc : Continuous lp) (qb : ∀ z, |qy z| ≤ Real.pi / 2)
    (ll : ∀ z, |lp z| ≤ ps z.2) {lam : ℝ} (hl : |lam| < 1 / (3 * Real.pi)) (m : ℕ) :
    ∫⁻ w, s4_e (lam * s4_ds W W' Ks qy lp m w) ∂P ≤ ofReal (s4_bound lam) := by
  have : IsProbabilityMeasure P := hW.1.1
  obtain ⟨hpc, hp0, ⟨Mp, p0, pb⟩, hpi, hpm⟩ := hp
  set d := (1 - 3 * Real.pi * |lam|) / 2
  obtain ⟨_, _, _, r9, -⟩ := s4_bp hl; set r0 := 9 * Real.pi ^ 2 * lam ^ 2 / (1 - d)
  set C0 := (1 - r0) ^ (-(1 / 2 : ℝ)); have k0 : 0 < C0 := Real.rpow_pos_of_pos r9 _
  obtain ⟨_, u0, u1, u2, h0, -, -, -⟩ := s4_ic hW
  let U (w : O) (i : Fin 3) := s4_p4 W W' i.succ w
  have um : Measurable U := by fun_prop
  have lb : ∀ z, -Mp ≤ lp z := fun z => neg_le_of_abs_le ((ll z).trans (pb z.2))
  let Fq (p : (ℝ × ℝ) × (ℝ → ℝ × ℝ)) := ∑ k ∈ range (2 ^ m),
    qy (p.1 - p.2 (s4_t m k)) * ((p.2 (s4_t m (k + 1))).2 - (p.2 (s4_t m k)).2)
  have qm : Measurable Fq := s4_ms _ fun _ _ =>
    (qc.measurable.comp (by fun_prop)).mul (by fun_prop)
  let Fg (p : (ℝ × ℝ) × (ℝ → ℝ × ℝ)) := (-(Ks (p.1 - p.2 1)) +
    Ks (p.1 - p.2 0)) - Fq p + s4_ri lp Mp p.1 p.2 / 2
  have gm : Measurable Fg := (((k1.measurable.comp (by fun_prop)).neg.add
    (k1.measurable.comp (by fun_prop))).sub qm).add ((s4_rm lc Mp).div_const 2)
  have hu2 : Measurable fun u : Fin 3 → ℝ → ℝ => fun t => (u 1 t, u 2 t) :=
    s4_pl fun t => ((s4_pa t).comp
      (s4_pa 1)).prodMk ((s4_pa t).comp (s4_pa 2))
  have wm : Measurable fun w t => W' t w := s4_pl u1
  let G (j : Fin (2 ^ m)) (w : O) := Fg (W (s4_t m j) w, fun t => W' t w)
  have g1 : ∀ j, Measurable (G j) := fun _ => gm.comp ((u0 _).prodMk wm)
  have tl : ∀ j : Fin (2 ^ m), ∫⁻ w, s4_e (2 * lam ^ 2 * G j w ^ 2) ∂P ≤
      ofReal (exp (8 * lam ^ 2 / d) * C0) := fun j =>
    s4_tl hW kb hpc hp0 p0 pb hpi hpm qc lc qb ll hl m (s4_t m j)
  let h : ℝ := (1 : ℝ) / 2 ^ m
  let gj (j : Fin (2 ^ m)) (p : (Fin 3 → ℝ → ℝ) × (Fin j.1 → ℝ)) :=
    2 * lam * Fg ((∑ i : Fin j.1, p.2 i, p.1 0 (s4_t m j)), fun t => (p.1 1 t, p.1 2 t))
  have hgj : ∀ j, Measurable (gj j) := fun _ => measurable_const.mul (gm.comp
    (((s4_ms univ fun _ _ => by fun_prop).prodMk (by fun_prop)).prodMk (hu2.comp measurable_fst)))
  have hm := s4_em hW.1 um h0 m gj hgj
  let D1 := s4_d (fun t w => (W t w).1) m
  have hD1 : ∀ k, Measurable (D1 k) := fun _ => (hW.1.2.1 _).sub (hW.1.2.1 _)
  let Ms (w : O) := ∑ j : Fin (2 ^ m), (gj j (U w, fun i => D1 i w) * D1 j w -
    h / 2 * gj j (U w, fun i => D1 i w) ^ 2)
  let Vs (w : O) := ∑ j : Fin (2 ^ m), h * (2 * lam ^ 2 * G j w ^ 2)
  have mm : Measurable Ms := s4_ms univ fun j _ => by
    have hj : Measurable fun w => gj j (U w, fun i => D1 i w) :=
      (hgj j).comp (um.prodMk (s4_pl fun _ => hD1 _))
    exact (hj.mul (hD1 j)).sub (measurable_const.mul (hj.pow_const 2))
  have vm : Measurable Vs := s4_ms univ fun j _ => by have := g1 j; fun_prop
  have ae : (fun w => s4_e (lam * s4_ds W W' (Ks) qy lp m w)) =ᵐ[P]
      fun w => s4_e (Ms w / 2) * s4_e (Vs w / 2) :=
    (s4_di hW.1 m).2.2.2.mono fun w hn => by
      dsimp only; rw [← s4_e2]; congr 1
      have ge : ∀ j : Fin (2 ^ m), gj j (U w, fun i => D1 i w) = 2 * lam * G j w := fun j => by
        dsimp only [gj, G, U, s4_p4, Fin.succ]; rw [← hn j]
      have hds : s4_ds W W' (Ks) qy lp m w = ∑ j : Fin (2 ^ m), G j w * D1 j w := by
        dsimp only [s4_ds, s4_qs, G, Fg, Fq, D1]; rw [← Fin.sum_univ_eq_sum_range]
        exact sum_congr rfl fun _ _ => by rw [s4_re lc lb _ (u2 w)]
      dsimp only [Ms, Vs]; simp_rw [ge]; rw [hds, mul_sum, ← add_div, ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun _ _ => by ring
  have cs := lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    (s4_e1.comp (mm.div_const 2)).aemeasurable (s4_e1.comp (vm.div_const 2)).aemeasurable
  dsimp only [Function.comp_def] at cs; simp_rw [s4_e4, div_mul_cancel₀ _ (two_ne_zero' ℝ)] at cs
  rw [hm, one_div, ENNReal.one_rpow, one_mul] at cs
  have hv : ∫⁻ w, s4_e (Vs w) ∂P ≤ ofReal (exp (8 * lam ^ 2 / d) * C0) := by
    refine ((lintegral_mono fun w => ?_).trans_eq (lintegral_finsetSum univ
      (f := fun (j : Fin (2 ^ m)) w => ofReal h * s4_e (2 * lam ^ 2 * G j w ^ 2)) fun j _ =>
      measurable_const.mul (s4_e1.comp (measurable_const.mul ((g1 j).pow_const 2))))).trans
      ((sum_le_sum (g := fun _ => ofReal h * ofReal (exp (8 * lam ^ 2 / d) * C0))
        fun j _ => ?_).trans_eq ?_)
    · have hcv := convexOn_exp.map_sum_le (t := univ) (w := fun _ => h)
        (p := fun j : Fin (2 ^ m) => 2 * lam ^ 2 * G j w ^ 2) (fun _ _ => by positivity)
        (by simp [h]) (fun _ _ => mem_univ _)
      refine (ofReal_le_ofReal (by simpa [Vs, smul_eq_mul] using hcv)).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
      exact sum_congr rfl fun _ _ => ofReal_mul (by positivity)
    · exact (lintegral_const_mul _ (s4_e1.comp
        (measurable_const.mul ((g1 j).pow_const 2)))).trans_le (mul_le_mul_right (tl j) _)
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      rw [← ENNReal.ofReal_natCast, ← ofReal_mul (by positivity)]; simp [h]
  rw [lintegral_congr_ae ae]
  refine (cs.trans (ENNReal.rpow_le_rpow hv (by positivity))).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow (exp_pos _).le k0.le,
    ← exp_mul, ← Real.rpow_mul r9.le]; dsimp only [s4_bound, d, C0, r0]
  exact congrArg ofReal (congrArg₂ _ (congrArg exp (by ring)) (congrArg₂ _ rfl (by ring)))
private theorem s4_de (hW : IsIndepPlanarBMs W W' P) {e d0 : ℝ} (he : e ∈ Set.Ioo 0 (1 / 2))
    (hd0 : d0 ∈ Set.Ioo 0 (1 / 8)) {qy lp : ℝ × ℝ → ℝ} (qc : Continuous qy) (lc : Continuous lp)
    (qb : ∀ z, |qy z| ≤ Real.pi / 2) (ll : ∀ z, |lp z| ≤ s1_psiSmooth e d0 z.2) {lam : ℝ}
    (hl : |lam| < 1 / (3 * Real.pi)) (m : ℕ) :
    ∫⁻ w, s4_e (lam * s4_ds W W' (s1_Ksmooth e d0) qy lp m w) ∂P ≤ ofReal (s4_bound lam) :=
  s4_de0 hW (s4_Kc he hd0) (s1_Ksmooth_abs_le he hd0) (s1_psiSmooth_props he hd0) qc lc qb ll hl m
private noncomputable def s4_Fr (fx fy fz : ℝ × ℝ → ℝ) (M : ℝ) (m : ℕ) (z : ℝ × ℝ)
    (u : ℝ → ℝ × ℝ) : ℝ :=
  let d (k : Fin (2 ^ m)) := u (s4_t m (k + 1)) - u (s4_t m k)
  ((∑ k : Fin (2 ^ m), fx (z - u (s4_t m k)) * ((d k).1 ^ 2 - (1 : ℝ) / 2 ^ m)) / 2) ^ 2 +
  ((∑ k : Fin (2 ^ m), fz (z - u (s4_t m k)) * ((d k).2 ^ 2 - (1 : ℝ) / 2 ^ m)) / 2) ^ 2 +
  (∑ k : Fin (2 ^ m), fy (z - u (s4_t m k)) * ((d k).1 * (d k).2)) ^ 2 +
  (∑ k : Fin (2 ^ m), M * (|(d k).1| ^ 3 + |(d k).2| ^ 3)) ^ 2
private theorem s4_wr (hW : IsIndepPlanarBMs W W' P) {fx fy fz : ℝ × ℝ → ℝ} {M : ℝ} (m0 : 0 ≤ M)
    (xc : Continuous fx) (yc : Continuous fy) (zc : Continuous fz)
    (xb : ∀ z, |fx z| ≤ M) (yb : ∀ z, |fy z| ≤ M) (zb : ∀ z, |fz z| ≤ M)
    (m : ℕ) (z0 : ℝ × ℝ) :
    Integrable (fun w => s4_Fr fx fy fz M m z0 fun t => W' t w) P ∧
    ∫ w, s4_Fr fx fy fz M m z0 (fun t => W' t w) ∂P ≤
      (5 * s4_gc + 1) * M ^ 2 * ((1 : ℝ) / 2 ^ m) := by
  have : IsProbabilityMeasure P := hW.1.1; set h : ℝ := (1 : ℝ) / 2 ^ m
  have hh : 0 ≤ h := by positivity
  have hgc : 0 ≤ s4_gc := le_max_of_le_left (integral_nonneg fun _ => sq_nonneg _)
  let DX (k : Fin (2 ^ m)) := s4_d (fun t w => (W' t w).1) m k
  let DY (k : Fin (2 ^ m)) := s4_d (fun t w => (W' t w).2) m k
  obtain ⟨x1, x2, x3, x4⟩ := s4_di hW.2.2.1 m; obtain ⟨y1, y2, y3, y4⟩ := s4_di hW.2.2.2.1 m
  have xm := fun k => s4_mm hh (x1 k) (x2 k); have ym := fun k => s4_mm hh (y1 k) (y2 k)
  have xy : IndepFun (fun w k => DX k w) (fun w k => DY k w) P := (s4_ic hW).2.2.2.2.2.1.symm.comp
    (s4_pl fun _ => (s4_pa _).sub (s4_pa _))
    (s4_pl fun _ => (s4_pa _).sub (s4_pa _))
  have dg : ∀ (f : ℝ × ℝ → ℝ) (A B : Fin (2 ^ m) → O → ℝ), Continuous f → (∀ z, |f z| ≤ M) →
      (∀ k, Measurable (A k)) → (∀ k, Measurable (B k)) →
      (∀ k, P.map (A k) = gaussianReal 0 (toNNReal h)) →
      IndepFun (fun w k => B k w) (fun w k => A k w) P → iIndepFun A P →
      Integrable (fun w => ((∑ k : Fin (2 ^ m), f (z0.1 - ∑ i : Fin k.1,
        A ⟨i.1, i.2.trans k.2⟩ w, z0.2 - ∑ i : Fin k.1, B ⟨i.1, i.2.trans k.2⟩ w) *
        (A k w ^ 2 - h)) / 2) ^ 2) P ∧
      ∫ w, ((∑ k : Fin (2 ^ m), f (z0.1 - ∑ i : Fin k.1, A ⟨i.1, i.2.trans k.2⟩ w,
        z0.2 - ∑ i : Fin k.1, B ⟨i.1, i.2.trans k.2⟩ w) * (A k w ^ 2 - h)) / 2) ^ 2 ∂P ≤
        s4_gc / 2 * M ^ 2 * h := fun f A B fc fb a1 b1 a2 ba a3 => by
    let g (k : Fin (2 ^ m)) (p : (Fin (2 ^ m) → ℝ) × (Fin k.1 → ℝ)) :=
      f (z0.1 - ∑ i : Fin k.1, p.2 i, z0.2 - ∑ i : Fin k.1, p.1 ⟨i.1, i.2.trans k.2⟩)
    have v4 : ∀ k, Measurable (g k) := fun _ => fc.measurable.comp
      ((measurable_const.sub (s4_ms univ fun _ _ => by fun_prop)).prodMk
       (measurable_const.sub (s4_ms univ fun _ _ => by fun_prop)))
    have v5 : ∀ k : Fin (2 ^ m), Integrable (fun w => g k (fun i => B i w,
        fun i => A ⟨i.1, i.2.trans k.2⟩ w) ^ 2) P ∧
        ∫ w, g k (fun i => B i w, fun i => A ⟨i.1, i.2.trans k.2⟩ w) ^ 2 ∂P ≤ M ^ 2 := fun k =>
      s4_ib ((v4 k).comp ((s4_pl b1).prodMk
        (s4_pl fun _ => a1 _))).aestronglyMeasurable m0 fun _ => fb _
    have ho := s4_aq (by fun_prop) a1 ba a3 (q := fun x => x ^ 2 - h) (by fun_prop)
      (fun k => (s4_mm hh (a1 k) (a2 k)).2.1) (fun k => by
        rw [integral_sub (s4_mm hh (a1 k) (a2 k)).1 (integrable_const _),
          (s4_mm hh (a1 k) (a2 k)).2.2.2.2.1]; simp)
      (fun k => (s4_mm hh (a1 k) (a2 k)).2.2.2.2.2.1) g v4 fun k => (v5 k).1
    refine ⟨(ho.1.div_const 4).congr (ae_of_all _ fun _ => by dsimp; ring), ?_⟩
    simp_rw [div_pow]; rw [integral_div]
    have hs := ho.2.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => (v5 k).2)
      (by positivity))
    have he : s4_gc * h ^ 2 * (∑ _ : Fin (2 ^ m), M ^ 2) / 4 = s4_gc / 4 * M ^ 2 * h := by
      rw [show s4_gc * h ^ 2 = s4_gc * h * h by ring, mul_assoc, s4_av]; ring
    linarith [show 0 ≤ s4_gc / 4 * M ^ 2 * h by positivity]
  obtain ⟨hi1, hb1⟩ := dg fx DX DY xc xb x1 y1 x2 xy.symm x3
  have hd2 := dg (fun z => fz (z0.1 - z0.2 + z.2, z0.2 - z0.1 + z.1)) DY DX
    (zc.comp (by fun_prop)) (fun _ => zb _) y1 x1 y2 xy y3
  simp_rw [show ∀ a b c : ℝ, a - b + (b - c) = a - c from fun _ _ _ => by ring] at hd2
  obtain ⟨hi2, hb2⟩ := hd2
  let zk' (k : Fin (2 ^ m)) (w : O) : ℝ × ℝ := (z0.1 - ∑ i : Fin k.1, DX ⟨i.1, i.2.trans k.2⟩ w,
     z0.2 - ∑ i : Fin k.1, DY ⟨i.1, i.2.trans k.2⟩ w)
  have hA3 : ∀ k : Fin (2 ^ m), Integrable (fun w => (fy (zk' k w) * DX k w) ^ 2) P ∧
      ∫ w, (fy (zk' k w) * DX k w) ^ 2 ∂P ≤ M ^ 2 * h := fun k => by
    have hm := xm k
    obtain ⟨hi, hl⟩ := s4_mn (f := fun w => (fy (zk' k w) * DX k w) ^ 2)
      (((yc.measurable.comp ((measurable_const.sub
      (s4_ms univ fun _ _ => x1 _)).prodMk (measurable_const.sub
      (s4_ms univ fun _ _ => y1 _)))).mul (x1 k)).pow_const 2).aestronglyMeasurable
      (hm.1.const_mul (M ^ 2)) (fun _ => sq_nonneg _) fun _ => by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right
          (sq_le_sq.mpr (by rw [abs_of_nonneg m0]; exact yb _)) (sq_nonneg _)
    exact ⟨hi, hl.trans_eq (by rw [integral_const_mul, hm.2.2.2.2.1])⟩
  have ho3 := s4_aq (by fun_prop) y1 xy y3 measurable_id
    (fun k => (ym k).1) (fun k => (ym k).2.2.2.1)
    (fun k => (ym k).2.2.2.2.1.le)
    (fun k p => fy (z0.1 - ∑ i : Fin k.1, p.1 ⟨i.1, i.2.trans k.2⟩,
      z0.2 - ∑ i : Fin k.1, p.2 i) * p.1 k)
    (fun _ => (yc.measurable.comp ((measurable_const.sub (s4_ms univ fun _ _ =>
      by fun_prop)).prodMk (measurable_const.sub (s4_ms univ fun _ _ => by fun_prop)))).mul
      (by fun_prop)) fun k => (hA3 k).1
  have hi3 : Integrable (fun w => (∑ k : Fin (2 ^ m), fy (zk' k w) * (DX k w * DY k w)) ^ 2) P :=
    by simpa only [id_eq, mul_assoc] using ho3.1
  have hb3 : ∫ w, (∑ k : Fin (2 ^ m), fy (zk' k w) * (DX k w * DY k w)) ^ 2 ∂P ≤ M ^ 2 * h := by
    simp_rw [← mul_assoc]; exact (ho3.2.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun k _ => (hA3 k).2) hh)).trans_eq (by simp [h])
  have h6i : ∀ k, Integrable (fun w => DX k w ^ 6 + DY k w ^ 6) P := fun k =>
    (xm k).2.2.1.add (ym k).2.2.1
  have hd4 := (integrable_finsetSum univ fun k _ => h6i k).const_mul ((2 : ℝ) ^ m * (2 * M ^ 2))
  have hp4 : ∀ w, (∑ k : Fin (2 ^ m), M * (|DX k w| ^ 3 + |DY k w| ^ 3)) ^ 2 ≤
      (2 : ℝ) ^ m * (2 * M ^ 2) * ∑ k : Fin (2 ^ m), (DX k w ^ 6 + DY k w ^ 6) := fun w => by
    rw [mul_assoc, mul_sum]
    have cs : (∑ k : Fin (2 ^ m), M * (|DX k w| ^ 3 + |DY k w| ^ 3)) ^ 2 ≤
        (2 : ℝ) ^ m * ∑ k : Fin (2 ^ m), (M * (|DX k w| ^ 3 + |DY k w| ^ 3)) ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin (2 ^ m))) (fun _ => (1 : ℝ))
        fun k => M * (|DX k w| ^ 3 + |DY k w| ^ 3)
    refine cs.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by positivity))
    have h6 : ∀ x : ℝ, (|x| ^ 3) ^ 2 = x ^ 6 := fun x => by
      rw [show (|x| ^ 3) ^ 2 = (|x| ^ 2) ^ 3 by ring, sq_abs]; ring
    rw [mul_pow]; nlinarith [h6 (DX k w), h6 (DY k w), sq_nonneg (|DX k w| ^ 3 - |DY k w| ^ 3)]
  obtain ⟨hi4, hl4⟩ := s4_mn ((s4_ms univ fun k _ => measurable_const.mul
    (((x1 k).abs.pow_const 3).add ((y1 k).abs.pow_const 3))).pow_const 2).aestronglyMeasurable
    hd4 (fun _ => sq_nonneg _) hp4
  have hb4 : ∫ w, (∑ k : Fin (2 ^ m), M * (|DX k w| ^ 3 + |DY k w| ^ 3)) ^ 2 ∂P ≤
      4 * s4_gc * M ^ 2 * h := hl4.trans (by
    rw [integral_const_mul, integral_finsetSum univ fun k _ => h6i k]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => (integral_add (xm k).2.2.1
      (ym k).2.2.1).trans_le (add_le_add (xm k).2.2.2.2.2.2 (ym k).2.2.2.2.2.2))
      (by positivity)).trans_eq ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    dsimp only [h]; field_simp; ring)
  have ae : (fun w => ((∑ k : Fin (2 ^ m), fx (zk' k w) * (DX k w ^ 2 - h)) / 2) ^ 2 +
      ((∑ k : Fin (2 ^ m), fz (zk' k w) * (DY k w ^ 2 - h)) / 2) ^ 2 +
      (∑ k : Fin (2 ^ m), fy (zk' k w) * (DX k w * DY k w)) ^ 2 +
      (∑ k : Fin (2 ^ m), M * (|DX k w| ^ 3 + |DY k w| ^ 3)) ^ 2) =ᵐ[P]
      fun w => s4_Fr fx fy fz M m z0 fun t => W' t w := by
    filter_upwards [x4, y4] with w hx hy
    dsimp only [s4_Fr, DX, DY, h, s4_d]
    have zk0 : ∀ k : Fin (2 ^ m), zk' k w = z0 - W' (s4_t m k) w := fun k =>
      Prod.ext (by dsimp only [zk']; rw [← hx k]; rfl) (by dsimp only [zk']; rw [← hy k]; rfl)
    simp_rw [zk0]; rfl
  refine ⟨(((hi1.add hi2).add hi3).add hi4).congr ae, (integral_congr_ae ae).symm.trans_le
    (((integral_add ((hi1.add hi2).add hi3) hi4).trans (congrArg (· + _)
      ((integral_add (hi1.add hi2) hi3).trans (congrArg (· + _)
        (integral_add hi1 hi2))))).trans_le
      ((add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4).trans_eq (by ring)))⟩
private noncomputable def s4_r5 (lp : ℝ × ℝ → ℝ) (m : ℕ) (z : ℝ × ℝ) (u : ℝ → ℝ × ℝ) : ℝ :=
  (((1 : ℝ) / 2 ^ m) * ∑ k ∈ range (2 ^ m), lp (z - u (s4_t m k)) -
    ∫ t in Icc (0 : ℝ) 1, lp (z - u t)) / 2
private theorem s4_rr
    (hW : IsIndepPlanarBMs W W' P) {lp : ℝ × ℝ → ℝ} (lc : Continuous lp) {B : ℝ} (q0 : 0 ≤ B)
    (lb : ∀ z, |lp z| ≤ B) :
    let r5 (m : ℕ) (s : ℝ) (w : O) := s4_r5 lp m (W s w) fun t => W' t w
    (∀ m (j : Fin (2 ^ m)), Integrable (fun w => r5 m (s4_t m j) w ^ 2) P) ∧
    Tendsto (fun m => ((1 : ℝ) / 2 ^ m) * ∑ j : Fin (2 ^ m), ∫ w, r5 m (s4_t m j) w ^ 2 ∂P)
      atTop (nhds 0) := by
  have : IsProbabilityMeasure P := hW.1.1; obtain ⟨-, u0, u1, u2, -⟩ := s4_ic hW
  let r5 (m : ℕ) (s : ℝ) (w : O) := s4_r5 lp m (W s w) fun t => W' t w
  have v1 : ∀ m s w, |r5 m s w| ≤ B := fun m s w => by
    dsimp only [r5, s4_r5, s4_t]; rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]
    exact (div_le_iff₀' (zero_lt_two' ℝ)).mpr (s4_dyadic_riemann_abs_le
      (f := fun t => lp (W s w - W' t w)) (lc.comp_continuousOn (continuousOn_const.sub (u2 w)))
      m (by positivity : 0 ≤ 2 * B) fun k _ t _ => (abs_sub_le _ 0 _).trans (by
        rw [sub_zero, zero_sub, abs_neg]
        exact (add_le_add (lb _) (lb _)).trans_eq (two_mul B).symm))
  have hdm : ∀ m s, Measurable fun w => |r5 m s w| := fun m s =>
    (((measurable_const.mul (s4_ms _ fun _ _ => lc.measurable.comp ((u0 s).sub (u1 _)))).sub
      (s4_lm hW lc (fun z => neg_le_of_abs_le (lb z)) s)).div_const 2).abs
  have v3 : ∀ m (j : Fin (2 ^ m)), Integrable (fun w => r5 m (s4_t m j) w ^ 2) P := fun m j =>
    (integrable_const (B ^ 2)).mono' (((hdm m (s4_t m j)).pow_const 2).aestronglyMeasurable.congr
        (ae_of_all _ fun _ => sq_abs _)) (ae_of_all _ fun w => by
      rw [norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (v1 _ _ w) 2)
  let dm (m : ℕ) (w : O) := (univ : Finset (Fin (2 ^ m))).sup' univ_nonempty
    fun j => |r5 m (s4_t m j) w|
  have m1 : ∀ m, Measurable (dm m) := fun m => by
    have h := measurable_sup' (s := (univ : Finset (Fin (2 ^ m)))) univ_nonempty
      (f := fun (j : Fin (2 ^ m)) w => |r5 m (s4_t m j) w|) fun j _ => hdm m (s4_t m j)
    convert h using 1; ext; simp [dm, Finset.sup'_apply]
  have m2 : ∀ m w, 0 ≤ dm m w ∧ dm m w ≤ B := fun m w =>
    ⟨(abs_nonneg _).trans (le_sup' (f := fun j : Fin (2 ^ m) => |r5 m (s4_t m j) w|)
      (mem_univ ⟨0, by positivity⟩)), sup'_le _ _ fun _ _ => v1 _ _ w⟩
  have pt : ∀ w, Tendsto (fun m => dm m w ^ 2) atTop (nhds 0) := fun w => by
    suffices h1 : Tendsto (fun m => dm m w) atTop (nhds 0) by simpa using h1.pow 2
    have hWc : ContinuousOn (fun p : ℝ × ℝ => lp (W p.1 w - W' p.2 w))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      lc.comp_continuousOn ((((hW.1.2.2.1 w).prodMk (hW.2.1.2.2.1 w)).comp continuousOn_fst
        fun _ h => h.1).sub ((u2 w).comp continuousOn_snd fun _ h => h.2))
    rw [Metric.tendsto_atTop]; intro e he; obtain ⟨d, hd, hc⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hWc) e he
    obtain ⟨R, hR⟩ := s4_pw hd
    refine ⟨R, fun m hm => ?_⟩; rw [dist_eq, sub_zero, abs_of_nonneg (m2 m w).1]
    refine (sup'_le _ _ fun j _ => ?_).trans_lt (half_lt_self he)
    dsimp only [r5, s4_r5]; rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]
    exact div_le_div_of_nonneg_right (s4_rb (f := fun t => lp (W (s4_t m j) w - W' t w))
      (lc.comp_continuousOn (continuousOn_const.sub (u2 w))) he.le (fun s hs t ht h => by
        simpa only [dist_eq] using (hc (s4_t m j, s) ⟨s4_tm j.2.le, hs⟩
          (s4_t m j, t) ⟨s4_tm j.2.le, ht⟩ (by simpa [Prod.dist_eq, hd] using h)).le)
      (hR m hm)) zero_le_two
  refine ⟨v3, squeeze_zero (fun _ => mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)) (fun m => ?_)
    (show Tendsto (fun m => ∫ w, dm m w ^ 2 ∂P) atTop (nhds 0) by
      simpa using tendsto_integral_of_dominated_convergence (fun _ => B ^ 2)
        (fun m => ((m1 m).pow_const 2).aestronglyMeasurable) (integrable_const (B ^ 2))
        (fun m => ae_of_all _ fun w => by
          rw [norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (m2 m w).1 (m2 m w).2 2) (ae_of_all _ pt))⟩
  have m3 := (s4_ib (P := P) (m1 m).aestronglyMeasurable q0 fun w => by
    rw [abs_of_nonneg (m2 m w).1]; exact (m2 m w).2).1
  exact (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => integral_mono (v3 m j) m3 fun w => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
      (le_sup' (f := fun i : Fin (2 ^ m) => |r5 m (s4_t m i) w|) (mem_univ j)) 2)
    (by positivity)).trans_eq (s4_av _)
private theorem s4_dt (hW :
    IsIndepPlanarBMs W W' P) {e d0 : ℝ} (he : e ∈ Set.Ioo 0 (1 / 2)) (hd0 : d0 ∈ Set.Ioo 0 (1 / 8))
    {kx qy fx fy fz : ℝ × ℝ → ℝ} {M : ℝ} (m0 : 0 ≤ M) (c0 : Continuous kx) (qc : Continuous
    qy) (xc : Continuous fx) (yc : Continuous fy) (zc : Continuous fz) (mb : ∀ z, |kx z| ≤ M ∧
    |qy z| ≤ Real.pi / 2 ∧ |fx z| ≤ M ∧ |fy z| ≤ M ∧ |fz z| ≤ M) (ht : ∀ z v : ℝ × ℝ,
    |-(s1_Ksmooth e d0 (z - v)) + s1_Ksmooth e d0 z - (kx z * v.1 + qy z * v.2 - (fx z * v.1 ^ 2 +
    2 * fy z * v.1 * v.2 + fz z * v.2 ^ 2) / 2)| ≤ M * (|v.1| ^ 3 + |v.2| ^ 3)) : (∀ m, Integrable
    (fun w => (dyadicDoubleSum (fun z u => kx (z - u)) W W' m w - s4_ds W W' (s1_Ksmooth e d0) qy
    (fun z => fx z + fz z) m w) ^ 2) P) ∧ Tendsto (fun m => ∫ w, (dyadicDoubleSum (fun z u => kx
    (z - u)) W W' m w - s4_ds W W' (s1_Ksmooth e d0) qy (fun z => fx z + fz z) m w) ^ 2 ∂P) atTop
    (nhds 0) := by
  have : IsProbabilityMeasure P := hW.1.1; have k1 := s4_Kc he hd0
  have hgc : 0 ≤ s4_gc := le_max_of_le_left (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨hFm, u0, u1, u2, -⟩ := s4_ic hW
  let lp (z : ℝ × ℝ) := fx z + fz z; have lc : Continuous lp := xc.add zc
  have lb : ∀ z, |lp z| ≤ 2 * M := fun z =>
    (abs_add_le _ _).trans ((add_le_add (mb z).2.2.1 (mb z).2.2.2.2).trans_eq (two_mul M).symm)
  obtain ⟨ri, rt⟩ := s4_rr hW lc (by positivity) lb; set C1 := 5 * s4_gc + 1
  let r5 (m : ℕ) (j : Fin (2 ^ m)) (w : O) := s4_r5 lp m (W (s4_t m j) w) fun t => W' t w
  have hst : ∀ m : ℕ, Integrable (fun w => (dyadicDoubleSum (fun z u => kx (z - u)) W W' m w -
      s4_ds W W' (s1_Ksmooth e d0) qy lp m w) ^ 2) P ∧
      ∫ w, (dyadicDoubleSum (fun z u => kx (z - u)) W W' m w -
        s4_ds W W' (s1_Ksmooth e d0) qy lp m w) ^ 2 ∂P ≤
      5 * C1 * M ^ 2 * ((1 : ℝ) / 2 ^ m) + 5 * (((1 : ℝ) / 2 ^ m) *
        ∑ j : Fin (2 ^ m), ∫ w, r5 m j w ^ 2 ∂P) := fun m => by
    set h : ℝ := (1 : ℝ) / 2 ^ m
    let er (j : Fin (2 ^ m)) (w : O) :=
      let z := W (s4_t m j) w
      (∑ k ∈ range (2 ^ m), kx (z - W' (s4_t m k) w) * s4_d (fun t w => (W' t w).1) m k w) -
      ((-(s1_Ksmooth e d0 (z - W' 1 w)) + s1_Ksmooth e d0 (z - W' 0 w)) -
        s4_qs qy m z (fun t => W' t w) +
        (∫ t in Icc (0 : ℝ) 1, lp (z - W' t w)) / 2)
    have ef : ∀ j : Fin (2 ^ m), ∃ f : ℝ × (Fin 3 → ℝ → ℝ) → ℝ, Measurable f ∧
        er j = fun w => f ((W (s4_t m j) w).1, fun i => s4_p4 W W' i.succ w) := fun j => by
      let up (p : ℝ × (Fin 3 → ℝ → ℝ)) (t : ℝ) : ℝ × ℝ := (p.2 1 t, p.2 2 t)
      have hup : Measurable up := s4_pl fun _ => by fun_prop
      let zp (p : ℝ × (Fin 3 → ℝ → ℝ)) : ℝ × ℝ := (p.1, p.2 0 (s4_t m j))
      have hzp : Measurable zp := by fun_prop
      have hz : ∀ t, Measurable fun p => zp p - up p t := fun _ => hzp.sub (by fun_prop)
      refine ⟨fun p => (∑ k ∈ range (2 ^ m), kx (zp p - up p (s4_t m k)) *
          (p.2 1 (s4_t m (k + 1)) - p.2 1 (s4_t m k))) -
        ((-(s1_Ksmooth e d0 (zp p - up p 1)) + s1_Ksmooth e d0 (zp p - up p 0)) -
          s4_qs qy m (zp p) (up p) + s4_ri lp (2 * M) (zp p) (up p) / 2),
        (s4_ms _ fun _ _ => (c0.measurable.comp (hz _)).mul (by fun_prop)).sub
          ((((k1.measurable.comp (hz 1)).neg.add (k1.measurable.comp (hz 0))).sub
            (s4_ms _ fun _ _ => (qc.measurable.comp (hz _)).mul (by fun_prop))).add
            (((s4_rm lc (2 * M)).comp (hzp.prodMk hup)).div_const 2)),
        funext fun w => by
          have hr := s4_re lc (fun z => neg_le_of_abs_le (lb z)) (W (s4_t m j) w) (u2 w)
          dsimp only [er, zp, up, s4_p4, s4_d]
          exact congrArg (fun x => _ - (_ - _ + x / 2)) hr.symm⟩
    have heb : ∀ j : Fin (2 ^ m), Integrable (fun w => er j w ^ 2) P ∧
        ∫ w, er j w ^ 2 ∂P ≤ 5 * C1 * M ^ 2 * h + 5 * ∫ w, r5 m j w ^ 2 ∂P := fun j => by
      let Fr (p : (ℝ × ℝ) × (ℝ → ℝ × ℝ)) := s4_Fr fx fy fz M m p.1 p.2
      have fm : Measurable Fr := (((((s4_ms univ fun _ _ =>
          (xc.measurable.comp (by fun_prop)).mul (by fun_prop)).div_const 2).pow_const 2).add
        (((s4_ms univ fun _ _ => (zc.measurable.comp (by fun_prop)).mul
          (by fun_prop)).div_const 2).pow_const 2)).add
        ((s4_ms univ fun _ _ => (yc.measurable.comp (by fun_prop)).mul
          (by fun_prop)).pow_const 2)).add
        ((s4_ms univ fun _ _ => by fun_prop).pow_const 2)
      obtain ⟨hFi, hFl⟩ := s4_ci (u0 _) (s4_pl u1) (s4_iw hW _) fm
        (fun _ => by dsimp only [Fr, s4_Fr]; positivity) (by positivity) fun z0 =>
          s4_wr hW m0 xc yc zc (fun z => (mb z).2.2.1) (fun z => (mb z).2.2.2.1)
            (fun z => (mb z).2.2.2.2) m z0
      have pt : ∀ w, er j w ^ 2 ≤
          5 * Fr (W (s4_t m j) w, fun t => W' t w) + 5 * r5 m j w ^ 2 := fun w => by
        set z := W (s4_t m j) w
        let zk (k : Fin (2 ^ m)) := z - W' (s4_t m k) w
        let dp (k : Fin (2 ^ m)) := W' (s4_t m (k + 1)) w - W' (s4_t m k) w
        let dk (k : Fin (2 ^ m)) :=
          -(s1_Ksmooth e d0 (z - W' (s4_t m (k + 1)) w)) + s1_Ksmooth e d0 (zk k)
        have tl : -(s1_Ksmooth e d0 (z - W' 1 w)) + s1_Ksmooth e d0 (z - W' 0 w) = ∑ k, dk k := by
          suffices ∀ n, -(s1_Ksmooth e d0 (z - W' (s4_t m n) w)) +
              s1_Ksmooth e d0 (z - W' (s4_t m 0) w) = ∑ k ∈ range n,
              (-(s1_Ksmooth e d0 (z - W' (s4_t m (k + 1)) w)) +
                s1_Ksmooth e d0 (z - W' (s4_t m k) w)) by
            have h0 := this (2 ^ m); rw [← Fin.sum_univ_eq_sum_range] at h0
            simpa [s4_t, dk, zk] using h0
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [sum_range_succ, ← ih]; ring
        set rm := ∑ k, (dk k - (kx (zk k) * (dp k).1 + qy (zk k) * (dp k).2 -
          (fx (zk k) * (dp k).1 ^ 2 + 2 * fy (zk k) * (dp k).1 * (dp k).2 +
            fz (zk k) * (dp k).2 ^ 2) / 2))
        set r1 := (∑ k, fx (zk k) * ((dp k).1 ^ 2 - h)) / 2
        set r2 := (∑ k, fz (zk k) * ((dp k).2 ^ 2 - h)) / 2
        set r3 := ∑ k, fy (zk k) * ((dp k).1 * (dp k).2)
        set r4 := ∑ k, M * (|(dp k).1| ^ 3 + |(dp k).2| ^ 3)
        have : |rm| ≤ r4 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by
          simpa [dk, zk, dp, sub_sub_sub_cancel_left] using ht (zk k) (dp k))
        have : rm ^ 2 ≤ r4 ^ 2 := sq_le_sq.mpr (this.trans (le_abs_self r4))
        have hid : er j w = -rm + r1 + r2 + r3 + r5 m j w := by
          have h1 : er j w - r5 m j w = ∑ k, (kx (zk k) * (dp k).1 - dk k +
              qy (zk k) * (dp k).2 - h * lp (zk k) / 2) := by
            dsimp only [er, r5, s4_r5, s4_qs, z, s4_d, h]; rw [tl]
            simp_rw [← Fin.sum_univ_eq_sum_range]
            rw [show ∀ a b c i s : ℝ, a - (b - c + i / 2) - (s - i) / 2 = a - b + c - s / 2
              from fun _ _ _ _ _ => by ring, mul_sum, sum_div]
            rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]; rfl
          have h2 : -rm + r1 + r2 + r3 = ∑ k, (kx (zk k) * (dp k).1 - dk k +
              qy (zk k) * (dp k).2 - h * lp (zk k) / 2) := by
            dsimp only [rm, r1, r2, r3, lp]; rw [← sum_neg_distrib, sum_div, sum_div,
              ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
            exact sum_congr rfl fun _ _ => by ring
          exact eq_add_of_sub_eq (h1.trans h2.symm)
        have q5 : ∀ a b c q u v : ℝ, u ^ 2 ≤ q ^ 2 →
            (-u + a + b + c + v) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + q ^ 2) + 5 * v ^ 2 :=
          fun a b c q u v hq => have : 0 ≤ q ^ 2 - u ^ 2 := sub_nonneg.mpr hq
            sub_nonneg.mp ((by positivity : 0 ≤ 5 * (q ^ 2 - u ^ 2) + (u + a) ^ 2 + (u + b) ^ 2 +
              (u + c) ^ 2 + (u + v) ^ 2 + (a - b) ^ 2 + (a - c) ^ 2 + (a - v) ^ 2 + (b - c) ^ 2 +
              (b - v) ^ 2 + (c - v) ^ 2).trans_eq (by ring))
        rw [hid]; exact q5 r1 r2 r3 r4 rm (r5 m j w) this
      obtain ⟨fj, jm, je⟩ := ef j
      have h51 : Integrable (fun w => 5 * Fr (W (s4_t m j) w, fun t => W' t w)) P := hFi.const_mul 5
      have h52 : Integrable (fun w => 5 * r5 m j w ^ 2) P := (ri m j).const_mul 5
      obtain ⟨hi, hl⟩ := s4_mn (f := fun w => er j w ^ 2)
        (g := fun w => 5 * Fr (W (s4_t m j) w, fun t => W' t w) + 5 * r5 m j w ^ 2)
        ((je ▸ jm.comp ((hW.1.2.1 _).prodMk (by fun_prop)) :
          Measurable (er j)).pow_const 2).aestronglyMeasurable (h51.add h52)
        (fun _ => sq_nonneg _) pt
      refine ⟨hi, hl.trans ?_⟩
      rw [integral_add h51 h52, integral_const_mul, integral_const_mul]
      exact add_le_add ((mul_le_mul_of_nonneg_left hFl (by norm_num)).trans_eq (by ring)) le_rfl
    have ho := s4_it hW m er ef fun j => (heb j).1
    have hfq : (fun w => (dyadicDoubleSum (fun z u => kx (z - u)) W W' m w -
        s4_ds W W' (s1_Ksmooth e d0) qy lp m w) ^ 2) = fun w =>
        (∑ j : Fin (2 ^ m), er j w * s4_d (fun t w => (W t w).1) m j w) ^ 2 := funext fun _ => by
      congr 1; dsimp only [dyadicDoubleSum, s4_ds, s4_qs, er, s4_d]
      simp_rw [s4_ts, s4_t, ← sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun _ _ => by
        rw [sub_mul, sum_mul]; congr 1; exact sum_congr rfl fun _ _ => by ring
    rw [hfq]; refine ⟨ho.1, ho.2.trans ((mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => (heb j).2) (by positivity)).trans_eq ?_)⟩
    rw [sum_add_distrib, mul_add, s4_av, ← mul_sum, mul_left_comm]
  refine ⟨fun m => (hst m).1,
    squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun m => (hst m).2) ?_⟩
  have h0 : Tendsto (fun m : ℕ => 5 * C1 * M ^ 2 * ((1 : ℝ) / 2 ^ m)) atTop (nhds 0) := by
    simpa [one_div] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (5 * C1 * M ^ 2)
  simpa only [add_zero, mul_zero] using h0.add (rt.const_mul 5)
private theorem s4_n2 {f : O → ℝ} (hf : MemLp f 2 P)
    : eLpNorm f 2 P = ofReal (sqrt (∫ w, f w ^ 2 ∂P)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp [one_div]
private theorem s4_nt {f : ℕ → O → ℝ} {g : O → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hg : AEStronglyMeasurable g P)
    (hi : ∀ n, Integrable (fun w => (f n w - g w) ^ 2) P)
    (ht : Tendsto (fun n => ∫ w, (f n w - g w) ^ 2 ∂P) atTop (nhds 0)) :
    Tendsto (fun n => eLpNorm (f n - g) 2 P) atTop (nhds 0) := by
  simp_rw [fun n => s4_n2 ((memLp_two_iff_integrable_sq ((hf n).sub hg)).mpr (hi n))]
  have h := ((continuous_ofReal.comp Real.continuous_sqrt).tendsto 0).comp ht
  simpa only [Function.comp_def, Pi.sub_apply, Real.sqrt_zero, ofReal_zero] using h
private theorem s4_el {f : ℕ → O → ℝ} {f0 : O → ℝ}
    (hfm : ∀ n, AEStronglyMeasurable (f n) P) (hf0 : AEStronglyMeasurable f0 P) (hi : ∀ n,
    Integrable (fun w => (f n w - f0 w) ^ 2) P) (l2 : Tendsto (fun n => ∫ w, (f n w - f0 w) ^ 2 ∂P)
    atTop (nhds 0)) {lam : ℝ} {C : ENNReal} (hb : ∀ n, ∫⁻ w, s4_e (lam * f n w) ∂P ≤ C) : ∫⁻ w, s4_e
    (lam * f0 w) ∂P ≤ C := by
  obtain ⟨ns, -, ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hfm hf0
    (s4_nt hfm hf0 hi l2)).exists_seq_tendsto_ae
  calc ∫⁻ w, s4_e (lam * f0 w) ∂P
      = ∫⁻ w, liminf (fun k => s4_e (lam * f (ns k) w)) atTop ∂P :=
        lintegral_congr_ae (ae.mono fun _ hw => ((continuous_ofReal.tendsto _).comp
          ((Real.continuous_exp.tendsto _).comp (hw.const_mul lam))).liminf_eq.symm)
    _ ≤ liminf (fun k => ∫⁻ w, s4_e (lam * f (ns k) w) ∂P) atTop :=
        lintegral_liminf_le' fun k => s4_e1.comp_aemeasurable
          ((hfm (ns k)).aemeasurable.const_mul _)
    _ ≤ C := liminf_le_of_le (by isBoundedDefault) fun _ h =>
        let ⟨k, hk⟩ := h.exists; hk.trans (hb (ns k))
private theorem s4_bd (hW :
    IsIndepPlanarBMs W W' P) {K : ℝ × ℝ → ℝ × ℝ → ℝ} (k1 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
    K p.1 p.2) {B : ℝ} (q0 : 0 ≤ B) (k2 : ∀ z u, |K z u| ≤ B) (m : ℕ) : MemLp (dyadicDoubleSum K W
    W' m) 2 P ∧ ∫ w, dyadicDoubleSum K W W' m w ^ 2 ∂P ≤ B ^ 2 := by
  have : IsProbabilityMeasure P := hW.1.1; obtain ⟨-, u0, u1, -⟩ := s4_ic hW
  have sw : IsIndepPlanarBMs W' W P := ⟨hW.2.2.1, hW.2.2.2.1, hW.1, hW.2.1, by
    let s : Fin 4 → Fin 4 := fun c => match c with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
    have hs : Function.Injective s := fun a b h => by
      fin_cases a <;> fin_cases b <;> cases h <;> rfl
    convert hW.2.2.2.2.precomp hs using 1; ext c; fin_cases c <;> rfl⟩
  let D' := s4_d (fun t w => (W' t w).1) m
  have hz0 : ∀ z0, Integrable (fun w =>
      (∑ k : Fin (2 ^ m), K z0 (W' (s4_t m k) w) * D' k w) ^ 2) P ∧
      ∫ w, (∑ k : Fin (2 ^ m), K z0 (W' (s4_t m k) w) * D' k w) ^ 2 ∂P ≤ B ^ 2 := fun z0 => by
    have hk := fun k : Fin (2 ^ m) => s4_ib (P := P) (f := fun w => K z0 (W' (s4_t m k) w))
      (k1.measurable.comp (measurable_const.prodMk (u1 (s4_t m k)))).aestronglyMeasurable q0
      fun _ => k2 _ _
    have hs := s4_it sw m (fun k w => K z0 (W' (s4_t m k) w)) (fun k =>
      ⟨fun p => K z0 (p.1, p.2 0 (s4_t m k)), k1.measurable.comp (measurable_const.prodMk
        (measurable_fst.prodMk ((s4_pa _).comp
          ((s4_pa 0).comp measurable_snd)))), rfl⟩) fun k => (hk k).1
    exact ⟨hs.1, (hs.2.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => (hk k).2)
      (by positivity))).trans_eq (s4_av _)⟩
  let ig (j : Fin (2 ^ m)) (w : O) :=
    ∑ k : Fin (2 ^ m), K (W (s4_t m j) w) (W' (s4_t m k) w) * D' k w
  have ib : ∀ j, Integrable (fun w => ig j w ^ 2) P ∧ ∫ w, ig j w ^ 2 ∂P ≤ B ^ 2 := fun j =>
    s4_ci (u0 (s4_t m j)) (s4_pl u1) (s4_iw hW (s4_t m j))
      (F := fun p : (ℝ × ℝ) × (ℝ → ℝ × ℝ) => (∑ k : Fin (2 ^ m),
        K p.1 (p.2 (s4_t m k)) * ((p.2 (s4_t m (k + 1))).1 - (p.2 (s4_t m k)).1)) ^ 2)
      ((s4_ms univ fun k _ => by
        have hp : ∀ t, Measurable fun p : (ℝ × ℝ) × (ℝ → ℝ × ℝ) => p.2 t :=
          fun t => (s4_pa t).comp measurable_snd
        exact (k1.measurable.comp (measurable_fst.prodMk (hp (s4_t m k)))).mul
          ((hp (s4_t m (k + 1))).fst.sub (hp (s4_t m k)).fst)).pow_const 2)
      (fun _ => sq_nonneg _) (sq_nonneg B) hz0
  have hp : ∀ (i : Fin 3) (t : ℝ), Measurable fun p : ℝ × (Fin 3 → ℝ → ℝ) => p.2 i t :=
    fun i t => (s4_pa t).comp ((s4_pa i).comp measurable_snd)
  have ho := s4_it hW m ig (fun j => ⟨fun p => ∑ k : Fin (2 ^ m), K (p.1, p.2 0 (s4_t m j))
    (p.2 1 (s4_t m k), p.2 2 (s4_t m k)) * (p.2 1 (s4_t m (k + 1)) - p.2 1 (s4_t m k)),
    s4_ms univ fun _ _ => (k1.measurable.comp ((measurable_fst.prodMk (hp 0 _)).prodMk
      ((hp 1 _).prodMk (hp 2 _)))).mul ((hp 1 _).sub (hp 1 _)), rfl⟩)
    fun j => (ib j).1
  have hd : dyadicDoubleSum K W W' m = fun w =>
      ∑ j : Fin (2 ^ m), ig j w * s4_d (fun t w => (W t w).1) m j w := funext fun _ => by
    dsimp only [dyadicDoubleSum, ig, D', s4_d]; simp_rw [s4_ts, s4_t, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun _ _ => by rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
  have hdm : Measurable (dyadicDoubleSum K W W' m) := s4_ms _ fun _ _ => s4_ms _ fun _ _ =>
    ((k1.measurable.comp ((u0 _).prodMk (u1 _))).mul
      ((hW.1.2.1 _).sub (hW.1.2.1 _))).mul ((hW.2.2.1.2.1 _).sub (hW.2.2.1.2.1 _))
  refine ⟨(memLp_two_iff_integrable_sq hdm.aestronglyMeasurable).mpr (hd.symm ▸ ho.1), ?_⟩
  rw [hd]; exact (ho.2.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => (ib j).2)
    (by positivity))).trans_eq (s4_av _)
private theorem s4_expMoment_le_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I)
    (hJ : IsIntersectionLocalTime W W' P J) {lam mu : ℝ}
    (hlam : |lam| < 1 / (3 * Real.pi)) (hmu : 0 ≤ mu) :
    expMoment P I J lam mu ≤ expMoment P I J lam 0 ∧
    expMoment P I J lam 0 ≤ ENNReal.ofReal (s4_bound lam) ∧
    MeasureTheory.Integrable (fun ω => Real.exp (lam * I ω - mu * J ω)) P := by
  have : IsProbabilityMeasure P := hW.1.1; obtain ⟨-, u0, u1, u2, -⟩ := s4_ic hW
  have mn : expMoment P I J lam mu ≤ expMoment P I J lam 0 :=
    lintegral_mono_ae (hJ.2.1.mono fun _ h0 => s4_e3 (by linarith [mul_nonneg hmu h0]))
  have rp : ∀ e ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => regLogPlusInv e p.1 p.2) ∧
      ∃ B, 0 ≤ B ∧ ∀ z u, |regLogPlusInv e z u| ≤ B := fun e he => by
    have he0 := he.1
    refine ⟨continuous_const.max ((Continuous.log (Real.continuous_sqrt.comp
      ((((continuous_fst.fst.sub continuous_snd.fst).pow 2).add
        ((continuous_fst.snd.sub continuous_snd.snd).pow 2)).add continuous_const))
      fun _ => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos
        (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_pos he0))).ne').neg),
      -Real.log e, neg_nonneg.mpr (Real.log_nonpos he0.le (by linarith [he.2])), fun _ _ => ?_⟩
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (neg_nonneg.mpr (Real.log_nonpos he0.le (by linarith [he.2])))
      (neg_le_neg (Real.log_le_log he0 ((Real.sqrt_sq he0.le).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))))))
  have rx : ∀ e, ∃ Ie, e ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      IsDoubleKernelIntegral (regLogPlusInv e) W W' P Ie := fun e =>
    if he : e ∈ Set.Ioo (0 : ℝ) (1 / 2) then
      let ⟨IK, hK⟩ := s3_exists_regKernelIntegral hW (rp e he).1 (rp e he).2; ⟨IK, fun _ => hK⟩
    else ⟨0, fun h => (he h).elim⟩
  choose Ie hIe using rx
  have iv : ∀ k : ℕ, Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + (k + 1 : ℕ))) atTop (nhds 0) :=
    fun k => by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat k)
      simpa [Function.comp_def, Nat.cast_add, add_assoc] using h
  have eb : ∀ e ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∫⁻ w, s4_e (lam * Ie e w) ∂P ≤ ofReal (s4_bound lam) := fun e he => by
    let ds (n : ℕ) : ℝ := (1 : ℝ) / (n + 9)
    have hdm : ∀ n, ds n ∈ Set.Ioo (0 : ℝ) (1 / 8) := fun n => ⟨by positivity,
      by dsimp [ds]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
    have dx : ∀ n, ∃ Id, MemLp Id 2 P ∧ ∫ w, (Id w - Ie e w) ^ 2 ∂P ≤ (2 * ds n / e) ^ 2 ∧
        ∫⁻ w, s4_e (lam * Id w) ∂P ≤ ofReal (s4_bound lam) := fun n => by
      obtain ⟨kx, qy, fx, fy, fz, M, m0, c0, qc, xc, yc, zc, mb, ll, ht, ka⟩ :=
        s1_Ksmooth_taylor2 he (hdm n)
      let Kx (z u : ℝ × ℝ) := kx (z - u)
      have kc : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => Kx p.1 p.2 := c0.comp (by fun_prop)
      obtain ⟨Id, hId⟩ := s3_exists_regKernelIntegral hW kc ⟨M, m0, fun _ _ => (mb _).1⟩
      obtain ⟨ti, tt⟩ := s4_dt hW he (hdm n) m0 c0 qc xc yc zc mb ht
      let Sm := s4_ds W W' (s1_Ksmooth e (ds n)) qy fun z => fx z + fz z
      have k1 := s4_Kc he (hdm n)
      have sm : ∀ m, AEStronglyMeasurable (Sm m) P := fun m => (s4_ms _ fun j _ => by
        have hlm := s4_lm hW (xc.add zc) (B := 2 * M) (fun z => neg_le_of_abs_le
          ((abs_add_le _ _).trans (by linarith [(mb z).2.2.1, (mb z).2.2.2.2]))) (s4_t m j)
        exact ((((k1.measurable.comp ((u0 _).sub (u1 1))).neg.add
          (k1.measurable.comp ((u0 _).sub (u1 0)))).sub
          (s4_ms _ fun _ _ => (qc.measurable.comp ((u0 _).sub (u1 _))).mul
            ((hW.2.2.2.1.2.1 _).sub (hW.2.2.2.1.2.1 _)))).add (hlm.div_const 2)).mul
          ((hW.1.2.1 (s4_t m (j + 1))).sub (hW.1.2.1 (s4_t m j)))).aestronglyMeasurable
      have hSd : ∀ m, Integrable (fun w => (Sm m w - Id w) ^ 2) P ∧
          ∫ w, (Sm m w - Id w) ^ 2 ∂P ≤ 2 * ∫ w, (dyadicDoubleSum Kx W W' m w - Id w) ^ 2 ∂P +
            2 * ∫ w, (dyadicDoubleSum Kx W W' m w - Sm m w) ^ 2 ∂P := fun m => by
        have h1 : Integrable (fun w => (dyadicDoubleSum Kx W W' m w - Id w) ^ 2) P :=
          ((s4_bd hW kc m0 (fun _ _ => (mb _).1) m).1.sub hId.1).integrable_sq
        have h2 : Integrable (fun w => 2 * (dyadicDoubleSum Kx W W' m w - Id w) ^ 2 +
            2 * (dyadicDoubleSum Kx W W' m w - Sm m w) ^ 2) P :=
          (h1.const_mul 2).add ((ti m).const_mul 2)
        obtain ⟨hi, hl⟩ := s4_mn (f := fun w => (Sm m w - Id w) ^ 2) (((sm m).sub hId.1.1).pow 2)
          h2 (fun _ => sq_nonneg _) fun w => by
            exact (fun a b c : ℝ => show (c - b) ^ 2 ≤ 2 * (a - b) ^ 2 + 2 * (a - c) ^ 2 by
              nlinarith [sq_nonneg (a - b + (a - c))]) (dyadicDoubleSum Kx W W' m w) _ _
        exact ⟨hi, hl.trans_eq (by rw [integral_add (h1.const_mul 2) ((ti m).const_mul 2),
          integral_const_mul, integral_const_mul])⟩
      refine ⟨Id, hId.1, ?_, s4_el sm hId.1.1 (fun m => (hSd m).1)
        (squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun m => (hSd m).2)
          (by simpa using (hId.2.const_mul 2).add (tt.const_mul 2)))
        (s4_de hW he (hdm n) qc (xc.add zc) (fun z => (mb z).2.1) ll hlam)⟩
      set B := 2 * ds n / e
      have q0 : 0 ≤ B := div_nonneg (mul_nonneg zero_le_two (hdm n).1.le) he.1.le
      obtain ⟨Br, b0, bb⟩ := (rp e he).2
      have hm1 := fun m => (s4_bd hW kc m0 (fun _ _ => (mb _).1) m).1
      have hm2 := fun m => (s4_bd hW (rp e he).1 b0 bb m).1
      have hle : eLpNorm (Id - Ie e) 2 P ≤ ofReal B := ge_of_tendsto (x := atTop) (by
        simpa using ((s4_nt (fun m => (hm1 m).1) hId.1.1
          (fun m => ((hm1 m).sub hId.1).integrable_sq) hId.2).add_const (ofReal B)).add
          (s4_nt (fun m => (hm2 m).1) (hIe e he).1.1
            (fun m => ((hm2 m).sub (hIe e he).1).integrable_sq) (hIe e he).2))
        (Eventually.of_forall fun m => by
          let S1 := dyadicDoubleSum Kx W W' m; let S2 := dyadicDoubleSum (regLogPlusInv e) W W' m
          rw [show Id - Ie e = (Id - S1) + (S1 - S2) + (S2 - Ie e) by abel]
          refine (eLpNorm_add_le ((hId.1.sub (hm1 m)).add ((hm1 m).sub (hm2 m))).1
            ((hm2 m).sub (hIe e he).1).1 one_le_two).trans (add_le_add
              ((eLpNorm_add_le (hId.1.sub (hm1 m)).1 ((hm1 m).sub (hm2 m)).1 one_le_two).trans
                (add_le_add ?_ ?_)) le_rfl)
          · rw [show Id - S1 = -(S1 - Id) by abel, eLpNorm_neg]
          · rw [s4_n2 ((hm1 m).sub (hm2 m)), show S1 - S2 =
              dyadicDoubleSum (fun z u => Kx z u - regLogPlusInv e z u) W W' m by
              ext; simp only [S1, S2, Pi.sub_apply, dyadicDoubleSum, ← sum_sub_distrib]
              exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring]
            exact ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨q0, (s4_bd hW (kc.sub (rp e he).1) q0
                (fun z u => by simpa [regLogPlusInv] using ka (z - u)) m).2⟩))
      rw [s4_n2 (hId.1.sub (hIe e he).1)] at hle
      exact (Real.sqrt_le_left q0).mp ((ENNReal.ofReal_le_ofReal_iff q0).mp hle)
    choose Id im id1 ie using dx; exact s4_el (fun n => (im n).1) (hIe e he).1.1
      (fun n => ((im n).sub (hIe e he).1).integrable_sq)
      (squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) id1 (by simpa using
        (((by simpa [ds] using iv 8 : Tendsto ds atTop (nhds 0)).const_mul 2).div_const e).pow 2))
      ie
  let es (n : ℕ) : ℝ := (1 : ℝ) / (n + 3)
  have hem : ∀ n, es n ∈ Set.Ioo (0 : ℝ) (1 / 2) := fun n => ⟨by positivity,
    by dsimp [es]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
  have h0b : expMoment P I J lam 0 ≤ ofReal (s4_bound lam) := by
    simpa [expMoment, s4_e] using s4_el (fun n => (hIe (es n) (hem n)).1.1) hI.1.1
      (fun n => ((hIe (es n) (hem n)).1.sub hI.1).integrable_sq)
      ((s3_regLogPlusInv_tendsto hW hI Ie hIe).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within es (by simpa [es] using iv 2)
          (Eventually.of_forall fun n => (hem n).1))) fun n => eb (es n) (hem n)
  refine ⟨mn, h0b, Real.continuous_exp.comp_aestronglyMeasurable
    ((hI.1.1.const_mul lam).sub (hJ.1.1.const_mul mu)), ?_⟩
  rw [hasFiniteIntegral_def, lintegral_congr fun _ => Real.enorm_eq_ofReal (exp_pos _).le]
  exact (mn.trans h0b).trans_lt ofReal_lt_top

private theorem s4_abs_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I)
    {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ |I ω|} ≤ ENNReal.ofReal (4 * Real.exp (-u / (4 * Real.pi))) := by
  have _ := hu; obtain ⟨J, hJ⟩ := s3_exists_intersectionLocalTime hW
  have hpi := pi_pos; set l0 := 1 / (4 * Real.pi); have hl0 : 0 < l0 := by positivity
  have p3 : (3 : ℝ) < Real.pi := by
    have h := Real.sin_lt (show 0 < Real.pi / 6 by positivity)
    rw [Real.sin_pi_div_six] at h; linarith
  have sb : s4_bound l0 ≤ 2 := by
    dsimp only [s4_bound, l0]; rw [abs_of_pos hl0,
      show (1 - 3 * Real.pi * (1 / (4 * Real.pi))) / 2 = 1 / 8 by field_simp; ring,
      show 1 - 9 * Real.pi ^ 2 * (1 / (4 * Real.pi)) ^ 2 / (1 - 1 / 8) = 5 / 14 by field_simp; ring]
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1 / 4 : ℝ))) (exp_pos (1 / 4)).le
    rw [← exp_add] at hm; norm_num at hm
    have he : exp (4 * (1 / (4 * Real.pi)) ^ 2 / (1 / 8)) ≤ 4 / 3 :=
      (Real.exp_le_exp.mpr (show _ ≤ (1 : ℝ) / 4 by
      rw [show 4 * (1 / (4 * Real.pi)) ^ 2 / (1 / 8) = 2 / Real.pi ^ 2 by field_simp; ring,
        div_le_div_iff₀ (sq_pos_of_pos hpi) (by norm_num : (0 : ℝ) < 4)]; nlinarith)).trans
      (by linarith)
    have hr : (5 / 14 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 3 / 2 := by
      rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
      exact (Real.rpow_le_rpow (by norm_num) (show (5 / 14 : ℝ)⁻¹ ≤ (3 / 2 : ℝ) ^ (4 : ℝ)
        by norm_num) (by norm_num)).trans_eq (by rw [← Real.rpow_mul (by norm_num)]; norm_num)
    exact (mul_le_mul he hr (by positivity) (by norm_num)).trans_eq (by norm_num)
  have h1 : ∀ s : ℝ, |s| = 1 → P {w | u ≤ s * I w} ≤ ofReal (2 * exp (-u / (4 * Real.pi))) :=
    fun s hs => by
      have lt : |s * l0| < 1 / (3 * Real.pi) := by
        rw [abs_mul, hs, one_mul, abs_of_pos hl0]
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hb : ∫⁻ w, s4_e (s * l0 * I w) ∂P ≤ ofReal 2 :=
        (by simpa [expMoment, s4_e] using (s4_expMoment_le_bound hW hI hJ lt le_rfl).2.1 :
          _ ≤ ofReal (s4_bound (s * l0))).trans (ofReal_le_ofReal (by
          rwa [show s4_bound (s * l0) = s4_bound l0 by
            simp [s4_bound, abs_mul, mul_pow, ← sq_abs s, hs]]))
      refine (ENNReal.mul_le_mul_iff_right (ofReal_pos.mpr (exp_pos (l0 * u))).ne'
        ofReal_ne_top).mp (((mul_le_mul_right (measure_mono fun w (hw : u ≤ s * I w) =>
        s4_e3 (by linarith [mul_le_mul_of_nonneg_left hw hl0.le])) _).trans
        ((mul_meas_ge_le_lintegral₀ (s4_e1.comp_aemeasurable (hI.1.1.aemeasurable.const_mul _))
          _).trans hb)).trans_eq ?_)
      rw [← ofReal_mul (exp_pos _).le, mul_left_comm, ← exp_add,
        show l0 * u + -u / (4 * Real.pi) = 0 by dsimp [l0]; ring, Real.exp_zero, mul_one]
  refine ((measure_mono fun w (hw : u ≤ |I w|) => (le_abs.mp hw).imp
    (fun h => show u ≤ 1 * I w by linarith) (fun h => show u ≤ -1 * I w by linarith)).trans
    (measure_union_le _ _)).trans ((add_le_add (h1 1 (by norm_num))
      (h1 (-1) (by norm_num))).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private theorem s4_amperean_expMoment_le {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {Idot J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hId : IsMutualAmpereanIto W W' P Idot)
    (hJ : IsIntersectionLocalTime W W' P J) {β mu : ℝ}
    (hβ : |β| < 1 / 3) (hmu : 0 ≤ mu) :
    expMoment P Idot J β mu ≤ ENNReal.ofReal (s4_bound (β / Real.pi)) := by
  obtain ⟨I1, I2, hI1, hI2, hd⟩ := s3_mutualAmpereanIto_decomp hW hId
  have sw : IsIndepPlanarBMs (fun t w => (W t w).swap) (fun t w => (W' t w).swap) P :=
    ⟨hW.2.1, hW.1, hW.2.2.2.1, hW.2.2.1, by
      let s : Fin 4 → Fin 4 := fun c => match c with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
      have hs : Function.Injective s := fun a b h => by
        fin_cases a <;> fin_cases b <;> cases h <;> rfl
      convert hW.2.2.2.2.precomp hs using 1
      ext c; fin_cases c <;> rfl⟩
  obtain ⟨J2, hJ2⟩ := s3_exists_intersectionLocalTime sw
  have hpi := pi_pos
  have hl : |β / Real.pi| < 1 / (3 * Real.pi) := by
    rw [abs_div, abs_of_pos hpi, div_lt_div_iff₀ hpi (by positivity)]; nlinarith
  have hb1 : ∫⁻ w, s4_e (β / Real.pi * I1 w) ∂P ≤ ofReal (s4_bound (β / Real.pi)) := by
    simpa [expMoment, s4_e] using (s4_expMoment_le_bound hW hI1 hJ hl le_rfl).2.1
  have hb2 : ∫⁻ w, s4_e (β / Real.pi * I2 w) ∂P ≤ ofReal (s4_bound (β / Real.pi)) := by
    simpa [expMoment, s4_e] using (s4_expMoment_le_bound sw hI2 hJ2 hl le_rfl).2.1
  have cs := lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    (s4_e1.comp_aemeasurable ((hI1.1.1.aemeasurable.const_mul (β / Real.pi)).div_const 2))
    (s4_e1.comp_aemeasurable ((hI2.1.1.aemeasurable.const_mul (β / Real.pi)).div_const 2))
  dsimp only [Function.comp_def] at cs; simp_rw [s4_e4, div_mul_cancel₀ _ (two_ne_zero' ℝ)] at cs
  refine ((lintegral_mono_ae (by
    filter_upwards [hJ.2.1, hd] with w h0 h
    change s4_e _ ≤ s4_e _ * s4_e _; rw [← s4_e2, h]
    exact s4_e3 (by linarith [mul_nonneg hmu h0, show β * ((2 * Real.pi)⁻¹ * (I1 w + I2 w)) =
      β / Real.pi * I1 w / 2 + β / Real.pi * I2 w / 2 by ring]))).trans (cs.trans (mul_le_mul'
    (ENNReal.rpow_le_rpow hb1 (by norm_num)) (ENNReal.rpow_le_rpow hb2 (by norm_num))))).trans_eq ?_
  rw [← ENNReal.rpow_add _ _ (ofReal_pos.mpr (zero_lt_one.trans_le
    (s4_bp hl).2.2.2.2)).ne' ofReal_ne_top]; norm_num
end

section
open MeasureTheory ProbabilityTheory Filter Set Finset Real ENNReal
private theorem s5_euclidDist_symm (z w : ℝ × ℝ) : euclidDist z w = euclidDist w z := by
  dsimp only [euclidDist]; congr 1; ring
private theorem s5_coord_le_euclidDist (z w : ℝ × ℝ) : |z.1 - w.1| ≤ euclidDist z w ∧ |z.2 - w.2| ≤
    euclidDist z w :=
  ⟨sqrt_sq_eq_abs _ ▸ sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)),
   sqrt_sq_eq_abs _ ▸ sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))⟩
private theorem s5_euclidDist_le_add (z w : ℝ × ℝ) : euclidDist z w ≤ |z.1 - w.1| + |z.2 - w.2| :=
  sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [sq_abs (z.1 - w.1), sq_abs (z.2 - w.2),
      mul_nonneg (abs_nonneg (z.1 - w.1)) (abs_nonneg (z.2 - w.2))]⟩
private theorem s5_euclidDist_triangle (x y z : ℝ × ℝ) : euclidDist x z ≤ euclidDist x y +
    euclidDist y z := by
  have s (a b : ℝ × ℝ) : euclidDist a b ^ 2 = (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 :=
    sq_sqrt (by positivity)
  have := le_of_not_gt fun h : euclidDist x y * euclidDist y z <
      (x.1 - y.1) * (y.1 - z.1) + (x.2 - y.2) * (y.2 - z.2) =>
    (pow_lt_pow_left₀ h (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) two_ne_zero).not_ge
      (by rw [mul_pow, s, s]; nlinarith [sq_nonneg ((x.1 - y.1) * (y.2 - z.2) -
        (x.2 - y.2) * (y.1 - z.1))])
  exact sqrt_le_iff.mpr ⟨add_nonneg (sqrt_nonneg _) (sqrt_nonneg _), by nlinarith [s x y, s y z]⟩
private theorem s5a_s (z w u v : ℝ × ℝ) : |euclidDist (u.1 + z.1, u.2 + z.2) (v.1 + w.1, v.2 + w.2)
    - euclidDist z w| ≤ euclidDist u (0, 0) + euclidDist v (0, 0) := by
  have e (a b : ℝ × ℝ) : euclidDist (b.1 + a.1, b.2 + a.2) a = euclidDist b (0, 0) := by
    dsimp only [euclidDist]; congr 1; ring
  have t (a b c d) := (s5_euclidDist_triangle a b d).trans
    (add_le_add_right (s5_euclidDist_triangle b c d) _)
  rw [abs_le]; constructor <;> linarith [e z u, e w v,
    t (u.1 + z.1, u.2 + z.2) z w (v.1 + w.1, v.2 + w.2),
    t z (u.1 + z.1, u.2 + z.2) (v.1 + w.1, v.2 + w.2) w,
    s5_euclidDist_symm z (u.1 + z.1, u.2 + z.2), s5_euclidDist_symm (v.1 + w.1, v.2 + w.2) w]
private theorem s5a_q {f : ℕ → CanonOmega → ℝ} {f0 : CanonOmega → ℝ} (hf : ∀ n, MemLp (f n) 2
    s2_canonP) (hf0 : MemLp f0 2 s2_canonP) (hl2 : Tendsto (fun n => ∫ o, (f n o - f0 o) ^ 2
    ∂s2_canonP) atTop (nhds 0)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ o ∂s2_canonP, Tendsto (fun k => f
    (φ k) o) atTop (nhds (f0 o)) := by
  have h0 : Tendsto (fun n => ENNReal.ofReal (sqrt (∫ o, (f n o - f0 o) ^ 2 ∂s2_canonP)))
      atTop (nhds 0) := by simpa [Function.comp_def] using
    ((ENNReal.continuous_ofReal.comp continuous_sqrt).tendsto 0).comp hl2
  refine (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => (hf n).1) hf0.1
    (h0.congr fun n => ?_)).exists_seq_tendsto_ae
  simpa [sqrt_eq_rpow] using
    (((hf n).sub hf0).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top).symm
private def s5_closedTube (δ : ℝ) : Set CanonOmega := {o | ∀ r k : ℕ, k ≤ 2 ^ r →
  euclidDist (s2_canonW ((k : ℝ) / 2 ^ r) o) (0, 0) ≤ δ ∧
  euclidDist (s2_canonW' ((k : ℝ) / 2 ^ r) o) (0, 0) ≤ δ}
private theorem s5_closedTube_props {δ : ℝ} (hδ : 0 < δ) : MeasurableSet (s5_closedTube δ) ∧ 0 <
    s2_canonP (s5_closedTube δ) ∧ (∀ o ∈ s5_closedTube δ, ∀ s ∈ Icc (0 : ℝ) 1, euclidDist (s2_canonW
    s o) (0, 0) ≤ δ ∧ euclidDist (s2_canonW' s o) (0, 0) ≤ δ) := by
  have dc : Continuous (euclidDist · (0, 0)) := by unfold euclidDist; fun_prop
  obtain ⟨h1, h2, h3, h4, _⟩ := s2_canon_isIndepPlanarBMs
  have dy {r k : ℕ} (hk : k ≤ 2 ^ r) : (k : ℝ) / 2 ^ r ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩
  refine ⟨?_, (s2_canon_smallBall_pos hδ).trans_le (measure_mono fun _ h _ _ hk =>
    ⟨(h _ (dy hk)).1.le, (h _ (dy hk)).2.le⟩), fun o ho s hs => ?_⟩
  · have mb {a b : ℝ → CanonOmega → ℝ} (ha : ∀ t, Measurable (a t)) (hb : ∀ t, Measurable (b t))
        (t : ℝ) := measurableSet_le (dc.measurable.comp ((ha t).prodMk (hb t)))
          (measurable_const (a := δ))
    rw [show s5_closedTube δ = ⋂ (r : ℕ) (k : Fin (2 ^ r + 1)),
      {o | euclidDist (s2_canonW ((k.1 : ℝ) / 2 ^ r) o) (0, 0) ≤ δ ∧
        euclidDist (s2_canonW' ((k.1 : ℝ) / 2 ^ r) o) (0, 0) ≤ δ} by
      ext; simp [s5_closedTube, Fin.forall_iff]]
    exact .iInter fun r => .iInter fun k =>
      let t : ℝ := k.1 / 2 ^ r; (mb h1.2.1 h2.2.1 t).inter (mb h3.2.1 h4.2.1 t)
  · let q (r : ℕ) : ℝ := ⌊s * 2 ^ r⌋₊ / 2 ^ r
    have kl (r : ℕ) : ⌊s * 2 ^ r⌋₊ ≤ 2 ^ r := Nat.floor_le_of_le
      (by simpa using mul_le_mul_of_nonneg_right hs.2 (by positivity : (0 : ℝ) ≤ 2 ^ r))
    have h0 : Tendsto (fun r => s - q r) atTop (nhds 0) := squeeze_zero
      (fun _ => sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
        (Nat.floor_le (mul_nonneg hs.1 (by positivity)))))
      (fun r => by
        rw [one_div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ r), sub_mul,
          div_mul_cancel₀ _ (by positivity)]; linarith [Nat.lt_floor_add_one (s * 2 ^ r)])
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have qt := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within q
      (by simpa using (tendsto_const_nhds (x := s)).sub h0) (.of_forall fun r => dy (kl r))
    have le {B} (c : ContinuousOn B (Icc 0 1)) (b : ∀ r, euclidDist (B (q r)) (0, 0) ≤ δ) :=
      le_of_tendsto (((dc.comp_continuousOn c) s hs).tendsto.comp qt) (.of_forall b)
    exact ⟨le ((h1.2.2.1 o).prodMk (h2.2.2.1 o)) fun r => (ho r _ (kl r)).1,
      le ((h3.2.2.1 o).prodMk (h4.2.2.1 o)) fun r => (ho r _ (kl r)).2⟩
private theorem s5a_c {f : ℝ → ℝ → ℝ} {a b p q : ℝ} (hpq : p ≤ q) (hf : ContinuousOn (fun x : ℝ × ℝ
    => f x.1 x.2) (Icc a b ×ˢ Icc p q)) : ContinuousOn (fun s => ∫ t in Icc p q, f s t) (Icc a b) :=
    by
  have uc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf)
  have hi {s} (hs : s ∈ Icc a b) : IntegrableOn (f s) (Icc p q) :=
    (hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht => ⟨hs, ht⟩).integrableOn_Icc
  intro s hs; refine Metric.continuousWithinAt_iff.mpr fun c hc => ?_
  have q0 : 0 < q - p + 1 := by linarith
  obtain ⟨d, hd, cl⟩ := uc (c / (q - p + 1)) (div_pos hc q0)
  refine ⟨d, hd, fun s' hs' hss' => ?_⟩
  rw [dist_eq, ← integral_sub (hi hs') (hi hs), ← norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun t ht =>
    (cl (s', t) ⟨hs', ht⟩ (s, t) ⟨hs, ht⟩ (by simp [Prod.dist_eq, hss'])).le).trans_lt ?_
  rw [volume_real_Icc_of_le hpq, div_mul_eq_mul_div, div_lt_iff₀ q0]; nlinarith
private theorem s5a_u {g : ℝ → ℝ} {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (hg : IntegrableOn g (Icc 0 1))
    : ∫ x in Icc 0 1, g x = (∫ x in Icc 0 a, g x) + ∫ x in Ioc a 1, g x := by
  simp only [integral_Icc_eq_integral_Ioc]; rw [← Ioc_union_Ioc_eq_Ioc h0 h1, setIntegral_union
    (disjoint_left.mpr fun _ p q => p.2.not_gt q.1) measurableSet_Ioc
    (hg.mono_set fun _ u => ⟨u.1.le, u.2.trans h1⟩) (hg.mono_set fun _ u => ⟨h0.trans u.1.le, u.2⟩)]
private theorem s5a_r {f : ℝ → ℝ → ℝ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (K : ℕ → ℕ) (N0 : ℕ) (hK :
    ∀ n ≥ N0, K n ≤ 2 ^ n ∧ (K n : ℝ) / 2 ^ n = a) (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2)
    (Icc a 1 ×ˢ Icc a 1)) : Tendsto (fun n => ((1 : ℝ) / 2 ^ n) ^ 2 * ∑ j ∈ Finset.Ico (K n) (2 ^
    n), ∑ k ∈ Finset.Ico (K n) (2 ^ n), f (j / 2 ^ n) (k / 2 ^ n)) atTop (nhds (∫ s in Icc a 1, ∫ t
    in Icc a 1, f s t)) := by
  have uc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf)
  refine Metric.tendsto_atTop.mpr fun ε he => ?_
  set b := ε / 3; obtain ⟨d, hd, cl⟩ := uc b (by positivity)
  obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max N0 R, fun n hn => ?_⟩
  obtain ⟨kn, ha⟩ := hK n (le_of_max_le_left hn)
  let M : ℝ := 2 ^ n; let h : ℝ := 1 / M; let u (m : ℕ) : ℝ := m / M
  let I := Finset.Ico (K n) (2 ^ n); have hM : 0 < M := by positivity
  have dh : h < d := lt_of_le_of_lt (by simpa [h, M] using (pow_le_pow_of_le_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (le_of_max_le_right hn))) hR
  have hle {m : ℕ} (q : m ≤ 2 ^ n) : (m : ℝ) / M ≤ 1 :=
    (div_le_one hM).mpr (by dsimp only [M]; exact_mod_cast q)
  have hm {m} (hi : m ∈ I) : u m ∈ Icc a 1 :=
    ⟨ha ▸ div_le_div_of_nonneg_right (by exact_mod_cast (mem_Ico.mp hi).1) hM.le,
     hle (mem_Ico.mp hi).2.le⟩
  have r1 {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a 1))
      (ho : ∀ x ∈ Icc a 1, ∀ y ∈ Icc a 1, dist x y < d → |g x - g y| ≤ b) :
      |h * ∑ m ∈ I, g (u m) - ∫ x in Icc a 1, g x| ≤ b := by
    let G (x : ℝ) := g (max a x)
    have gc : ContinuousOn G (Icc 0 1) := hg.comp (continuousOn_const.sup continuousOn_id)
      fun _ hx => ⟨le_max_left _ _, max_le ha1 hx.2⟩
    have h1 : h * ∑ m ∈ Finset.range (2 ^ n), G (u m) = a * g a + h * ∑ m ∈ I, g (u m) := by
      rw [← sum_range_add_sum_Ico _ kn, mul_add, sum_congr rfl fun m hr => congrArg g
        (max_eq_left (ha ▸ div_le_div_of_nonneg_right (by exact_mod_cast (mem_range.mp hr).le)
          hM.le)), sum_congr rfl fun m hi => congrArg g (max_eq_right (hm hi).1),
        sum_const, card_range, nsmul_eq_mul, ← ha]; dsimp only [h]; ring
    have h2 : ∫ x in Icc 0 1, G x = a * g a + ∫ x in Icc a 1, g x := by
      rw [s5a_u ha0 ha1 gc.integrableOn_Icc, integral_Icc_eq_integral_Ioc,
        setIntegral_congr_fun measurableSet_Ioc fun _ x => congrArg g (max_eq_left x.2),
        setIntegral_congr_fun measurableSet_Ioc fun _ x => congrArg g (max_eq_right x.1.le),
        setIntegral_const, volume_real_Ioc_of_le ha0, sub_zero, smul_eq_mul,
        integral_Icc_eq_integral_Ioc]
    refine (show _ = |h * ∑ m ∈ Finset.range (2 ^ n), G (u m) - ∫ x in Icc 0 1, G x| by
      congr 1; linarith).trans_le
      (s4_dyadic_riemann_abs_le gc n (by positivity) fun m hm1 t ht => ho _
        ⟨le_max_left _ _, max_le ha1 (hle hm1.le)⟩ _
        ⟨le_max_left _ _, max_le ha1 (ht.2.trans
          (by simpa [Nat.cast_succ] using (hle (Nat.succ_le_of_lt hm1))))⟩ ?_)
    rw [dist_eq, max_comm a (u m), max_comm a t]
    refine (abs_max_sub_max_le_abs (u m) t a).trans_lt ?_
    rw [abs_of_nonpos (by linarith [ht.1])]; linarith [ht.2, show (m + 1) / M - u m = h by ring]
  have fc {s} (hs : s ∈ Icc a 1) : ContinuousOn (f s) (Icc a 1) :=
    hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht => ⟨hs, ht⟩
  let md := h * ∑ j ∈ I, ∫ t in Icc a 1, f (u j) t
  have h1 : |h ^ 2 * ∑ j ∈ I, ∑ k ∈ I, f (u j) (u k) - md| ≤ b := by
    dsimp only [md]; rw [sq, mul_assoc, ← mul_sub, mul_sum, ← sum_sub_distrib, abs_mul,
      abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj =>
      r1 (fc (hm hj)) fun x hx y hy e => (cl (u j, x) ⟨hm hj, hx⟩ (u j, y) ⟨hm hj, hy⟩
        (by rw [Prod.dist_eq, dist_self]; exact max_lt hd e)).le)) (by positivity)).trans ?_
    simp only [sum_const, nsmul_eq_mul, h]; rw [← mul_assoc, one_div_mul_eq_div]
    exact mul_le_of_le_one_left (by positivity) (by simpa [I] using hle (Nat.sub_le _ _))
  have h2 : |md - ∫ s in Icc a 1, ∫ t in Icc a 1, f s t| ≤ b :=
    r1 (s5a_c ha1 hf) fun x hx y hy e => by
      rw [← integral_sub (fc hx).integrableOn_Icc (fc hy).integrableOn_Icc, ← norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun t ht =>
        (cl (x, t) ⟨hx, ht⟩ (y, t) ⟨hy, ht⟩
          (by rw [Prod.dist_eq, dist_self]; exact max_lt e hd)).le).trans ?_
      rw [volume_real_Icc_of_le ha1]; nlinarith [show 0 < b by positivity]
  rw [dist_eq]; change |h ^ 2 * ∑ j ∈ I, ∑ k ∈ I, f (u j) (u k) - _| < ε; dsimp only [b] at h1 h2
  linarith [abs_sub_le (h ^ 2 * ∑ j ∈ I, ∑ k ∈ I, f (u j) (u k)) md
    (∫ s in Icc a 1, ∫ t in Icc a 1, f s t)]
private theorem s5_2d_riemann_tendsto {f : ℝ → ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ < 1) (hfc :
    ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc τ 1 ×ˢ Icc τ 1)) (m0 : ℕ) (hτeq : τ = (1 : ℝ) / 2
    ^ m0) : Tendsto (fun n => ((1 : ℝ) / 2 ^ n) ^ 2 * ∑ j ∈ Finset.Ico (2 ^ (n - m0) : ℕ) (2 ^ n), ∑
    k ∈ Finset.Ico (2 ^ (n - m0) : ℕ) (2 ^ n), f ((j : ℝ) / 2 ^ n) ((k : ℝ) / 2 ^ n)) atTop (nhds (∫
    s in Icc τ 1, ∫ t in Icc τ 1, f s t)) :=
  s5a_r hτ hτ1.le (fun n => 2 ^ (n - m0)) m0 (fun n hn =>
    ⟨Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _), by
      rw [hτeq, Nat.cast_pow, Nat.cast_ofNat, div_eq_div_iff (by positivity) (by positivity),
        one_mul, ← pow_add, Nat.sub_add_cancel hn]⟩) hfc
private theorem s5a_k (e : ℝ) {u v : ℝ → ℝ × ℝ} (hu : ContinuousOn u (Set.Icc 0 1))
    (hv : ContinuousOn v (Set.Icc 0 1)) : ContinuousOn
      (fun p : ℝ × ℝ => planarHeatKernel e (u p.1) (v p.2)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  let I := Set.Icc (0 : ℝ) 1; have a := hu.comp continuousOn_fst fun _ (h : _ ∈ I ×ˢ I) => h.1
  have b := hv.comp continuousOn_snd fun _ (h : _ ∈ I ×ˢ I) => h.2
  exact continuousOn_const.mul (continuous_exp.comp_continuousOn
    ((((((continuous_fst.comp_continuousOn a).sub (continuous_fst.comp_continuousOn b)).pow 2).add
      (((continuous_snd.comp_continuousOn a).sub (continuous_snd.comp_continuousOn b)).pow
        2)).div_const (2 * e)).neg))
private theorem s5a_m (ε : ℝ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {g g' : ℝ → ℝ × ℝ} (hg :
    ContinuousOn g (Icc 0 1)) (hg' : ContinuousOn g' (Icc 0 1)) : Measurable fun o => ∫ s in Icc 0
    τ, ∫ t in Icc 0 τ, planarHeatKernel ε ((s2_canonW s o).1 + (g s).1, (s2_canonW s o).2 + (g s).2)
    ((s2_canonW' t o).1 + (g' t).1, (s2_canonW' t o).2 + (g' t).2) := by
  obtain ⟨h1, h2, h3, h4, _⟩ := s2_canon_isIndepPlanarBMs
  let sh (B q : ℝ → ℝ × ℝ) (u : ℝ) := ((B (τ * u)).1 + (q (τ * u)).1, (B (τ * u)).2 + (q (τ * u)).2)
  let F (o : CanonOmega) (u v : ℝ) :=
    planarHeatKernel ε (sh (s2_canonW · o) g u) (sh (s2_canonW' · o) g' v)
  have cs (q : ℝ → ℝ) : ∫ s in Icc 0 τ, q s = τ * ∫ u in Icc 0 1, q (τ * u) := by
    simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ0.le,
      ← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_comp_mul_left q hτ0.ne', mul_zero, mul_one, smul_eq_mul,
      mul_inv_cancel_left₀ hτ0.ne']
  have fm (u v : ℝ) : Measurable fun o => F o u v := measurable_const.mul
    (continuous_exp.measurable.comp (((((((h1.2.1 _).add_const _).sub
      ((h3.2.1 _).add_const _)).pow_const 2).add ((((h2.2.1 _).add_const _).sub
      ((h4.2.1 _).add_const _)).pow_const 2)).div_const _).neg))
  have fc (o : CanonOmega) :
      ContinuousOn (fun p : ℝ × ℝ => F o p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    have cp {B q : ℝ → ℝ × ℝ} (cB : ContinuousOn B (Icc 0 1)) (cq : ContinuousOn q (Icc 0 1)) :
        ContinuousOn (sh B q) (Icc 0 1) := by
      have hm : MapsTo (τ * ·) (Set.Icc 0 1) (Set.Icc 0 1) :=
        fun _ u => ⟨mul_nonneg hτ0.le u.1, mul_le_one₀ hτ1 u.1 u.2⟩
      have b := cB.comp (continuous_const.mul continuous_id).continuousOn hm
      have d := cq.comp (continuous_const.mul continuous_id).continuousOn hm
      exact ((continuous_fst.comp_continuousOn b).add (continuous_fst.comp_continuousOn d)).prodMk
        ((continuous_snd.comp_continuousOn b).add (continuous_snd.comp_continuousOn d))
    exact s5a_k ε (cp ((h1.2.2.1 o).prodMk (h2.2.2.1 o)) hg)
      (cp ((h3.2.2.1 o).prodMk (h4.2.2.1 o)) hg')
  have hF : Measurable fun o => ∫ u in Icc 0 1, ∫ v in Icc 0 1, F o u v :=
    measurable_of_tendsto_metrizable
      (fun n => measurable_const.mul (measurable_sum (Finset.Ico (0 : ℕ) (2 ^ n)) fun j _ =>
        measurable_sum (Finset.Ico (0 : ℕ) (2 ^ n)) fun k _ => fm (j / 2 ^ n) (k / 2 ^ n)))
      (tendsto_pi_nhds.mpr fun o => s5a_r le_rfl zero_le_one (fun _ => 0) 0 (by simp) (fc o))
  convert hF.const_mul (τ ^ 2) using 1; ext; rw [cs]; simp_rw [cs]; rw [integral_const_mul]; ring
private theorem s5a_bk {ρ τ e : ℝ} (hρ : 0 < ρ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (he : 0 < e)
    {u v : ℝ → ℝ × ℝ} (hu : ContinuousOn u (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (τ < s ∨ τ < t) → ρ ≤ euclidDist (u s) (v t)) :
    (∫ s in Icc (0 : ℝ) 1, ∫ t in Icc (0 : ℝ) 1, planarHeatKernel e (u s) (v t)) ≤
      (∫ s in Icc 0 τ, ∫ t in Icc 0 τ, planarHeatKernel e (u s) (v t)) +
        4 * e / (Real.pi * ρ ^ 4) := by
  set c := 4 * e / (Real.pi * ρ ^ 4); have hc0 : 0 ≤ c := by positivity
  let f (s t : ℝ) := planarHeatKernel e (u s) (v t)
  have ho {s t} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (q : τ < s ∨ τ < t) :
      f s t ≤ c := by
    have : ρ ^ 2 ≤ _ := (pow_le_pow_left₀ hρ.le (hd s hs t ht q) 2).trans_eq
      (sq_sqrt (by positivity))
    have : (ρ ^ 2 / (2 * e)) ^ 2 / 2 ≤ exp (ρ ^ 2 / (2 * e)) := by
      simpa [Nat.factorial] using pow_div_factorial_le_exp _ (by positivity) 2
    calc f s t ≤ (2 * Real.pi * e)⁻¹ * exp (-(ρ ^ 2 / (2 * e))) := by
          dsimp only [f]; unfold planarHeatKernel; gcongr
      _ ≤ (2 * Real.pi * e)⁻¹ * ((ρ ^ 2 / (2 * e)) ^ 2 / 2)⁻¹ := by rw [exp_neg]; gcongr
      _ = c := by dsimp only [c]; field_simp; ring
  have d1 {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) (b : ∀ x ∈ Icc (0 : ℝ) 1, τ < x → g x ≤ c) :
      ∫ x in Icc 0 1, g x ≤ (∫ x in Icc 0 τ, g x) + (1 - τ) * c := by
    rw [s5a_u hτ0.le hτ1 hg.integrableOn_Icc]
    refine add_le_add_right ((setIntegral_mono_on (hg.integrableOn_Icc.mono_set fun _ x =>
      ⟨hτ0.le.trans x.1.le, x.2⟩) (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
      fun x hx => b x ⟨hτ0.le.trans hx.1.le, hx.2⟩ hx.1).trans_eq ?_) _
    rw [setIntegral_const, volume_real_Ioc_of_le hτ1, smul_eq_mul]
  have pc := s5a_k e hu hv
  have fc {s} (hs : s ∈ Icc (0 : ℝ) 1) : ContinuousOn (f s) (Icc 0 1) :=
    pc.comp (f := fun t => (s, t)) (continuousOn_const.prodMk continuousOn_id) fun _ ht => ⟨hs, ht⟩
  have i1 := s5a_c (f := f) zero_le_one pc; have sb : Icc 0 τ ⊆ Icc 0 1 := Icc_subset_Icc_right hτ1
  have it : IntegrableOn (fun s => ∫ t in Icc 0 τ, f s t) (Icc 0 τ) :=
    ((s5a_c (f := f) hτ0.le (pc.mono (prod_mono_right sb))).mono sb).integrableOn_Icc
  have c1 : IntegrableOn (fun _ => c) (Icc 0 τ) := integrableOn_const measure_Icc_lt_top.ne
  have lo : (∫ s in Icc 0 τ, ∫ t in Icc 0 1, f s t) ≤
      (∫ s in Icc 0 τ, ∫ t in Icc 0 τ, f s t) + τ * c :=
    (setIntegral_mono_on (i1.mono sb).integrableOn_Icc (it.add c1) measurableSet_Icc fun s hs => by
      dsimp only [Pi.add_apply]; linarith [d1 (fc (sb hs)) fun _ ht h => ho (sb hs) ht (.inr h),
        mul_nonneg hτ0.le hc0]).trans_eq (by
      simp only [Pi.add_apply]; rw [integral_add it c1, setIntegral_const,
        volume_real_Icc_of_le hτ0.le, sub_zero, smul_eq_mul])
  have hi := d1 i1 fun s hs h => (setIntegral_mono_on (fc hs).integrableOn_Icc
    (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
    fun _ ht => ho hs ht (.inl h)).trans_eq (by simp)
  linarith [mul_nonneg hτ0.le hc0]
private theorem s5_small_ilt_event {J : CanonOmega → ℝ} (hJ : IsIntersectionLocalTime s2_canonW
    s2_canonW' s2_canonP J) {δ ρ τ η : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hδρ : δ ≤ ρ) (hτ0 : 0 < τ) (hτ1
    : τ ≤ 1) (hη : 0 < η) (hτ_small : τ ≤ (η / 2) * s2_canonP.real (s5_closedTube δ)) {gm g'm : ℝ →
    ℝ × ℝ} (hgm : ContinuousOn gm (Icc 0 1)) (hg'm : ContinuousOn g'm (Icc 0 1)) (hsep : ∀ s ∈ Icc
    (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (τ < s ∨ τ < t) → 3 * ρ ≤ euclidDist (gm s) (g'm t)) {T :
    CanonOmega → CanonOmega} (hTm : Measurable T) (hshift : ∀ᵐ o ∂s2_canonP, ∀ t ∈ Icc (0 : ℝ) 1,
    s2_canonW t (T o) = ((s2_canonW t o).1 + (gm t).1, (s2_canonW t o).2 + (gm t).2) ∧ s2_canonW' t
    (T o) = ((s2_canonW' t o).1 + (g'm t).1, (s2_canonW' t o).2 + (g'm t).2)) (hac :
    Measure.AbsolutelyContinuous (s2_canonP.map T) s2_canonP) : ∃ S : Set CanonOmega, MeasurableSet
    S ∧ s2_canonP (s5_closedTube δ) / 2 ≤ s2_canonP S ∧ S ⊆ s5_closedTube δ ∧ (∀ᵐ o ∂s2_canonP, o ∈
    S → J (T o) ≤ η) := by
  have hWc := s2_canon_isIndepPlanarBMs; have := hWc.1.1
  obtain ⟨tm, _, tp⟩ := s5_closedTube_props hδ
  have sm : ∀ (e : ℝ) {r : ℝ}, 0 < r → r ≤ 1 → {g g' : ℝ → ℝ × ℝ} →
      ContinuousOn g (Icc 0 1) → ContinuousOn g' (Icc 0 1) →
      Measurable fun o : CanonOmega => ∫ s in Icc 0 r, ∫ t in Icc 0 r, planarHeatKernel e
        ((s2_canonW s o).1 + (g s).1, (s2_canonW s o).2 + (g s).2)
        ((s2_canonW' t o).1 + (g' t).1, (s2_canonW' t o).2 + (g' t).2) :=
    fun e {_} h1 h2 {_ _} hg hg' => s5a_m e h1 h2 hg hg'
  have sq : ∀ {f : ℕ → CanonOmega → ℝ} {f0 : CanonOmega → ℝ},
      (∀ n, MemLp (f n) 2 s2_canonP) → MemLp f0 2 s2_canonP →
      Tendsto (fun n => ∫ o, (f n o - f0 o) ^ 2 ∂s2_canonP) atTop (nhds 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ o ∂s2_canonP, Tendsto (fun k => f (φ k) o) atTop (nhds (f0 o))
    := fun hf hf0 ht => s5a_q hf hf0 ht
  generalize s2_canonP = P0, s2_canonW = W0, s2_canonW' = W0', s5_closedTube δ = T0 at *
  let es (n : ℕ) : ℝ := 1 / (n + 1)
  have ep (n : ℕ) : 0 < es n := by positivity
  have e0 : Tendsto es atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lp (n) : MemLp (approxIntersectionLocalTime W0 W0' (es n)) 2 P0 := by
    have m := sm (es n) zero_lt_one le_rfl (g := fun _ => (0, 0)) (g' := fun _ => (0, 0))
      continuousOn_const continuousOn_const
    simp only [add_zero] at m; set C := (2 * Real.pi * es n)⁻¹
    exact .of_bound m.aestronglyMeasurable C (.of_forall fun _ =>
      (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top (C := C) fun _ _ =>
        (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top (C := C) fun _ _ => by
          rw [norm_of_nonneg (by unfold planarHeatKernel; positivity)]
          exact mul_le_of_le_one_right (by positivity)
            (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans_eq (by simp)).trans_eq
        (by simp))
  obtain ⟨z, hz, ja⟩ := sq lp hJ.1
    (hJ.2.2.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ e0 (.of_forall ep)))
  let Jb (k : ℕ) (o : CanonOmega) := ∫ s in Icc 0 τ, ∫ t in Icc 0 τ, planarHeatKernel (es (z k))
    ((W0 s o).1 + (gm s).1, (W0 s o).2 + (gm s).2)
    ((W0' t o).1 + (g'm t).1, (W0' t o).2 + (g'm t).2)
  have jm (k : ℕ) : Measurable fun o => ENNReal.ofReal (Jb k o) :=
    measurable_ofReal.comp (sm _ hτ0 hτ1 hgm hg'm)
  let Jl (o : CanonOmega) := liminf (fun k => ENNReal.ofReal (Jb k o)) atTop
  have lm : Measurable Jl := .liminf jm
  have bd : P0 {o | ENNReal.ofReal η < Jl o} ≤ P0 (T0) / 2 := by
    let a := ENNReal.ofReal η
    refine (ENNReal.mul_le_mul_iff_right (ofReal_pos.mpr hη).ne' ofReal_ne_top).mp
      (((mul_le_mul_right (measure_mono fun o (h : a < Jl o) => h.le) a).trans
        ((mul_meas_ge_le_lintegral₀ lm.aemeasurable a).trans ((lintegral_liminf_le jm).trans
          (liminf_le_of_le (by isBoundedDefault) fun _ b => let ⟨k, hk⟩ := b.exists
            hk.trans (s3_shifted_box_heat_le hWc hτ0 hτ1 (ep (z k)) hgm
              hg'm))))).trans ?_)
    rw [← ofReal_toReal (measure_ne_top P0 (T0)), ← ofReal_ofNat 2,
      ← ofReal_div_of_pos two_pos, ← ofReal_mul hη.le]
    exact ofReal_le_ofReal (by change τ ≤ η * (P0.real _ / 2); linarith)
  refine ⟨_, tm.inter (measurableSet_le lm measurable_const),
    (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top (measure_ne_top _ _) two_ne_zero)).mp
      ((ENNReal.add_halves _).trans_le (((measure_mono fun _ h => (le_or_gt (Jl _) _).imp
        (⟨h, ·⟩) id).trans (measure_union_le _ _)).trans (add_le_add_right bd _))),
    inter_subset_left, ?_⟩
  filter_upwards [(Measure.QuasiMeasurePreserving.mk hTm hac).ae ja, hshift] with o hJT sh hS
  have bk (k : ℕ) : approxIntersectionLocalTime W0 W0' (es (z k)) (T o) ≤
      Jb k o + 4 * es (z k) / (Real.pi * ρ ^ 4) := by
    have heq : (∫ s in Icc 0 τ, ∫ t in Icc 0 τ,
        planarHeatKernel (es (z k)) (W0 s (T o)) (W0' t (T o))) = Jb k o :=
      setIntegral_congr_fun measurableSet_Icc fun s hs => setIntegral_congr_fun measurableSet_Icc
        fun t ht => by
          rw [(sh s ⟨hs.1, hs.2.trans hτ1⟩).1, (sh t ⟨ht.1, ht.2.trans hτ1⟩).2]
    rw [← heq]
    exact s5a_bk hρ hτ0 hτ1 (ep _) ((hWc.1.2.2.1 _).prodMk (hWc.2.1.2.2.1 _))
      ((hWc.2.2.1.2.2.1 _).prodMk (hWc.2.2.2.1.2.2.1 _)) fun s hs t ht q => by
        rw [(sh s hs).1, (sh t ht).2]
        linarith [(abs_le.mp (s5a_s (gm s) (g'm t) (W0 s o) (W0' t o))).1,
          hsep s hs t ht q, (tp o hS.1 s hs).1, (tp o hS.1 t ht).2]
  have ct : Tendsto (fun k => ENNReal.ofReal (4 * es (z k) / (Real.pi * ρ ^ 4))) atTop (nhds 0) :=
    by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
        (((e0.comp hz.tendsto_atTop).const_mul 4).div_const (Real.pi * ρ ^ 4))
  have st := ENNReal.Tendsto.sub ((ENNReal.continuous_ofReal.tendsto _).comp hJT) ct
    (Or.inr zero_ne_top)
  rw [tsub_zero] at st
  exact (ofReal_le_ofReal_iff hη.le).mp ((st.liminf_eq ▸ liminf_le_liminf (.of_forall fun k =>
    tsub_le_iff_right.mpr ((ofReal_le_ofReal (bk k)).trans ofReal_add_le))).trans hS.2)
private theorem s5_cm_seq_lower_bound {X J : CanonOmega → ℝ} {Xn : ℕ → CanonOmega → ℝ} (hX : MemLp X
    2 s2_canonP) (hJ : MemLp J 2 s2_canonP) (hXn : ∀ n, MemLp (Xn n) 2 s2_canonP) (hl2 : Tendsto
    (fun n => ∫ o, (Xn n o - X o) ^ 2 ∂s2_canonP) atTop (nhds 0)) {η : ℝ} {T : CanonOmega →
    CanonOmega} {G : CanonOmega → ℝ} {E : ℝ} (hE0 : 0 ≤ E) (hTm : Measurable T) (hG : MemLp G 2
    s2_canonP) (hGE : ∫ o, G o ^ 2 ∂s2_canonP = E) (hcm : ∀ F : CanonOmega → ENNReal, Measurable F →
    ∫⁻ o, F o ∂s2_canonP = ∫⁻ o, F (T o) * ENNReal.ofReal (exp (-G o - E / 2)) ∂s2_canonP) (hac :
    Measure.AbsolutelyContinuous (s2_canonP.map T) s2_canonP) {S : Set CanonOmega} (hSm :
    MeasurableSet S) {p0 : ℝ} (hp0 : 0 < p0) (hSge : ENNReal.ofReal p0 ≤ s2_canonP S) (hJ_le : ∀ᵐ o
    ∂s2_canonP, o ∈ S → J (T o) ≤ η) {Mdet V : ℝ} (hV0 : 0 ≤ V) {Mn : ℕ → ℝ} {Rn : ℕ → CanonOmega →
    ℝ} (hMn_t : ∀ᶠ n in atTop, Mdet - 1 ≤ Mn n) (hRn : ∀ᶠ n in atTop, MemLp (Rn n) 2 s2_canonP ∧ ∫
    o, Rn n o ^ 2 ∂s2_canonP ≤ V ∧ (∀ᵐ o ∂s2_canonP, o ∈ S → Mn n - |Rn n o| ≤ Xn n (T o))) :
    ENNReal.ofReal (p0 / 2) * ENNReal.ofReal (exp (Mdet - 2 - (sqrt (V + 1) + sqrt (E + 1)) / sqrt
    (p0 / 2) - E / 2)) ≤ ∫⁻ o in {o | J o ≤ η}, ENNReal.ofReal (exp (X o)) ∂s2_canonP := by
  have := s2_canon_isIndepPlanarBMs.1.1; obtain ⟨z, hz, sb⟩ := s5a_q hXn hX hl2
  generalize s2_canonP = P0 at *; set X' := hX.1.mk X; set J' := hJ.1.mk J
  have xm := hX.1.stronglyMeasurable_mk.measurable; have jm := hJ.1.stronglyMeasurable_mk.measurable
  have q0 := Measure.QuasiMeasurePreserving.mk hTm hac; let Y (k : ℕ) := (hXn (z k)).1.mk (Xn (z k))
  have ym (k) := (hXn (z k)).1.stronglyMeasurable_mk.measurable
  have ya (k : ℕ) := q0.ae (hXn (z k)).1.ae_eq_mk
  have ty : ∀ᵐ o ∂P0, Tendsto (fun k => Y k (T o)) atTop (nhds (X' (T o))) := by
    filter_upwards [q0.ae sb, q0.ae hX.1.ae_eq_mk, ae_all_iff.mpr ya] with _ t x y
    exact (x ▸ t).congr y
  let bd (k) := {o | 1 ≤ dist (Y k (T o)) (X' (T o))}
  obtain ⟨k, ⟨k1, k2⟩, hR, RV, Rg⟩ := (((((tendstoInMeasure_of_tendsto_ae
    (fun k => ((ym k).comp hTm).aestronglyMeasurable) ty) 1 zero_lt_one).eventually
    (gt_mem_nhds (ofReal_pos.mpr (half_pos hp0)))).and (hz.tendsto_atTop.eventually hMn_t)).and
    (hz.tendsto_atTop.eventually hRn)).exists
  let U := S \ bd k; set p := P0.real U; have uf : P0 U ≠ ⊤ := measure_ne_top _ _
  have um : MeasurableSet U := hSm.diff
    (measurableSet_le measurable_const (((ym k).comp hTm).dist (xm.comp hTm)))
  have ug : ENNReal.ofReal (p0 / 2) ≤ P0 U :=
    (ENNReal.add_le_add_iff_right ofReal_ne_top).mp <| by
      rw [← ofReal_add (half_pos hp0).le (half_pos hp0).le, _root_.add_halves]
      have hk1 : P0 (bd k) ≤ ENNReal.ofReal (p0 / 2) := (measure_mono fun o
        (h : 1 ≤ dist (Y k (T o)) (X' (T o))) => show (1 : ENNReal) ≤ edist (Y k (T o)) (X' (T o))
        from edist_dist (Y k (T o)) (X' (T o)) ▸ ENNReal.one_le_ofReal.mpr h).trans k1.le
      exact hSge.trans ((measure_mono (subset_sdiff_union S (bd k))).trans
        ((measure_union_le (S \ bd k) (bd k)).trans (add_le_add le_rfl hk1)))
  have p2 : p0 / 2 ≤ p := (ofReal_le_iff_le_toReal uf).mp ug
  have hp : 0 < p := (half_pos hp0).trans_le p2
  let F := {o | J' o ≤ η}.indicator fun o => ENNReal.ofReal (exp (X' o))
  rw [← lintegral_indicator₀ (nullMeasurableSet_le hJ.1.aemeasurable aemeasurable_const),
    lintegral_congr_ae (g := F) (by
      filter_upwards [hX.1.ae_eq_mk, hJ.1.ae_eq_mk] with o (x : X o = X' o) (j : J o = J' o)
      by_cases q : J' o ≤ η <;> simp [F, q, j, x]),
    hcm F ((measurable_ofReal.comp (continuous_exp.measurable.comp xm)).indicator
      (measurableSet_le jm measurable_const))]
  have r1 : IntegrableOn _ U _ := (hR.integrable one_le_two).abs.integrableOn
  have g1 : IntegrableOn G U _ := (hG.integrable one_le_two).integrableOn
  have hc (r : ℝ) : IntegrableOn (fun _ => r) U P0 := integrableOn_const uf
  let c0 := Mdet - 2 - E / 2; let Z (o : CanonOmega) := c0 - |Rn (z k) o| - G o
  have zi : IntegrableOn Z U P0 := ((hc c0).sub r1).sub g1
  set mZ := (∫ o in U, Z o ∂P0) / p
  have l1 {Q : CanonOmega → ℝ} {W : ℝ} (hQ : MemLp Q 2 P0) (h0 : 0 ≤ W)
      (hW : ∫ o, Q o ^ 2 ∂P0 ≤ W) : ∫ o in U, |Q o| ∂P0 ≤ sqrt p * sqrt (W + 1) := by
    have qp : IntegrableOn _ U _ := hQ.integrable_sq.integrableOn.const_mul p
    have hi := (integral_const_mul (2 * sqrt p * sqrt (W + 1)) _).symm.trans_le (integral_mono
      ((hQ.integrable one_le_two).abs.integrableOn.const_mul _) (qp.add (hc (W + 1))) fun o => by
        change _ ≤ p * Q o ^ 2 + (W + 1); nlinarith [sq_nonneg (sqrt p * |Q o| - sqrt (W + 1)),
          sq_abs (Q o), sq_sqrt hp.le, sq_sqrt (show 0 ≤ W + 1 by linarith)])
    change _ ≤ ∫ o in U, (p * Q o ^ 2 + (W + 1)) ∂P0 at hi
    rw [integral_add qp (hc _), integral_const_mul, setIntegral_const, smul_eq_mul] at hi
    nlinarith [mul_le_mul_of_nonneg_left ((setIntegral_le_integral (s := U) hQ.integrable_sq
      (.of_forall fun _ => sq_nonneg _)).trans hW) hp.le, sq_sqrt hp.le, sq_sqrt (show 0 ≤ W + 1 by
      linarith), mul_pos (sqrt_pos.mpr hp) (sqrt_pos.mpr (show 0 < W + 1 by linarith))]
  set s := sqrt (V + 1) + sqrt (E + 1); have hm : Mdet - 2 - s / sqrt (p0 / 2) - E / 2 ≤ mZ := by
    have hi : p * mZ = p * c0 - (∫ o in U, |Rn (z k) o| ∂P0) - ∫ o in U, G o ∂P0 := by
      have i1 : IntegrableOn (fun o => c0 - |Rn (z k) o|) U P0 := (hc c0).sub r1
      rw [mul_div_cancel₀ _ hp.ne']; dsimp only [Z]
      rw [integral_sub i1 g1, integral_sub (hc c0) r1, setIntegral_const, smul_eq_mul]
    have : sqrt p * s ≤ p * (s / sqrt (p0 / 2)) := (show sqrt p * s = p * (s / sqrt p) by
      have := (sqrt_pos.mpr hp).ne'; field_simp; rw [sq_sqrt hp.le]; ring).trans_le
      (by have := half_pos hp0; gcongr)
    dsimp only [c0] at hi; nlinarith [l1 hR hV0 RV,
      (integral_mono g1 g1.abs fun _ => le_abs_self _).trans (l1 hG hE0 hGE.le)]
  have zm : IntegrableOn (Z · - mZ) U P0 := zi.sub (hc mZ)
  have li : IntegrableOn (fun o => max (0 : ℝ) (1 + (Z o - mZ))) U P0 :=
    ((hc 1).add zm).pos_part.congr (.of_forall fun _ => max_comm _ _)
  have mn : p ≤ ∫ o in U, max (0 : ℝ) (1 + (Z o - mZ)) ∂P0 := by
    have := integral_mono ((hc 1).add zm) li fun _ => le_max_right 0 _
    change ∫ o in U, (1 + (Z o - mZ)) ∂P0 ≤ _ at this
    rw [integral_add (hc 1) zm, integral_sub zi (hc mZ), setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, mul_one, mul_div_cancel₀ _ hp.ne'] at this; linarith
  refine ((mul_comm _ _).trans_le (mul_le_mul (ofReal_le_ofReal (exp_le_exp.mpr hm))
    (ug.trans (ofReal_toReal uf ▸ ofReal_le_ofReal mn)) zero_le zero_le)).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal li (.of_forall fun _ => le_max_left _ _),
    ← lintegral_const_mul' _ _ ofReal_ne_top]
  refine (lintegral_mono_ae ((ae_restrict_iff' um).mpr ?_)).trans (setLIntegral_le_lintegral _ _)
  filter_upwards [hJ_le, q0.ae hJ.1.ae_eq_mk, Rg, ya k] with o hj (je : J (T o) = J' (T o)) hr hy hU
  have jt : T o ∈ {o | J' o ≤ η} := show J' (T o) ≤ η by rw [← je]; exact hj hU.1
  simp only [F, indicator_of_mem jt, ← ofReal_mul (exp_pos _).le, ← exp_add]
  refine ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (max_le (exp_pos _).le
    (by linarith [add_one_le_exp (Z o - mZ)])) (exp_pos _).le).trans ?_)
  rw [← exp_add, add_sub_cancel]; gcongr
  have := abs_lt.mp (lt_of_not_ge (by simpa [bd, dist_eq] using hU.2))
  have := hy ▸ hr hU.1; dsimp only [Z, c0]; linarith
private theorem s5_box_dsum_l2 {C0 B L0 : ℝ} (hC0 : 0 < C0) (hB : 1 ≤ B) (hL0 : 0 ≤ L0)
    (n : ℕ) {Nτ : ℕ} (hNτ : Nτ ≤ 2 ^ n) {gm g'm : ℝ → ℝ × ℝ}
    (hgm0 : gm 0 = (0, 0)) (hg'm0 : g'm 0 = (0, 0))
    (hdist : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, euclidDist (gm s) (g'm t) ≤ B)
    (hinc : ∀ j < Nτ, |(gm ((j + 1 : ℝ) / 2 ^ n)).1 - (gm ((j : ℝ) / 2 ^ n)).1| ≤ L0 / 2 ^ n ∧
      |(g'm ((j + 1 : ℝ) / 2 ^ n)).1 - (g'm ((j : ℝ) / 2 ^ n)).1| ≤ L0 / 2 ^ n)
    (hpt : ∀ (s t : ℝ) (Δ : ℝ × ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      0 < s + t → euclidDist Δ (0, 0) ≤ B → MemLp (fun o =>
        logPlusInv ((s2_canonW s o).1 + Δ.1, (s2_canonW s o).2 + Δ.2) (s2_canonW' t o))
        2 s2_canonP ∧
      ∫ o, (logPlusInv ((s2_canonW s o).1 + Δ.1, (s2_canonW s o).2 + Δ.2) (s2_canonW' t o)) ^ 2
        ∂s2_canonP ≤ C0 * (s + t) ^ (-(1 / 2 : ℝ))) :
    let box : CanonOmega → ℝ := fun o => ∑ j ∈ Finset.range Nτ, ∑ k ∈ Finset.range Nτ, logPlusInv
        ((s2_canonW ((j : ℝ) / 2 ^ n) o).1 + (gm ((j : ℝ) / 2 ^ n)).1,
         (s2_canonW ((j : ℝ) / 2 ^ n) o).2 + (gm ((j : ℝ) / 2 ^ n)).2)
        ((s2_canonW' ((k : ℝ) / 2 ^ n) o).1 + (g'm ((k : ℝ) / 2 ^ n)).1,
         (s2_canonW' ((k : ℝ) / 2 ^ n) o).2 + (g'm ((k : ℝ) / 2 ^ n)).2) *
      ((gm ((j + 1 : ℝ) / 2 ^ n)).1 - (gm ((j : ℝ) / 2 ^ n)).1) *
      ((g'm ((k + 1 : ℝ) / 2 ^ n)).1 - (g'm ((k : ℝ) / 2 ^ n)).1)
    MemLp box 2 s2_canonP ∧ ∫ o, box o ^ 2 ∂s2_canonP ≤ 3 * C0 * L0 ^ 4 := by
  have _ := hB; have := s2_canon_isIndepPlanarBMs.1.1
  let M : ℝ := 2 ^ n; let h : ℝ := 1 / M; let u (i : ℕ) : ℝ := i / M
  have hM : 0 < M := by positivity
  let K (j k : ℕ) (o : CanonOmega) := logPlusInv
    ((s2_canonW (u j) o).1 + (gm (u j)).1, (s2_canonW (u j) o).2 + (gm (u j)).2)
    ((s2_canonW' (u k) o).1 + (g'm (u k)).1, (s2_canonW' (u k) o).2 + (g'm (u k)).2)
  let dg (f : ℝ → ℝ × ℝ) (j : ℕ) := (f (((j : ℝ) + 1) / M)).1 - (f (u j)).1
  have k0 (o : CanonOmega) : K 0 0 o = 0 := by
    simp [K, u, (s2_canon_zero o).1, (s2_canon_zero o).2, hgm0, hg'm0, logPlusInv, euclidDist]
  let v (p : ℕ × ℕ) : ℝ := (p.1 + p.2) / M
  have kl {j k} (hj : j < Nτ) (hk : k < Nτ) (ne : j + k ≠ 0) :
      MemLp (K j k) 2 s2_canonP ∧ ∫ o, K j k o ^ 2 ∂s2_canonP ≤ C0 * (sqrt (v (j, k)))⁻¹ := by
    have m {i} (hi : i < Nτ) : u i ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hM).mpr (by dsimp only [M]; exact_mod_cast (hi.trans_le hNτ).le)⟩
    have e : K j k = fun o => logPlusInv ((s2_canonW (u j) o).1 + ((gm (u j)).1 - (g'm (u k)).1),
        (s2_canonW (u j) o).2 + ((gm (u j)).2 - (g'm (u k)).2)) (s2_canonW' (u k) o) :=
      funext fun _ => congrArg (fun x => max 0 (-log (sqrt x))) (by ring)
    have r := hpt _ _ (_, _) (m hj) (m hk)
      ((add_div (j : ℝ) k M).symm ▸ div_pos (by exact_mod_cast Nat.pos_of_ne_zero ne) hM)
      (by simpa [euclidDist] using hdist _ (m hj) _ (m hk))
    exact ⟨e.symm ▸ r.1, e.symm ▸ r.2.trans_eq
      (by rw [← add_div, rpow_neg (by positivity), ← sqrt_eq_rpow])⟩
  have bm : MemLp (fun o => ∑ j ∈ Finset.range Nτ, ∑ k ∈ Finset.range Nτ,
      K j k o * dg gm j * dg g'm k) 2 s2_canonP :=
    memLp_finsetSum _ fun j hj => memLp_finsetSum _ fun k hk =>
      (eq_or_ne (j + k) 0).elim
        (fun q => by obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := by omega
                     simp [k0]) fun q => by
          simpa only [mul_assoc] using (kl (mem_range.mp hj) (mem_range.mp hk) q).1.mul_const _
  refine ⟨bm, ?_⟩
  let S := (Finset.range Nτ ×ˢ Finset.range Nτ).filter fun p => p.1 + p.2 ≠ 0
  have vp {p} (hp : p ∈ S) : 0 < v p :=
    div_pos (by exact_mod_cast Nat.pos_of_ne_zero (mem_filter.mp hp).2) hM
  let ws := ∑ p ∈ S, h ^ 2 * (sqrt (v p))⁻¹; have wb : ws ≤ 3 := by
    have d1 (m : ℕ) : ∑ j ∈ Finset.Ico 1 (m + 1), (sqrt j)⁻¹ ≤ 2 * sqrt m := by
      induction m with
      | zero => simp
      | succ m ih =>
        set a := sqrt ((m + 1 : ℕ) : ℝ); set b := sqrt (m : ℝ)
        have : (a + b) * (a - b) = 1 := by rw [← sq_sub_sq, sq_sqrt (by positivity),
          sq_sqrt (by positivity), Nat.cast_succ, add_sub_cancel_left]
        rw [sum_Ico_succ_top (by omega)]; linarith [(inv_le_iff_one_le_mul₀
          (sqrt_pos.mpr (by positivity) : 0 < a)).mpr (show 1 ≤ 2 * (a - b) * a by
            nlinarith [show b ≤ a from sqrt_le_sqrt (by exact_mod_cast m.le_succ)])]
    let g (j : ℕ) : ℝ := if j = 0 then 1 else (sqrt j)⁻¹
    have le : ∑ p ∈ S, (sqrt ((p.1 : ℝ) + p.2))⁻¹ ≤ M + M * (2 * sqrt M) := by
      refine ((sum_le_sum (g := fun p => g p.1) fun p hp => ?_).trans
        (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans
          (product_subset_product (range_mono hNτ) (range_mono hNτ)))
          fun _ _ _ => by simp only [g]; split_ifs <;> positivity)).trans ?_
      · have q : p.1 + p.2 ≠ 0 := (mem_filter.mp hp).2
        rcases eq_or_ne p.1 0 with h0 | h0
        · simp only [g, h0, ↓reduceIte, Nat.cast_zero, zero_add]
          exact inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ p.2)))
        · simp only [g, h0, ↓reduceIte]
          exact inv_anti₀ (sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero h0))
            (sqrt_le_sqrt (le_add_of_nonneg_right (Nat.cast_nonneg _)))
      · rw [sum_product]; nth_rw 1 [range_eq_Ico]
        rw [← sum_Ico_consecutive _ (Nat.zero_le 1) (Nat.one_le_pow n 2 (by norm_num))]
        refine add_le_add (by simp [g, M]) ?_
        rw [sum_congr rfl fun j hj => show ∑ _ ∈ Finset.range (2 ^ n), g j = M * (sqrt j)⁻¹ by
          simp [g, if_neg (Nat.one_le_iff_ne_zero.mp (mem_Ico.mp hj).1), M], ← mul_sum]
        exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
          (Ico_subset_Ico_right (Nat.le_succ _)) fun _ _ _ => by positivity).trans
          (by simpa [M] using d1 (2 ^ n))) hM.le
    rw [show ws = h ^ 2 * sqrt M * ∑ p ∈ S, (sqrt ((p.1 : ℝ) + p.2))⁻¹ by
      rw [mul_sum]; exact sum_congr rfl fun p _ => by
        simp only [v, sqrt_div (by positivity : (0 : ℝ) ≤ p.1 + p.2), inv_div]; ring]
    refine (mul_le_mul_of_nonneg_left le (by positivity)).trans ?_
    rw [show h ^ 2 * sqrt M * (M + M * (2 * sqrt M)) = (sqrt M)⁻¹ + 2 by
      dsimp only [h]; field_simp; nlinarith [sq_sqrt hM.le]]
    linarith [inv_le_one_of_one_le₀ (one_le_sqrt.mpr (one_le_pow₀ (by norm_num) : 1 ≤ M))]
  have kp {p} (hp : p ∈ S) := let ⟨ab, q⟩ := mem_filter.mp hp; let ⟨a, b⟩ := mem_product.mp ab
    kl (mem_range.mp a) (mem_range.mp b) q
  have hi : ∀ p ∈ S, Integrable (fun o => h ^ 2 * sqrt (v p) * K p.1 p.2 o ^ 2) s2_canonP :=
    fun _ hp => (kp hp).1.integrable_sq.const_mul _
  refine (integral_mono bm.integrable_sq ((integrable_finsetSum S hi).const_mul (L0 ^ 4 * ws))
    fun o => ?_).trans ?_
  · have h1 : |∑ j ∈ Finset.range Nτ, ∑ k ∈ Finset.range Nτ, K j k o * dg gm j * dg g'm k| ≤
        L0 ^ 2 * ∑ p ∈ S, h ^ 2 * K p.1 p.2 o := by
      rw [← sum_product', mul_sum]; refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [← sum_subset (filter_subset (fun p : ℕ × ℕ => p.1 + p.2 ≠ 0) _) fun ⟨j, k⟩ a b => by
        have : j + k = 0 := by by_contra q; exact b (show (j, k) ∈ S from mem_filter.mpr ⟨a, q⟩)
        obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := by omega
        simp [k0]]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨j, k⟩ := mem_product.mp (mem_filter.mp hp).1
      rw [abs_mul, abs_mul, abs_of_nonneg (le_max_left _ _), mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (hinc _ (mem_range.mp j)).1
        (hinc _ (mem_range.mp k)).2 (abs_nonneg _) (by positivity)) (le_max_left _ _)).trans_eq
        (by dsimp only [h, M, K, logPlusInv]; ring)
    let r (p : ℕ × ℕ) := sqrt (sqrt (v p))
    have cs := sum_mul_sq_le_sq_mul_sq S (fun p => h * (r p)⁻¹) (fun p => h * r p * K p.1 p.2 o)
    rw [sum_congr rfl fun p hp => show h * (r p)⁻¹ * (h * r p * K p.1 p.2 o) = h ^ 2 * K p.1 p.2 o
        by have : r p ≠ 0 := (sqrt_pos.mpr (sqrt_pos.mpr (vp hp))).ne'; field_simp,
      sum_congr rfl fun p _ => show (h * (r p)⁻¹) ^ 2 = h ^ 2 * (sqrt (v p))⁻¹ by
        rw [mul_pow, inv_pow, sq_sqrt (sqrt_nonneg _)],
      sum_congr rfl fun p _ => show (h * r p * K p.1 p.2 o) ^ 2 = h ^ 2 * sqrt (v p) *
        K p.1 p.2 o ^ 2 by rw [mul_pow, mul_pow, sq_sqrt (sqrt_nonneg _)]] at cs
    rw [← sq_abs]; refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans ?_
    rw [mul_pow, ← pow_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left cs (by positivity)
  · rw [integral_const_mul, integral_finsetSum S hi]
    have s2 : ∑ p ∈ S, ∫ o, h ^ 2 * sqrt (v p) * K p.1 p.2 o ^ 2 ∂s2_canonP ≤ C0 :=
      ((sum_le_sum fun p hp => show _ ≤ h ^ 2 * C0 by
        rw [integral_const_mul]; have := sqrt_pos.mpr (vp hp)
        exact (mul_le_mul_of_nonneg_left (kp hp).2 (by positivity)).trans_eq
          (by field_simp)).trans_eq (sum_const _)).trans <| by
        have : S.card ≤ 2 ^ n * 2 ^ n := (card_filter_le _ _).trans
          (by simpa using Nat.mul_le_mul hNτ hNτ)
        rw [nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right (show (S.card : ℝ) ≤ M ^ 2 by
          rw [sq]; dsimp only [M]; exact_mod_cast this) (by positivity)).trans_eq
          (by dsimp only [h]; field_simp)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left wb (by positivity)) s2
      (sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity) (by positivity)).trans_eq
      (by ring)
private theorem s5a_p {φ : ℝ → ℝ} (hc : Continuous φ) (hp : Function.Periodic φ 1) {N : ℕ} {τ sc :
    ℝ} (hτ1 : 0 < 1 - τ) (hsc : 0 < sc) (heq : sc = (N : ℝ) / (1 - τ)) : sc * ∫ s in Icc τ 1, φ (sc
    * (s - τ)) = (N : ℝ) * ∫ u in Icc 0 1, φ u := by
  have hN : sc * (1 - τ) = N := by rw [heq]; field_simp
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right (fun w => φ (sc * w)) τ, sub_self,
    intervalIntegral.integral_comp_mul_left φ hsc.ne', smul_eq_mul, mul_zero, hN,
    mul_inv_cancel_left₀ hsc.ne', integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]; clear hN heq
  induction N with
  | zero => simp
  | succ k ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 k)
      (hc.intervalIntegrable k _), ih, Nat.cast_succ, add_one_mul]
    congr 1; simpa using hp.intervalIntegral_add_eq k 0
private theorem s5_piecewise_energy_le {m m0 N : ℕ} (hm0 : m0 ≤ m) (hN : 1 ≤ N) {τ sc : ℝ} (hτ0 : 0
    < τ) (hτ1 : 0 < 1 - τ) (hNτ_m : ((2 ^ (m - m0) : ℕ) : ℝ) / 2 ^ m = τ) (hsc_eq : sc = (N : ℝ) /
    (1 - τ)) (f γ : ℝ → ℝ × ℝ) (df1 df2 : ℝ → ℝ) (hfc : ContinuousOn f (Icc 0 1)) (hx0 : |(γ 0).1| ≤
    1 / 2) (hflo : ∀ s ≤ τ, f s = ((s / τ) * (γ 0).1, 0)) (hfhi : ∀ s > τ, HasDerivAt (fun u => (f
    u).1) (df1 s) s ∧ HasDerivAt (fun u => (f u).2) (df2 s) s) (hdf1 : df1 = fun s => sc * deriv
    (fun u => (γ u).1) (sc * (s - τ))) (hdf2 : df2 = fun s => sc * deriv (fun u => (γ u).2) (sc * (s
    - τ))) (hcd1 : Continuous (deriv (fun u => (γ u).1))) (hcd2 : Continuous (deriv (fun u => (γ
    u).2))) (hcdp : ∀ u, deriv (fun s => (γ s).1) (u + 1) = deriv (fun s => (γ s).1) u ∧ deriv (fun
    s => (γ s).2) (u + 1) = deriv (fun s => (γ s).2) u) : (2 : ℝ) ^ m * ∑ j ∈ Finset.range (2 ^ m),
    (((f ((j + 1 : ℝ) / 2 ^ m)).1 - (f ((j : ℝ) / 2 ^ m)).1) ^ 2 + ((f ((j + 1 : ℝ) / 2 ^ m)).2 - (f
    ((j : ℝ) / 2 ^ m)).2) ^ 2) ≤ (1 / (2 * τ)) + ((N : ℝ) ^ 2 / (1 - τ)) * ∫ u in Icc 0 1, ((deriv
    (fun s => (γ s).1) u) ^ 2 + (deriv (fun s => (γ s).2) u) ^ 2) := by
  have _ := hm0; let M : ℝ := 2 ^ m; have hM : 0 < M := by positivity
  have cs : 0 < sc := hsc_eq ▸ div_pos (by exact_mod_cast hN) hτ1; have tl : τ ≤ 1 := by linarith
  have c1 : Continuous df1 := by rw [hdf1]; fun_prop
  have c2 : Continuous df2 := by rw [hdf2]; fun_prop
  let d (s : ℝ) : ℝ × ℝ := if s < τ then ((γ 0).1 / τ, 0) else (df1 s, df2 s)
  have hd {s} (hs : s ≠ τ) :
      HasDerivAt (fun u => (f u).1) (d s).1 s ∧ HasDerivAt (fun u => (f u).2) (d s).2 s := by
    rcases hs.lt_or_gt with h | h
    · have e := Eventually.mono (Iio_mem_nhds h) fun u (u' : u < τ) => hflo u u'.le
      simp only [d, if_pos h]
      exact ⟨((by simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using ((hasDerivAt_id s).div_const
        τ).mul_const (γ 0).1 : HasDerivAt _ _ s)).congr_of_eventuallyEq
        (e.mono fun _ => congrArg Prod.fst),
        (hasDerivAt_const s 0).congr_of_eventuallyEq (e.mono fun _ => congrArg Prod.snd)⟩
    · simpa only [d, if_neg h.not_gt] using hfhi s h
  have hne (j : ℕ) {u} (hu : u ∈ Ioo ((j : ℝ) / M) ((j + 1) / M)) : u ≠ τ :=
    (lt_or_ge j (2 ^ (m - m0))).elim
      (fun h => (hu.2.trans_le (hNτ_m ▸ div_le_div_of_nonneg_right (by exact_mod_cast h) hM.le)).ne)
      (fun h => (hu.1.trans_le' (hNτ_m ▸ div_le_div_of_nonneg_right (by exact_mod_cast h)
        hM.le)).ne')
  let sf (s : ℝ) := (d s).1 ^ 2 + (d s).2 ^ 2
  have ae : (fun s => deriv (fun u => (f u).1) s ^ 2 + deriv (fun u => (f u).2) s ^ 2)
      =ᵐ[volume] sf := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton τ)] with s hs
    rw [(hd hs).1.deriv, (hd hs).2.deriv]
  have mk (z : ℝ × ℝ → ℝ) (hg : Continuous fun s => z (df1 s, df2 s)) :
      IntegrableOn (fun s => z (d s)) (Icc 0 1) := by
    rw [← Icc_union_Icc_eq_Icc hτ0.le tl]
    exact (((integrableOn_const measure_Ioo_lt_top.ne).congr_fun
      (fun _ h => show z ((γ 0).1 / τ, 0) = z (d _) by simp [d, h.2])
      measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Icc.symm).union
      (hg.continuousOn.integrableOn_Icc.congr_fun (fun _ h => by simp [d, h.1.not_gt])
        measurableSet_Icc)
  have si : IntegrableOn sf (Icc 0 1) := mk (fun p => p.1 ^ 2 + p.2 ^ 2) (by fun_prop)
  have ii {j : ℕ} (hj : j < 2 ^ m) {g1 g2 : ℝ → ℝ} (hg : IntegrableOn g2 (Icc 0 1))
      (e : ∀ u ∈ Ioo ((j : ℝ) / M) ((j + 1) / M), g1 u = g2 u) :
      IntervalIntegrable g1 volume (j / M) ((j + 1) / M) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by gcongr; linarith)).mpr
      ((hg.mono_set fun _ u => ⟨(div_nonneg (Nat.cast_nonneg j) hM.le).trans u.1.le, u.2.le.trans
        ((div_le_one hM).mpr (by dsimp only [M]; exact_mod_cast Nat.succ_le_of_lt hj))⟩).congr_fun
        (fun u hu => (e u hu).symm) measurableSet_Ioo)
  refine (s2_dyadicPL_energy_le m hfc
    (fun j _ => ⟨fun _ u => (hd (hne j u)).1.differentiableAt.differentiableWithinAt,
      fun _ u => (hd (hne j u)).2.differentiableAt.differentiableWithinAt⟩)
    (si.congr_fun_ae (ae_restrict_of_ae ae.symm)) fun j hj =>
      ⟨ii hj (mk Prod.fst c1) fun _ u => (hd (hne j u)).1.deriv,
       ii hj (mk Prod.snd c2) fun _ u => (hd (hne j u)).2.deriv⟩).trans ?_
  rw [integral_congr_ae (ae_restrict_of_ae ae), s5a_u hτ0.le tl si]
  refine add_le_add ?_ ?_
  · rw [integral_Icc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo fun _ h =>
      show sf _ = ((γ 0).1 / τ) ^ 2 by simp [sf, d, h.2], setIntegral_const,
      volume_real_Ioo_of_le hτ0.le, sub_zero, smul_eq_mul,
      show τ * ((γ 0).1 / τ) ^ 2 = (γ 0).1 ^ 2 / τ by field_simp,
      div_le_div_iff₀ hτ0 (by positivity)]
    have : (γ 0).1 ^ 2 ≤ 1 / 2 := by nlinarith [abs_le.mp hx0]
    nlinarith
  · let q (u : ℝ) := deriv (fun s => (γ s).1) u ^ 2 + deriv (fun s => (γ s).2) u ^ 2
    rw [← integral_Icc_eq_integral_Ioc, show ∫ s in Icc τ 1, sf s =
      sc * (sc * ∫ s in Icc τ 1, q (sc * (s - τ))) by
        simp_rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Icc fun s hs =>
          by simp only [sf, d, if_neg hs.1.not_gt, hdf1, hdf2, q]; ring,
      s5a_p (φ := q) ((hcd1.pow 2).add (hcd2.pow 2))
        (fun u => by dsimp only [q]; rw [(hcdp u).1, (hcdp u).2]) hτ1 cs hsc_eq, hsc_eq]
    exact le_of_eq (by ring)
private theorem s5_loop_fker (both : Bool) {N : ℕ} {sgn τ sc K ρ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : 0 < 1 - τ) (hsc : 0 < sc) (hsc_eq : sc = (N : ℝ) / (1 - τ))
    (hρ : 0 < ρ) {γin γout : ℝ → ℝ × ℝ} (hγin : ContDiff ℝ 1 γin) (hγout : ContDiff ℝ 1 γout)
    (hper : ∀ u, γin (u + 1) = γin u ∧ γout (u + 1) = γout u)
    (hsep : ∀ u v, 6 * ρ ≤ euclidDist (γin u) (γout v) ∧ euclidDist (γin u) (γout v) ≤ 1 / 2)
    (hker : K ≤ ∫ u in Icc 0 1, ∫ v in Icc 0 1, sgn * ((-log (euclidDist (γin u) (γout v))) *
        (deriv (fun s => (γin s).1) u * deriv (fun s => (γout s).1) v +
         if both then deriv (fun s => (γin s).2) u * deriv (fun s => (γout s).2) v else 0))) :
    let Fk : ℝ → ℝ → ℝ := fun s t =>
      sgn * ((-log (euclidDist (γin (sc * (s - τ))) (γout (sc * (t - τ))))) *
        ((sc * deriv (fun u => (γin u).1) (sc * (s - τ))) *
           (sc * deriv (fun u => (γout u).1) (sc * (t - τ))) +
         if both then (sc * deriv (fun u => (γin u).2) (sc * (s - τ))) *
           (sc * deriv (fun u => (γout u).2) (sc * (t - τ))) else 0))
    K * (N : ℝ) ^ 2 ≤ ∫ s in Icc τ 1, ∫ t in Icc τ 1, Fk s t ∧
    ContinuousOn (fun p : ℝ × ℝ => Fk p.1 p.2) (Icc τ 1 ×ˢ Icc τ 1) := by
  intro Fk
  have dp (g : ℝ → ℝ) (hg : ∀ s, g (s + 1) = g s) (u : ℝ) : deriv g (u + 1) = deriv g u := by
    rw [← deriv_comp_add_const g 1 u, funext hg]
  let Gk (u v : ℝ) := sgn * ((-log (euclidDist (γin u) (γout v))) *
    (deriv (fun s => (γin s).1) u * deriv (fun s => (γout s).1) v +
     if both then deriv (fun s => (γin s).2) u * deriv (fun s => (γout s).2) v else 0))
  have dc : Continuous fun p : ℝ × ℝ => euclidDist (γin p.1) (γout p.2) := by
    have := hγin.continuous; have := hγout.continuous; unfold euclidDist; fun_prop
  have Gc : Continuous fun p : ℝ × ℝ => Gk p.1 p.2 := by
    have := (contDiff_fst.comp hγin).continuous_deriv le_rfl
    have := (contDiff_snd.comp hγin).continuous_deriv le_rfl
    have := (contDiff_fst.comp hγout).continuous_deriv le_rfl
    have := (contDiff_snd.comp hγout).continuous_deriv le_rfl
    refine continuous_const.mul ((dc.log fun p =>
      (lt_of_lt_of_le (by positivity) (hsep p.1 p.2).1).ne').neg.mul ?_)
    cases both
    · simp only [Bool.false_eq_true, ↓reduceIte]; fun_prop
    · simp only [↓reduceIte]; fun_prop
  have Fe (s t) : Fk s t = sc * (sc * Gk (sc * (s - τ)) (sc * (t - τ))) := by
    dsimp only [Fk, Gk]; cases both <;> simp <;> ring
  refine ⟨?_, (show Continuous fun p : ℝ × ℝ => Fk p.1 p.2 by simp_rw [Fe]; fun_prop).continuousOn⟩
  rw [setIntegral_congr_fun measurableSet_Icc fun s _ => show ∫ t in Icc τ 1, Fk s t =
      N * (sc * ∫ v in Icc 0 1, Gk (sc * (s - τ)) v) by
        simp_rw [Fe s]; rw [integral_const_mul, integral_const_mul,
          s5a_p (φ := fun v => Gk (sc * (s - τ)) v) (Gc.comp (continuous_const.prodMk
            continuous_id)) (fun v => by dsimp only [Gk]; rw [(hper v).2, dp _ (by simp [hper]) v,
            dp _ (by simp [hper]) v]) hτ1 hsc hsc_eq]; ring,
    integral_const_mul, integral_const_mul, s5a_p (φ := fun u => ∫ v in Icc 0 1, Gk u v)
      (continuous_iff_continuousAt.mpr fun u => (s5a_c (a := u - 1) (b := u + 1) zero_le_one
        Gc.continuousOn).continuousAt (Icc_mem_nhds (by linarith) (by linarith)))
      (fun u => setIntegral_congr_fun measurableSet_Icc fun _ _ => by
        dsimp only [Gk]; rw [(hper u).1, dp _ (by simp [hper]) u, dp _ (by simp [hper]) u])
      hτ1 hsc hsc_eq, ← mul_assoc, ← sq, mul_comm ((N : ℝ) ^ 2)]; gcongr
private theorem s5_dyadicPL_fine_inc {m n : ℕ} (hnm : m ≤ n) {f : ℝ → ℝ × ℝ} (hf0 : f 0 = (0, 0))
    {j : ℕ} (hj : j < 2 ^ n) :
    let a : ℕ := j / 2 ^ (n - m)
    a < 2 ^ m ∧ (s2_dyadicPL m f ((j + 1 : ℝ) / 2 ^ n)).1 - (s2_dyadicPL m f ((j : ℝ) / 2 ^ n)).1 =
      ((2 : ℝ) ^ m / 2 ^ n) * ((f ((a + 1 : ℝ) / 2 ^ m)).1 - (f ((a : ℝ) / 2 ^ m)).1) ∧
    (s2_dyadicPL m f ((j + 1 : ℝ) / 2 ^ n)).2 - (s2_dyadicPL m f ((j : ℝ) / 2 ^ n)).2 =
      ((2 : ℝ) ^ m / 2 ^ n) * ((f ((a + 1 : ℝ) / 2 ^ m)).2 - (f ((a : ℝ) / 2 ^ m)).2) := by
  set q := 2 ^ (n - m); set a := j / q; have hq : 0 < q := by positivity
  have mp : 2 ^ m * q = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hnm]
  have am : a < 2 ^ m := Nat.div_lt_of_lt_mul (by rwa [mul_comm, mp])
  have m2 : (0 : ℝ) < 2 ^ m := by positivity
  have n2 : (0 : ℝ) < 2 ^ n := by positivity
  have e2 : (2 : ℝ) ^ n = (2 : ℝ) ^ m * q := by exact_mod_cast mp.symm
  have lo : (a : ℝ) / 2 ^ m ≤ (j : ℝ) / 2 ^ n := by
    rw [div_le_div_iff₀ m2 n2, e2]
    nlinarith [show (a : ℝ) * q ≤ j by exact_mod_cast Nat.div_mul_le_self j q]
  have hhi : ((j : ℝ) + 1) / 2 ^ n ≤ ((a : ℝ) + 1) / 2 ^ m := by
    rw [div_le_div_iff₀ n2 m2, e2]
    have : j + 1 ≤ (a + 1) * q := mul_comm q (a + 1) ▸ Nat.lt_mul_div_succ j hq
    nlinarith [show (j : ℝ) + 1 ≤ ((a : ℝ) + 1) * q by exact_mod_cast this]
  have hi := s2_dyadicPL_inc m a am f hf0 lo (div_le_div_of_nonneg_right (by linarith) n2.le) hhi
  rw [show (2 : ℝ) ^ m * ((j + 1 : ℝ) / 2 ^ n - (j : ℝ) / 2 ^ n) =
    (2 : ℝ) ^ m / 2 ^ n by ring] at hi; exact ⟨am, hi⟩
private theorem s5_dyadicPL_fine_energy {m n : ℕ} (hnm : m ≤ n) {f : ℝ → ℝ × ℝ} (hf0 : f 0 = (0, 0))
    (sel : ℝ × ℝ → ℝ) (hsel : sel = Prod.fst ∨ sel = Prod.snd) : (2 : ℝ) ^ n * ∑ j ∈ Finset.range (2
    ^ n), (sel (s2_dyadicPL m f ((j + 1 : ℝ) / 2 ^ n)) - sel (s2_dyadicPL m f ((j : ℝ) / 2 ^ n))) ^
    2 = (2 : ℝ) ^ m * ∑ a ∈ Finset.range (2 ^ m), (sel (f ((a + 1 : ℝ) / 2 ^ m)) - sel (f ((a : ℝ) /
    2 ^ m))) ^ 2 := by
  set q := 2 ^ (n - m); have hq : 0 < q := by positivity
  have hmp : 2 ^ m * q = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hnm]
  let F (j : ℕ) := (sel (s2_dyadicPL m f ((j + 1 : ℝ) / 2 ^ n)) -
    sel (s2_dyadicPL m f ((j : ℝ) / 2 ^ n))) ^ 2
  have sp (K : ℕ) : ∑ j ∈ Finset.range (K * q), F j =
      ∑ a ∈ Finset.range K, ∑ r ∈ Finset.range q, F (a * q + r) := by
    induction K with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
  change (2 : ℝ) ^ n * ∑ j ∈ Finset.range (2 ^ n), F j = _
  rw [← hmp, sp, mul_sum, mul_sum]; refine sum_congr rfl fun a ha => ?_
  rw [sum_congr rfl fun r hr => show F (a * q + r) = ((2 : ℝ) ^ m / 2 ^ n) ^ 2 *
      (sel (f ((a + 1 : ℝ) / 2 ^ m)) - sel (f ((a : ℝ) / 2 ^ m))) ^ 2 by
    have hr' := mem_range.mp hr; have lt : a * q + r < 2 ^ n := (Nat.add_lt_add_left hr' _).trans_le
      ((add_one_mul a q).symm.trans_le (hmp ▸ Nat.mul_le_mul_right q (mem_range.mp ha)))
    have hi := (s5_dyadicPL_fine_inc hnm hf0 lt).2
    rw [show (a * q + r) / q = a by rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt hr',
      add_zero]] at hi
    rcases hsel with rfl | rfl <;> simp only [F, hi, mul_pow], sum_const, card_range,
    nsmul_eq_mul, show (2 : ℝ) ^ n = (2 : ℝ) ^ m * q by exact_mod_cast hmp.symm]
  have : (0 : ℝ) < 2 ^ m := by positivity
  have : (0 : ℝ) < q := by positivity
  field_simp
private theorem s5_sq_strip_lb {n K0 : ℕ} (hK0 : K0 ≤ 2 ^ n) {Clog bK sc L N epsd blo : ℝ} (hC1 : 1
    ≤ Clog) (hbK : 0 ≤ bK) (hsc : 0 < sc) (hL : 0 < L) (hepsd : epsd = 1 / (8 * Clog * (sc * L +
    1))) (hsum_hi : ∑ _j ∈ Finset.Ico K0 (2 ^ n), (sc * L / 2 ^ n) = L * N) (hsum_lo : ∑ _j ∈
    Finset.range K0, blo = 1) {K1 K0f : ℕ → ℕ → ℝ} {u v d1 d2 : ℕ → ℝ} (hKoff : ∀ j, j < 2 ^ n → ∀
    k, k < 2 ^ n → (K0 ≤ j ∨ K0 ≤ k) → |K1 j k| ≤ Clog) (hKsq : ∀ j ∈ Finset.Ico K0 (2 ^ n), ∀ k ∈
    Finset.Ico K0 (2 ^ n), |K1 j k - K0f j k| ≤ bK ∧ |K0f j k| ≤ Clog) (hhi : ∀ j ∈ Finset.Ico K0 (2
    ^ n), |u j| ≤ sc * L / 2 ^ n ∧ |v j| ≤ sc * L / 2 ^ n ∧ |u j - d1 j / 2 ^ n| ≤ epsd / 2 ^ n ∧ |v
    j - d2 j / 2 ^ n| ≤ epsd / 2 ^ n) (hlo : ∀ j, j < K0 → |u j| ≤ blo ∧ |v j| ≤ blo) : |(∑ j ∈
    Finset.Ico K0 (2 ^ n), ∑ k ∈ Finset.Ico K0 (2 ^ n), K1 j k * u j * v k) - ((1 : ℝ) / 2 ^ n) ^ 2
    * ∑ j ∈ Finset.Ico K0 (2 ^ n), ∑ k ∈ Finset.Ico K0 (2 ^ n), K0f j k * (d1 j * d2 k)| ≤ bK * L ^
    2 * N ^ 2 + 1 / 2 ∧ |(∑ j ∈ Finset.range (2 ^ n), ∑ k ∈ Finset.range (2 ^ n), K1 j k * u j * v
    k) - (∑ j ∈ Finset.range K0, ∑ k ∈ Finset.range K0, K1 j k * u j * v k) - (∑ j ∈ Finset.Ico K0
    (2 ^ n), ∑ k ∈ Finset.Ico K0 (2 ^ n), K1 j k * u j * v k)| ≤ 2 * Clog * L * N := by
  let M : ℝ := 2 ^ n; have c0 : 0 < Clog := by linarith
  have hM : 0 < M := by positivity
  let Ih := Finset.Ico K0 (2 ^ n); let Il := Finset.range K0
  have bl {A B : Finset ℕ} {q : ℕ → ℕ → ℝ} {c a b : ℝ}
      (hq : ∀ j ∈ A, ∀ k ∈ B, |q j k| ≤ c * a * b) :
      |∑ j ∈ A, ∑ k ∈ B, q j k| ≤ c * (∑ _ ∈ A, a) * ∑ _ ∈ B, b :=
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun k hk => hq j hj k hk))).trans_eq (by simp [sum_const]; ring)
  have mb {c a b x y z : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ c) (hy : |y| ≤ a) (hz : |z| ≤ b) :
      |x * y * z| ≤ c * a * b := by
    rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) hc) hz
      (abs_nonneg _) (mul_nonneg hc ((abs_nonneg _).trans hy))
  refine ⟨?_, ?_⟩
  · let md := ∑ j ∈ Ih, ∑ k ∈ Ih, K0f j k * u j * v k
    have h1 : |(∑ j ∈ Ih, ∑ k ∈ Ih, K1 j k * u j * v k) - md| ≤ bK * L ^ 2 * N ^ 2 := by
      simp only [md, ← sum_sub_distrib]
      exact (bl fun j hj k hk => by
        rw [show K1 j k * u j * v k - K0f j k * u j * v k = (K1 j k - K0f j k) * u j * v k by ring]
        exact mb hbK (hKsq j hj k hk).1 (hhi j hj).1 (hhi k hk).2.1).trans_eq
          (by rw [hsum_hi]; ring)
    refine (abs_sub_le _ md _).trans (add_le_add h1 ?_); have e0 : 0 < epsd := hepsd ▸ by positivity
    rw [show (1 / M) ^ 2 * ∑ j ∈ Ih, ∑ k ∈ Ih, K0f j k * (d1 j * d2 k) = ∑ j ∈ Ih, ∑ k ∈ Ih,
      K0f j k * (d1 j / M) * (d2 k / M) by
        simp_rw [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring]
    simp only [md, ← sum_sub_distrib]; set w := Clog * (epsd * (2 * sc * L + epsd))
    refine ((bl (c := w) (a := 1 / M) (b := 1 / M) fun j hj k hk => ?_).trans (?_ : _ ≤ w)).trans ?_
    · obtain ⟨u1, _, u2, _⟩ := hhi j hj; obtain ⟨_, v1, _, v2⟩ := hhi k hk
      have hd : |d1 j / M| ≤ (sc * L + epsd) / M := abs_le.mpr
        ⟨by linarith [(abs_le.mp u1).1, (abs_le.mp u2).2, add_div (sc * L) epsd M],
         by linarith [(abs_le.mp u1).2, (abs_le.mp u2).1, add_div (sc * L) epsd M]⟩
      rw [show K0f j k * u j * v k - K0f j k * (d1 j / M) * (d2 k / M) =
        K0f j k * ((u j - d1 j / M) * v k + (d1 j / M) * (v k - d2 k / M)) by ring, abs_mul]
      refine (mul_le_mul (hKsq j hj k hk).2 ((abs_add_le _ _).trans
        (?_ : _ ≤ epsd * (2 * sc * L + epsd) * (1 / M) * (1 / M)))
        (abs_nonneg _) c0.le).trans_eq (by dsimp only [w]; ring)
      rw [abs_mul, abs_mul]; exact (show _ ≤ epsd / M * (sc * L / M) +
        (sc * L + epsd) / M * (epsd / M) by gcongr).trans_eq (by ring)
    · have hc : (Ih.card : ℝ) * (1 / M) ≤ 1 := (mul_one_div _ _).trans_le ((div_le_one hM).mpr
        (by simpa [Ih, M] using (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le (2 ^ n) K0)))
      simp only [sum_const, nsmul_eq_mul, ← mul_assoc]
      nlinarith [show 0 ≤ w by positivity, pow_le_pow_left₀ (by positivity) hc 2]
    · have : epsd ≤ 1 := hepsd ▸ (div_le_one (by positivity)).mpr (by nlinarith [mul_pos hsc hL])
      rw [show w = (2 * sc * L + epsd) / (8 * (sc * L + 1)) by
        dsimp only [w]; nth_rw 1 [hepsd]; field_simp,
        div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [mul_pos hsc hL]
  · let f (j k) := K1 j k * u j * v k; have sp (g : ℕ → ℝ) := (sum_range_add_sum_Ico g hK0).symm
    have e : (∑ j ∈ Finset.range (2 ^ n), ∑ k ∈ Finset.range (2 ^ n), f j k) -
        (∑ j ∈ Il, ∑ k ∈ Il, f j k) - (∑ j ∈ Ih, ∑ k ∈ Ih, f j k) =
        (∑ j ∈ Il, ∑ k ∈ Ih, f j k) + ∑ j ∈ Ih, ∑ k ∈ Il, f j k := by
      rw [sp]; simp_rw [sp, sum_add_distrib]; ring
    have s1 := bl (A := Il) (B := Ih) (q := f) fun j hj k hk =>
      let j' := mem_range.mp hj; let k' := mem_Ico.mp hk
      mb c0.le (hKoff j (j'.trans_le hK0) k k'.2 (.inr k'.1)) (hlo j j').1 (hhi k hk).2.1
    have s2 := bl (A := Ih) (B := Il) (q := f) fun j hj k hk =>
      let j' := mem_Ico.mp hj; let k' := mem_range.mp hk
      mb c0.le (hKoff j j'.2 k (k'.trans_le hK0) (.inl j'.1)) (hhi j hj).1 (hlo k k').2
    rw [hsum_lo, hsum_hi] at s1 s2; change |_ - _ - _| ≤ _; rw [e]
    linarith [abs_add_le (∑ j ∈ Il, ∑ k ∈ Ih, f j k) (∑ j ∈ Ih, ∑ k ∈ Il, f j k)]
private theorem s5_bridge_pl_one {m0 m : ℕ} {τ sc L δ : ℝ} (hm0 : 1 ≤ m0) (hmm0 : m0 ≤ m) (hτ0 : 0 <
    τ) (hτ1 : 0 < 1 - τ) (hsc : 0 < sc) (hL : 0 < L) (hδ : 0 < δ) (hNτ : ((2 ^ (m - m0) : ℕ) : ℝ) /
    2 ^ m = τ) (hm_pl : 4 * sc * L * ((1 : ℝ) / 2 ^ m) ≤ δ / 2) {γ g : ℝ → ℝ × ℝ} (hγ : Continuous
    γ) (hy0 : (γ 0).2 = 0) (hg : ∀ s, g s = if s ≤ τ then ((s / τ) * (γ 0).1, 0) else γ (sc * (s -
    τ))) (hlip : ∀ s t, τ ≤ s → s ≤ t → |(g t).1 - (g s).1| ≤ sc * L * (t - s) ∧ |(g t).2 - (g s).2|
    ≤ sc * L * (t - s)) : ContinuousOn g (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) τ, s2_dyadicPL m g s = g s)
    ∧ (∀ s ∈ Icc (0 : ℝ) 1, euclidDist (s2_dyadicPL m g s) (g s) ≤ δ / 2) := by
  let M : ℝ := 2 ^ m; have hM : 0 < M := by positivity
  have g0 : g 0 = (0, 0) := by simp [hg, hτ0.le]
  have gc : ContinuousOn g (Icc 0 1) := by
    refine (ContinuousOn.if (fun s hs => ?_) (by fun_prop)
      (hγ.comp_continuousOn (by fun_prop))).congr fun s _ => hg s
    have h2 : s ∈ frontier (Iic τ) := hs.2; obtain rfl : s = τ := by simpa [frontier_Iic] using h2
    simp [hτ0.ne', Prod.ext_iff, hy0]
  have cl {K : ℕ} (hK : 1 ≤ K) {s} (h0 : 0 ≤ s) (h1 : s ≤ K / M) :
      let a := min (K - 1) ⌊s * M⌋₊; a < K ∧ (a : ℝ) / M ≤ s ∧ s ≤ (a + 1) / M := by
    refine ⟨(min_le_left _ _).trans_lt (by omega), (div_le_iff₀ hM).mpr
      ((Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))), ?_⟩
    rcases le_or_gt ⌊s * M⌋₊ (K - 1) with h | h
    · rw [min_eq_right h, le_div_iff₀ hM]; exact (Nat.lt_floor_add_one _).le
    · rwa [min_eq_left h.le, show ((K - 1 : ℕ) : ℝ) + 1 = K by exact_mod_cast Nat.sub_add_cancel hK]
  have lo : ∀ s ∈ Icc 0 τ, s2_dyadicPL m g s = g s := fun s hs => by
    obtain ⟨ha, sa, sb⟩ := cl (Nat.one_le_pow _ 2 (by norm_num)) hs.1 (hNτ.symm ▸ hs.2)
    set a := min (2 ^ (m - m0) - 1) ⌊s * M⌋₊
    have am : a < 2 ^ m := ha.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
    have hi := s2_dyadicPL_inc m a am g g0 le_rfl sa sb
    rw [s2_dyadicPL_node m a am.le g g0, (hg _).trans (if_pos (sa.trans hs.2)),
      (hg _).trans (if_pos (hNτ ▸ by gcongr; exact_mod_cast ha))] at hi
    rw [(hg s).trans (if_pos hs.2), Prod.ext_iff]; dsimp only at hi ⊢
    have : M * (s - a / M) * ((a + 1) / M / τ * (γ 0).1 - a / M / τ * (γ 0).1) =
        (s - a / M) / τ * (γ 0).1 := by field_simp; ring
    refine ⟨?_, by linarith [hi.2]⟩
    rw [this] at hi; field_simp at hi ⊢; exact mul_right_cancel₀ hM.ne' (by linarith [hi.1])
  refine ⟨gc, lo, fun s hs => ?_⟩
  by_cases st : s ≤ τ
  · rw [lo s ⟨hs.1, st⟩, show euclidDist (g s) (g s) = 0 by simp [euclidDist]]; positivity
  · obtain ⟨am, sa, sb⟩ := cl (Nat.one_le_pow m 2 (by norm_num)) hs.1
      (by simpa [M, hM.ne'] using hs.2)
    set a := min (2 ^ m - 1) ⌊s * M⌋₊; have ag : 2 ^ (m - m0) ≤ a := le_min
      (Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.sub_lt_self hm0 hmm0)))
      (Nat.le_floor ((div_eq_iff hM.ne').mp hNτ ▸ by have := le_of_not_ge st; gcongr))
    have ta : τ ≤ a / M := hNτ ▸ div_le_div_of_nonneg_right (by exact_mod_cast ag) hM.le
    have hi := s2_dyadicPL_inc m a am g g0 le_rfl sa sb; rw [s2_dyadicPL_node m a am.le g g0] at hi
    have l1 := hlip _ s ta sa; have l2 := hlip _ ((a + 1) / M) ta (sa.trans sb)
    have st : ((a : ℝ) + 1) / M - a / M = 1 / M := by ring
    rw [st] at l2; have ds : s - a / M ≤ 1 / M := by linarith [show s ≤ ((a : ℝ) + 1) / M from sb]
    have hw : M * (s - a / M) ≤ 1 := (mul_le_mul_of_nonneg_left ds hM.le).trans_eq (by field_simp)
    have cp {p q r d : ℝ} (e : p - r = M * (s - a / M) * d) (hd : |d| ≤ sc * L * (1 / M))
        (hq : |q - r| ≤ sc * L * (s - a / M)) : |p - q| ≤ 2 * sc * L * (1 / M) := by
      have : |p - r| ≤ 1 * (sc * L * (1 / M)) := by
        rw [e, abs_mul, abs_of_nonneg (mul_nonneg hM.le (sub_nonneg.mpr sa))]
        exact mul_le_mul hw hd (abs_nonneg _) zero_le_one
      linarith [hq.trans (mul_le_mul_of_nonneg_left ds (by positivity)),
        abs_sub_le p r q, abs_sub_comm q r]
    exact (s5_euclidDist_le_add _ _).trans (by linarith [cp hi.1 l2.1 l1.1, cp hi.2 l2.2 l1.2])
private theorem s5_loop_log_bounds {ρ δ Clog : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hδ_ρ : δ ≤ ρ / 4)
    (hClog : Clog = max 1 (-log ρ)) {w w' gm g'm g g' : ℝ × ℝ} (hw : euclidDist w (0, 0) ≤ δ) (hw' :
    euclidDist w' (0, 0) ≤ δ) : (3 * (3 * ρ / 4) ≤ euclidDist gm g'm → |logPlusInv (w.1 + gm.1, w.2
    + gm.2) (w'.1 + g'm.1, w'.2 + g'm.2)| ≤ Clog) ∧ (euclidDist gm g ≤ δ / 2 → euclidDist g'm g' ≤ δ
    / 2 → 6 * ρ ≤ euclidDist g g' → euclidDist g g' ≤ 1 / 2 → |logPlusInv (w.1 + gm.1, w.2 + gm.2)
    (w'.1 + g'm.1, w'.2 + g'm.2) - (-log (euclidDist g g'))| ≤ δ / ρ ∧ |-log (euclidDist g g')| ≤
    Clog) := by
  have c2 : -log ρ ≤ Clog := hClog ▸ le_max_right _ _; have sh := abs_le.mp (s5a_s gm g'm w w')
  set D := euclidDist (w.1 + gm.1, w.2 + gm.2) (w'.1 + g'm.1, w'.2 + g'm.2)
  refine ⟨fun _ => (abs_of_nonneg (le_max_left _ _)).trans_le
    (max_le (hClog ▸ zero_le_one.trans (le_max_left _ _))
      ((neg_le_neg (log_le_log hρ (by linarith))).trans c2)), fun _ _ _ _ => ?_⟩
  have t1 := (s5_euclidDist_triangle gm g g'm).trans
    (add_le_add_right (s5_euclidDist_triangle g g' g'm) _)
  have t2 := (s5_euclidDist_triangle g gm g').trans
    (add_le_add_right (s5_euclidDist_triangle gm g'm g') _)
  rw [s5_euclidDist_symm g' g'm] at t1; rw [s5_euclidDist_symm g gm] at t2
  have hl {x y : ℝ} (hx : 3 * ρ ≤ x) (xy : x ≤ y) (hd : y - x ≤ 3 * δ) :
      |log x - log y| ≤ δ / ρ := by
    have xp : 0 < x := by linarith
    have yp : 0 < y := xp.trans_le xy
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (log_le_log xp xy)), ← log_div yp.ne' xp.ne']
    exact ((log_le_sub_one_of_pos (div_pos yp xp)).trans_eq (div_sub_one xp.ne')).trans
      ((div_le_div₀ (by positivity) hd (by positivity) hx).trans_eq (by field_simp))
  refine ⟨?_, (abs_of_nonneg (neg_nonneg.mpr (log_nonpos (by linarith) (by linarith)))).trans_le
    ((neg_le_neg (log_le_log hρ (by linarith))).trans c2)⟩
  rw [show logPlusInv (w.1 + gm.1, w.2 + gm.2) (w'.1 + g'm.1, w'.2 + g'm.2) = -log D from
    max_eq_right (neg_nonneg.mpr (log_nonpos (by linarith) (by linarith))), neg_sub_neg]
  exact (le_total (euclidDist g g') D).elim (fun h => hl (by linarith) h (by linarith))
    fun h => (abs_sub_comm _ _).trans_le (hl (by linarith) h (by linarith))
end

section
open MeasureTheory Filter Set Real
open Finset (range mem_range sum_congr sum_le_sum sum_const sum_eq_zero card_range mul_sum
  sum_add_distrib sum_range_add_sum_Ico sum_eq_single)
open ENNReal (ofReal ofReal_le_ofReal ofReal_lt_ofReal_iff ofReal_mul ofReal_pos ofReal_ne_top
  ofReal_div_of_pos ofReal_toReal ofReal_ofNat ofReal_coe_nnreal toReal_pos mul_top)

private theorem s5b_1 {n j : ℕ} (h : j ≤ 2 ^ n) : (j : ℝ) / 2 ^ n ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast h)⟩

private theorem s5b_l {n a b : ℕ} (h : a ≤ b) : (a : ℝ) / 2 ^ n ≤ b / 2 ^ n :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

private theorem s5b_m {a b c : ℝ} (h : b ≤ c) (p : 0 ≤ a) : a * b ≤ a * c :=
  mul_le_mul_of_nonneg_left h p

private theorem s5b_n {a b c : ℝ} (h : a ≤ b) (p : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h p

private theorem s5b_o {a b c : ℝ} (h : a ≤ b) (p : 0 ≤ c) : a / c ≤ b / c :=
  div_le_div_of_nonneg_right h p

private theorem s5b_2 (k : ℕ) {ε : ℝ} (h : 0 < ε) : ∃ m, k ≤ m ∧ (1 : ℝ) / 2 ^ m < ε := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one h (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max k m, le_max_left _ _, lt_of_le_of_lt ?_ hm⟩
  simpa [one_div] using pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    (le_max_right k m)

private theorem s5b_3 {a b : ℕ} (h : a ≤ b) :
    ((2 ^ (b - a) : ℕ) : ℝ) / 2 ^ b = (1 : ℝ) / 2 ^ a := by
  rw [Nat.cast_pow, Nat.cast_ofNat, div_eq_div_iff (by positivity) (by positivity), one_mul,
    ← pow_add, Nat.sub_add_cancel h]

private theorem s5b_4 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f 1) :
    Continuous (deriv f) ∧ (∀ u, deriv f (u + 1) = deriv f u) ∧ ∃ B > 0, ∀ u, |deriv f u| ≤ B := by
  have hc : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hd : Function.Periodic (deriv f) 1 := fun u => by
    have h := deriv_comp_add_const f 1 u; rw [show (fun s => f (s + 1)) = f from funext hp] at h
    exact h.symm
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hc.continuousOn
  refine ⟨hc, hd, max 1 B, by positivity, fun u => (le_max_right 1 B).trans' ?_⟩
  have e := hd.int_mul ⌊u⌋ (u - ⌊u⌋); rw [mul_one, sub_add_cancel] at e; rw [e]
  exact Real.norm_eq_abs _ ▸ hB (u - ⌊u⌋) ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩

private theorem s5b_5 {q : ℕ} {τ c L : ℝ} (hc : 0 < c) {γ g : ℝ → ℝ × ℝ} {p : ℝ × ℝ → ℝ}
    (g5 : g 0 = (0, 0)) (s6 : p = Prod.fst ∨ p = Prod.snd)
    (hp : ContDiff ℝ 1 (fun u => p (γ u))) (h3 : ∀ s ≥ τ, g s = γ (c * (s - τ)))
    (hb : ∀ s, |deriv (fun u => p (γ u)) s| ≤ L) :
    let d := fun s => c * deriv (fun u => p (γ u)) (c * (s - τ))
    (∀ s > τ, HasDerivAt (fun u => p (g u)) (d s) s) ∧
    (∀ a b, τ ≤ a → a ≤ b → |p (g b) - p (g a)| ≤ c * L * (b - a)) ∧
    ∀ e > 0, ∃ r > 0, ∀ {m n : ℕ}, q ≤ m → m ≤ n → ((2 ^ (m - q) : ℕ) : ℝ) / 2 ^ m = τ →
      ((2 ^ (n - q) : ℕ) : ℝ) / 2 ^ n = τ → (1 : ℝ) / 2 ^ m < r →
      ∀ j : ℕ, j ∈ Finset.Ico (2 ^ (n - q)) (2 ^ n) →
        let u := p (s2_dyadicPL m g (((j : ℝ) + 1) / 2 ^ n)) - p (s2_dyadicPL m g (j / 2 ^ n))
        |u| ≤ c * L / 2 ^ n ∧ |u - d (j / 2 ^ n) / 2 ^ n| ≤ e / 2 ^ n := by
  intro d
  have ca : Continuous fun u => c * (u - τ) := by fun_prop
  have d5 (s) : HasDerivAt (fun u => p (γ (c * (u - τ)))) (d s) s := by
    have h := (hp.differentiable one_ne_zero _).hasDerivAt.comp s
      (by simpa using ((hasDerivAt_id s).sub_const τ).const_mul c)
    rwa [mul_comm] at h
  have hm : ∀ a b, τ ≤ a → a < b → ∃ z ∈ Ioo a b, p (g b) - p (g a) = d z * (b - a) :=
    fun a b ha h => by
      obtain ⟨z, hz, hq⟩ := exists_hasDerivAt_eq_slope (fun u => p (γ (c * (u - τ)))) d h
        (hp.continuous.comp ca).continuousOn fun u _ => d5 u
      rw [← h3 b (ha.trans h.le), ← h3 a ha] at hq
      exact ⟨z, hz, ((eq_div_iff (sub_pos.mpr h).ne').mp hq).symm⟩
  have db (s) : |d s| ≤ c * L := by
    rw [abs_mul, abs_of_pos hc]; exact s5b_m (hb _) hc.le
  refine ⟨fun s hs => (d5 s).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hs)
    fun u (hu : τ < u) => congrArg p (h3 u hu.le)), fun a b ha h => ?_, fun e he => ?_⟩
  · rcases eq_or_lt_of_le h with rfl | hl
    · simp
    · obtain ⟨z, _, hq⟩ := hm a b ha hl; rw [hq, abs_mul, abs_of_pos (sub_pos.mpr hl)]
      exact s5b_n (db z) (by linarith)
  · obtain ⟨r, hr, cl⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_Icc (a := τ)
      (b := 1)).uniformContinuousOn_of_continuous
      (show Continuous d from continuous_const.mul
        ((hp.continuous_deriv le_rfl).comp ca)).continuousOn) e he
    refine ⟨r, hr, fun {m n} mm nm tM tN mr j hj => ?_⟩
    have n2 : (0 : ℝ) < 2 ^ n := by positivity
    have pm : (0 : ℝ) < 2 ^ m := by positivity
    obtain ⟨j1, j2⟩ := Finset.mem_Ico.mp hj; obtain ⟨hf, f1, f2⟩ := s5_dyadicPL_fine_inc nm g5 j2
    set a := j / 2 ^ (n - m); have hl : j < (a + 1) * 2 ^ (n - m) := by
      rw [add_mul, one_mul, mul_comm a]
      exact (Nat.div_add_mod j _).symm ▸ Nat.add_lt_add_left (Nat.mod_lt j (by positivity)) _
    have ge : 2 ^ (m - q) ≤ a := not_lt.mp fun h => j1.not_gt <| hl.trans_le <|
      (Nat.mul_le_mul_right _ h).trans ((Nat.pow_add 2 _ _).symm.le.trans
        (Nat.pow_le_pow_right two_pos (by omega)))
    have ha : τ ≤ (a : ℝ) / 2 ^ m := tM.symm.trans_le (s5b_l ge)
    obtain ⟨z, hz, hq⟩ := hm _ _ ha (div_lt_div_of_pos_right (lt_add_one _) pm)
    have pw : (2 : ℝ) ^ n = 2 ^ (n - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel nm]
    have lo : (a : ℝ) / 2 ^ m ≤ j / 2 ^ n := (div_le_div_iff₀ pm n2).mpr <| pw ▸ mul_assoc
      (a : ℝ) _ _ ▸ s5b_n (by exact_mod_cast Nat.div_mul_le_self j (2 ^ (n - m))) pm.le
    have hi : (j : ℝ) / 2 ^ n < ((a : ℝ) + 1) / 2 ^ m := (div_lt_div_iff₀ n2 pm).mpr <|
      pw ▸ mul_assoc ((a : ℝ) + 1) _ _ ▸ mul_lt_mul_of_pos_right (by exact_mod_cast hl) pm
    have hd : dist z (j / 2 ^ n) < r := Real.dist_eq z _ ▸ (abs_lt.mpr
      ⟨by linarith [hz.1, hz.2], by linarith [hz.1, hz.2]⟩).trans
        ((show ((a : ℝ) + 1) / 2 ^ m - a / 2 ^ m = 1 / 2 ^ m by ring).trans_lt mr)
    have eq : p (s2_dyadicPL m g (((j : ℝ) + 1) / 2 ^ n)) - p (s2_dyadicPL m g (j / 2 ^ n)) =
        d z / 2 ^ n := by
      have : (2 : ℝ) ^ m / 2 ^ n * (d z * (((a : ℝ) + 1) / 2 ^ m - a / 2 ^ m)) = d z / 2 ^ n := by
        field_simp [pm.ne', n2.ne']; ring
      rcases s6 with rfl | rfl <;> [exact (hq ▸ f1).trans this; exact (hq ▸ f2).trans this]
    have uc := cl z ⟨ha.trans hz.1.le, hz.2.le.trans ((div_le_one pm).mpr
      (by exact_mod_cast Nat.succ_le_of_lt hf))⟩ (j / 2 ^ n)
      ⟨tN.symm.trans_le (s5b_l j1), (s5b_1 j2.le).2⟩ hd
    rw [dist_eq] at uc
    dsimp only; rw [eq, ← sub_div, abs_div, abs_div, abs_of_pos n2]
    exact ⟨s5b_o (db z) n2.le, s5b_o uc.le n2.le⟩

private theorem s5b_6 {p : ℝ} {z : ENNReal} (hp : 0 < p)
    (hf : ∀ B, ∃ t ≥ B, ofReal (p / 2) * ofReal (exp t) ≤ z) : z = ⊤ :=
  ENNReal.eq_top_of_forall_nnreal_le fun M => le_of_lt <| by
    set B := max 1 ((M : ℝ) / (p / 2) + 1); obtain ⟨_, hx, hz⟩ := hf (log B)
    refine (?_ : (M : ENNReal) < ofReal (p / 2) * ofReal B).trans_le ((mul_le_mul_right
      (ofReal_le_ofReal ((exp_log (by positivity)).symm.trans_le (exp_le_exp.mpr hx))) _).trans hz)
    rw [← ofReal_mul (by positivity), ← ofReal_coe_nnreal]
    refine (ofReal_lt_ofReal_iff (by positivity)).mpr (lt_of_lt_of_le ?_
      (s5b_m (le_max_right _ _) (by positivity)))
    rw [mul_add, mul_div_cancel₀ _ (half_pos hp).ne']; linarith

private theorem s5b_7 (K : ℝ × ℝ → ℝ × ℝ → ℝ) (B B' : ℝ → CanonOmega → ℝ × ℝ)
    {w1 w2 : CanonOmega} (n : ℕ)
    (h : ∀ s ∈ Icc 0 1, s2_canonW s w1 = B s w2 ∧ s2_canonW' s w1 = B' s w2) :
    dyadicDoubleSum K s2_canonW s2_canonW' n w1 = dyadicDoubleSum K B B' n w2 ∧
    dyadicDoubleSumSecond K s2_canonW s2_canonW' n w1 = dyadicDoubleSumSecond K B B' n w2 := by
  have e (j : ℕ) (hj : j ≤ 2 ^ n) := h _ (s5b_1 hj)
  refine ⟨sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_,
    sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_⟩ <;>
  · have j' := mem_range.mp hj; have k' := mem_range.mp hk
    have a := (e (j + 1) j').1; have b := (e (k + 1) k').2; push_cast at a b
    rw [(e j j'.le).1, a, (e k k'.le).2, b]

private noncomputable def s5b_a (τ c : ℝ) (γ : ℝ → ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  if s ≤ τ then (s / τ * (γ 0).1, 0) else γ (c * (s - τ))

private theorem s5b_b {τ c : ℝ} (ht : 0 < τ) {γ : ℝ → ℝ × ℝ} (hy : (γ 0).2 = 0) {s : ℝ}
    (hs : τ ≤ s) : s5b_a τ c γ s = γ (c * (s - τ)) := by
  rcases eq_or_lt_of_le hs with rfl | h
  · simp [s5b_a, div_self ht.ne', Prod.ext_iff, hy]
  · simp [s5b_a, h.not_ge]

private theorem s5b_c {m n k : ℕ} {τ c : ℝ} (ht : 0 < τ) (tN : (k : ℝ) / 2 ^ n = τ)
    {γ : ℝ → ℝ × ℝ} (hx : |(γ 0).1| ≤ 1 / 2)
    (lo : ∀ s ∈ Icc 0 τ, s2_dyadicPL m (s5b_a τ c γ) s = s5b_a τ c γ s) {j : ℕ} (hj : j < k) :
    let f := s2_dyadicPL m (s5b_a τ c γ)
    |(f (((j : ℝ) + 1) / 2 ^ n)).1 - (f (j / 2 ^ n)).1| ≤ 1 / τ / 2 ^ n ∧
    (f (((j : ℝ) + 1) / 2 ^ n)).2 - (f (j / 2 ^ n)).2 = 0 := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have mt (i : ℕ) (hi : i ≤ k) : (i : ℝ) / 2 ^ n ∈ Icc 0 τ :=
    ⟨by positivity, (s5b_l hi).trans_eq tN⟩
  have a := mt j hj.le; have b := mt (j + 1) hj; push_cast at b
  dsimp only; rw [lo _ a, lo _ b, s5b_a, s5b_a, if_pos a.2, if_pos b.2]; refine ⟨?_, sub_self 0⟩
  rw [show ((j : ℝ) + 1) / 2 ^ n / τ * (γ 0).1 - j / 2 ^ n / τ * (γ 0).1 =
    (γ 0).1 / (τ * 2 ^ n) by field_simp [h2.ne', ht.ne']; ring,
    abs_div, abs_of_pos (mul_pos ht h2), div_div]
  exact s5b_o (by linarith) (by positivity)

private theorem s5b_d {m : ℕ} {τ c ρ δ : ℝ} (h0 : 0 < τ) (hr : 0 < ρ) (hd : δ ≤ ρ / 4)
    {g1 g2 : ℝ → ℝ × ℝ}
    (y1 : (g1 0).2 = 0) (y2 : (g2 0).2 = 0) (n1 : (g1 0).1 < 0) (p2 : 0 < (g2 0).1)
    (x1 : |(g1 0).1| ≤ 1 / 2) (x2 : |(g2 0).1| ≤ 1 / 2)
    (sp : ∀ u v, 6 * ρ ≤ euclidDist (g1 u) (g2 v) ∧ euclidDist (g1 u) (g2 v) ≤ 1 / 2)
    (b1 : ∀ x, (g1 0).1 ≤ x → x ≤ 0 → ∀ v, 3 * ρ ≤ euclidDist (x, 0) (g2 v))
    (b2 : ∀ x, 0 ≤ x → x ≤ (g2 0).1 → ∀ u, 3 * ρ ≤ euclidDist (g1 u) (x, 0))
    (a1 : ∀ s ∈ Icc (0 : ℝ) 1, euclidDist (s2_dyadicPL m (s5b_a τ c g1) s) (s5b_a τ c g1 s) ≤ δ / 2)
    (a2 : ∀ s ∈ Icc (0 : ℝ) 1, euclidDist (s2_dyadicPL m (s5b_a τ c g2) s)
      (s5b_a τ c g2 s) ≤ δ / 2) :
    let f1 := s2_dyadicPL m (s5b_a τ c g1); let f2 := s2_dyadicPL m (s5b_a τ c g2)
    (∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, τ ≤ s ∨ τ ≤ t → 3 * (3 * ρ / 4) ≤ euclidDist (f1 s) (f2 t)) ∧
    ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, euclidDist (f1 s) (f2 t) ≤ 3 := by
  intro f1 f2; have tr := s5_euclidDist_triangle; have sy := s5_euclidDist_symm
  let g := s5b_a τ c g1; let g' := s5b_a τ c g2
  refine ⟨fun s hs t ht h => ?_, fun s hs t ht => ?_⟩
  · have gs : 3 * ρ ≤ euclidDist (g s) (g' t) := by
      dsimp only [g, g']; by_cases a : τ ≤ s
      · by_cases b : τ ≤ t
        · rw [s5b_b h0 y1 a, s5b_b h0 y2 b]; linarith [(sp (c * (s - τ)) (c * (t - τ))).1]
        · rw [s5b_b h0 y1 a, s5b_a, if_pos (le_of_not_ge b)]
          exact b2 _ (mul_nonneg (div_nonneg ht.1 h0.le) p2.le)
            (mul_le_of_le_one_left p2.le ((div_le_one h0).mpr (le_of_not_ge b))) _
      · rw [s5b_a, if_pos (le_of_not_ge a), s5b_b h0 y2 (h.resolve_left a)]
        have la := mul_le_mul_of_nonpos_right ((div_le_one h0).mpr (le_of_not_ge a)) n1.le
        exact b1 _ (by simpa using la)
          (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hs.1 h0.le) n1.le) _
    linarith [sy (g s) (f1 s) ▸ tr (g s) (f1 s) (g' t), tr (f1 s) (f2 t) (g' t), a1 s hs, a2 t ht]
  · have d0 (x : ℝ) : euclidDist (x, 0) (0, 0) = |x| := by
      simp only [euclidDist, sub_zero, zero_pow two_ne_zero, add_zero, sqrt_sq_eq_abs]
    have bd : ∀ {γ γ' : ℝ → ℝ × ℝ}, (γ 0).2 = 0 → |(γ 0).1| ≤ 1 / 2 → (γ' 0).2 = 0 →
        |(γ' 0).1| ≤ 1 / 2 → (∀ u, euclidDist (γ u) (γ' 0) ≤ 1 / 2) → ∀ u ∈ Icc (0 : ℝ) 1,
        euclidDist (s5b_a τ c γ u) (0, 0) ≤ 1 := fun {γ γ'} u1 v1 u2 v2 hq u hu => by
      by_cases h : τ ≤ u
      · rw [s5b_b h0 u1 h]; linarith [tr (γ (c * (u - τ))) (γ' 0) (0, 0), hq (c * (u - τ)),
          show euclidDist (γ' 0) (0, 0) = |(γ' 0).1| by
            rw [show γ' 0 = ((γ' 0).1, 0) from Prod.ext rfl u2, d0]]
      · simp only [s5b_a, le_of_not_ge h, ↓reduceIte, d0, abs_mul,
          abs_of_nonneg (div_nonneg hu.1 h0.le)]
        exact (mul_le_mul ((div_le_one h0).mpr (le_of_not_ge h)) v1 (abs_nonneg _)
          zero_le_one).trans (by norm_num)
    linarith [sy (0, 0) (g' t) ▸ tr (g s) (0, 0) (g' t), sy (g' t) (f2 t) ▸ tr (g s) (g' t) (f2 t),
      tr (f1 s) (g s) (f2 t), a1 s hs, a2 t ht, (sp 0 0).1, (sp 0 0).2,
      bd y1 x1 y2 x2 (fun u => (sp u 0).2) s hs,
      bd y2 x2 y1 x1 (fun v => (sy _ _).trans_le (sp 0 v).2) t ht]

private theorem s5b_k {α c0 e0 gp τ : ℝ} (hα : 0 < α) (hc : 0 < c0) (he : 0 < e0) (hg : 0 < gp)
    (hτ : 0 < τ) (cL B r : ℝ) : ∃ N : ℕ, 1 ≤ N ∧ ∀ E, E / 2 ≤ 1 / τ + (e0 + gp / 4) * N ^ 2 →
      B ≤ (e0 + 3 * gp / 4) * N ^ 2 - α - cL * N - 2 - (sqrt (8 * α ^ 2 * c0 * (1 + 2 * E) +
        12 * α ^ 2 * c0 * (1 / τ) ^ 4 + 1) + sqrt (E + 1)) / sqrt r - E / 2 := by
  set Ke := 2 * (1 / τ) + 2 * (e0 + gp / 4) + 1
  set Kv := 8 * α ^ 2 * c0 * (1 + 2 * Ke) + 12 * α ^ 2 * c0 * (1 / τ) ^ 4 + 1
  set C1 := cL + 2 + α + 1 / τ + (Kv + Ke + 2) / sqrt r
  set N := max 1 ⌈(C1 + |B| + 1) / (gp / 2)⌉₊
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast le_max_left 1 _
  have N2 : 1 ≤ (N : ℝ) ^ 2 := one_le_pow₀ N1
  refine ⟨N, le_max_left _ _, fun E El => ?_⟩
  have h1 := s5b_n ((div_le_iff₀ (half_pos hg)).mp ((Nat.le_ceil _).trans
    (show _ ≤ (N : ℝ) by exact_mod_cast le_max_right 1 _))) (Nat.cast_nonneg N)
  have NB : B ≤ gp / 2 * N ^ 2 - C1 * N := by
    rw [show (N : ℝ) * (gp / 2) * N = gp / 2 * N ^ 2 by ring, add_assoc, add_mul] at h1
    linarith [le_abs_self B, le_mul_of_one_le_right (show 0 ≤ |B| + 1 by positivity) N1]
  have k7 {u c : ℝ} (p : 0 ≤ c) (hu : u ≤ c * N ^ 2) : sqrt u ≤ (c + 1) * N :=
    sqrt_sq (show 0 ≤ (c + 1) * N by positivity) ▸ sqrt_le_sqrt (hu.trans (by
      rw [mul_pow, add_sq, one_pow]
      exact s5b_n (by linarith [sq_nonneg c]) (sq_nonneg _)))
  have E1 : E + 1 ≤ Ke * N ^ 2 := by
    have := le_mul_of_one_le_right (show 0 ≤ 2 * (1 / τ) + 1 by positivity) N2
    dsimp only [Ke]; linarith
  have V1 : 8 * α ^ 2 * c0 * (1 + 2 * E) + 12 * α ^ 2 * c0 * (1 / τ) ^ 4 + 1 ≤ Kv * N ^ 2 := by
    have := s5b_m (show E ≤ Ke * N ^ 2 by linarith) (show 0 ≤ 16 * α ^ 2 * c0 by positivity)
    set c := 8 * α ^ 2 * c0 + 12 * α ^ 2 * c0 * (1 / τ) ^ 4 + 1
    have := le_mul_of_one_le_right (show 0 ≤ c by positivity) N2; dsimp only [Kv, c] at this ⊢
    linarith
  have := (s5b_o (add_le_add (k7 (by positivity) V1) (k7 (by positivity) E1))
    (sqrt_nonneg r)).trans_eq (by
      rw [← add_mul, mul_div_right_comm, show Kv + 1 + (Ke + 1) = Kv + Ke + 2 by ring])
  have := le_mul_of_one_le_right (show 0 ≤ 2 + α + 1 / τ by positivity) N1
  dsimp only [C1] at NB; linarith

private theorem s5b_8a (bt : Bool) {lm ρ K e0 : ℝ} (zl : lm ≠ 0) {g1 go : ℝ → ℝ × ℝ}
    (c4 : ContDiff ℝ 1 g1) (co : ContDiff ℝ 1 go)
    (po : ∀ u, g1 (u + 1) = g1 u ∧ go (u + 1) = go u)
    (so : ∀ u v, 6 * ρ ≤ euclidDist (g1 u) (go v) ∧ euclidDist (g1 u) (go v) ≤ 1 / 2)
    (m7 : ∀ x, (g1 0).1 ≤ x → x ≤ 0 → ∀ v, 3 * ρ ≤ euclidDist (x, 0) (go v))
    (eo : (∫ u in Icc 0 1,
      (deriv (fun s => (g1 s).1) u ^ 2 + deriv (fun s => (g1 s).2) u ^ 2 +
       deriv (fun s => (go s).1) u ^ 2 + deriv (fun s => (go s).2) u ^ 2)) / 2 ≤ e0)
    (ko : K ≤ ∫ u in Icc 0 1, ∫ v in Icc 0 1, -log (euclidDist (g1 u) (go v)) *
      (deriv (fun s => (g1 s).1) u * deriv (fun s => (go s).1) v +
       if bt then deriv (fun s => (g1 s).2) u * deriv (fun s => (go s).2) v else 0)) :
    ∃ (sg : ℝ) (g2 : ℝ → ℝ × ℝ), lm = |lm| * sg ∧ (sg = 1 ∨ sg = -1) ∧ ContDiff ℝ 1 g2 ∧
      (∀ u, g1 (u + 1) = g1 u ∧ g2 (u + 1) = g2 u) ∧ g2 0 = go 0 ∧
      (∀ u v, 6 * ρ ≤ euclidDist (g1 u) (g2 v) ∧ euclidDist (g1 u) (g2 v) ≤ 1 / 2) ∧
      (∀ x, (g1 0).1 ≤ x → x ≤ 0 → ∀ v, 3 * ρ ≤ euclidDist (x, 0) (g2 v)) ∧
      ((∫ u in Icc 0 1, (deriv (fun s => (g1 s).1) u ^ 2 + deriv (fun s => (g1 s).2) u ^ 2)) +
        ∫ u in Icc 0 1, (deriv (fun s => (g2 s).1) u ^ 2 +
          deriv (fun s => (g2 s).2) u ^ 2) ≤ 2 * e0) ∧
      K ≤ ∫ u in Icc 0 1, ∫ v in Icc 0 1, sg * (-log (euclidDist (g1 u) (g2 v)) *
        (deriv (fun s => (g1 s).1) u * deriv (fun s => (g2 s).1) v +
         if bt then deriv (fun s => (g1 s).2) u * deriv (fun s => (g2 s).2) v else 0)) := by
  let I1 := Icc (0 : ℝ) 1
  let v1 := deriv fun s => (g1 s).1; let v2 := deriv fun s => (g1 s).2
  let w1 := deriv fun s => (go s).1; let w2 := deriv fun s => (go s).2
  obtain ⟨u3, _, _⟩ := s5b_4 (contDiff_fst.comp c4) fun s => by simp [(po s).1]
  obtain ⟨u4, _, _⟩ := s5b_4 (contDiff_snd.comp c4) fun s => by simp [(po s).1]
  obtain ⟨o1, q1, _⟩ := s5b_4 (contDiff_fst.comp co) fun s => by simp [(po s).2]
  obtain ⟨o2, q2, _⟩ := s5b_4 (contDiff_snd.comp co) fun s => by simp [(po s).2]
  have k8 : (∫ u in I1, (v1 u ^ 2 + v2 u ^ 2)) + ∫ u in I1, (w1 u ^ 2 + w2 u ^ 2) ≤ 2 * e0 := by
    have i1 : IntegrableOn (fun u => v1 u ^ 2 + v2 u ^ 2) I1 :=
      ((u3.pow 2).add (u4.pow 2)).integrableOn_Icc
    have i2 : IntegrableOn (fun u => w1 u ^ 2 + w2 u ^ 2) I1 :=
      ((o1.pow 2).add (o2.pow 2)).integrableOn_Icc
    rw [← integral_add i1 i2]
    simpa only [add_assoc, mul_comm e0] using (div_le_iff₀ (zero_lt_two' ℝ)).mp eo
  rcases lt_or_gt_of_ne zl with hn | hp
  · have pn (f : ℝ → ℝ) (hf : ∀ u, f (u + 1) = f u) : ∫ u in I1, f (-u) = ∫ u in I1, f u := by
      have e (u) : f (-u) = f (1 - u) := by rw [show 1 - u = -u + 1 by ring, hf]
      simp_rw [e, I1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      simp [intervalIntegral.integral_comp_sub_left f 1]
    have r1 := deriv_comp_neg (fun s => (go s).1); have r2 := deriv_comp_neg (fun s => (go s).2)
    refine ⟨-1, fun v => go (-v), by simp [abs_of_neg hn], Or.inr rfl, co.comp contDiff_neg,
      fun u => ⟨(po u).1, by
        dsimp only; rw [show -(u + 1) = -u - 1 by ring, ← (po (-u - 1)).2, sub_add_cancel]⟩,
      by simp, fun u v => so u (-v), fun x a b v => m7 x a b (-v), ?_,
      ko.trans_eq (congrArg _ (funext fun u => ?_))⟩
    · simp_rw [r1, r2, neg_sq]; rwa [pn (fun u => w1 u ^ 2 + w2 u ^ 2) fun u => by
        rw [show w1 (u + 1) = w1 u from q1 u, show w2 (u + 1) = w2 u from q2 u]]
    · exact (pn (fun v => -log (euclidDist (g1 u) (go v)) * (v1 u * w1 v +
          if bt then v2 u * w2 v else 0)) fun v => by
        rw [show w1 (v + 1) = w1 v from q1 v, show w2 (v + 1) = w2 v from q2 v,
          (po v).2]).symm.trans (congrArg _ (funext fun v => by
            dsimp only [v1, v2, w1, w2]; rw [r1, r2]; cases bt <;> [simp; (simp; ring)]))
  · exact ⟨1, go, by simp [abs_of_pos hp], Or.inl rfl, co, po, rfl, so, m7, k8,
      by simpa only [one_mul] using ko⟩

private theorem s5b_8 (bt : Bool) {lm η ρ K e0 : ℝ} (zl : lm ≠ 0) (hη : 0 < η)
    (hρ : 0 < ρ) (qe : 0 < e0) (zb : e0 < |lm| * K) {g1 go : ℝ → ℝ × ℝ}
    (c4 : ContDiff ℝ 1 g1) (co : ContDiff ℝ 1 go)
    (po : ∀ u, g1 (u + 1) = g1 u ∧ go (u + 1) = go u)
    (yo : (g1 0).2 = 0 ∧ (go 0).2 = 0 ∧ (g1 0).1 < 0 ∧ 0 < (go 0).1)
    (so : ∀ u v, 6 * ρ ≤ euclidDist (g1 u) (go v) ∧ euclidDist (g1 u) (go v) ≤ 1 / 2)
    (m7 : ∀ x, (g1 0).1 ≤ x → x ≤ 0 → ∀ v, 3 * ρ ≤ euclidDist (x, 0) (go v))
    (m8 : ∀ x, 0 ≤ x → x ≤ (go 0).1 → ∀ u, 3 * ρ ≤ euclidDist (g1 u) (x, 0))
    (eo : (∫ u in Icc 0 1,
      (deriv (fun s => (g1 s).1) u ^ 2 + deriv (fun s => (g1 s).2) u ^ 2 +
       deriv (fun s => (go s).1) u ^ 2 + deriv (fun s => (go s).2) u ^ 2)) / 2 ≤ e0)
    (ko : K ≤ ∫ u in Icc 0 1, ∫ v in Icc 0 1, -log (euclidDist (g1 u) (go v)) *
      (deriv (fun s => (g1 s).1) u * deriv (fun s => (go s).1) v +
       if bt then deriv (fun s => (g1 s).2) u * deriv (fun s => (go s).2) v else 0))
    {X J : CanonOmega → ℝ} (hX : MemLp X 2 s2_canonP)
    (hJ : IsIntersectionLocalTime s2_canonW s2_canonW' s2_canonP J)
    (m4 : Tendsto (fun n => ∫ w, (lm * (dyadicDoubleSum logPlusInv s2_canonW s2_canonW' n w +
        if bt then dyadicDoubleSumSecond logPlusInv s2_canonW s2_canonW' n w else 0) -
        X w) ^ 2 ∂s2_canonP) atTop (nhds 0)) :
    ∫⁻ w in {w | J w ≤ η}, ofReal (exp (X w)) ∂s2_canonP = ⊤ := by
  set α := |lm|; have hα : 0 < α := abs_pos.mpr zl
  let P := s2_canonP; let W := s2_canonW; let W' := s2_canonW'
  let D1 := @dyadicDoubleSum CanonOmega logPlusInv
  let D2 := @dyadicDoubleSumSecond CanonOmega logPlusInv
  let ed := euclidDist; let pl := s2_dyadicPL
  let v1 := deriv fun s => (g1 s).1; let v2 := deriv fun s => (g1 s).2
  obtain ⟨u3, f3, B1, w3, v3⟩ := s5b_4 (contDiff_fst.comp c4) fun s => by simp [(po s).1]
  obtain ⟨u4, f4, B2, w4, v4⟩ := s5b_4 (contDiff_snd.comp c4) fun s => by simp [(po s).1]
  obtain ⟨sg, g2, ls, sg1, c2, pr, y0, zp, k9, en, kr⟩ := s5b_8a bt zl c4 co po so m7 eo ko
  obtain ⟨u5, f5, B3, w5, v5⟩ := s5b_4 (contDiff_fst.comp c2) fun s => by simp [(pr s).2]
  obtain ⟨u6, f6, B4, w6, v6⟩ := s5b_4 (contDiff_snd.comp c2) fun s => by simp [(pr s).2]
  have hW := s2_canon_isIndepPlanarBMs; have := hW.1.1
  obtain ⟨c0, qc, qs⟩ := s3_shifted_doubleSum_l2 hW
  set L := B1 + B2 + B3 + B4; have hL : 0 < L := by positivity
  have x0 : |(g1 0).1| ≤ 1 / 2 ∧ |(g2 0).1| ≤ 1 / 2 := by
    have h := (s5_coord_le_euclidDist (g1 0) (g2 0)).1.trans (zp 0 0).2; rw [y0] at h ⊢
    rw [abs_of_neg (by linarith)] at h; rw [abs_of_neg yo.2.2.1, abs_of_pos yo.2.2.2]
    exact ⟨by linarith, by linarith⟩
  set gp := α * K - e0; have qg : 0 < gp := sub_pos.mpr zb
  obtain ⟨δ, hδ, dr, dp⟩ : ∃ δ > 0, δ ≤ ρ / 4 ∧ 2 * (δ / ρ) * L ^ 2 ≤ gp / (4 * α) :=
    ⟨min (ρ / 4) (ρ * gp / (8 * α * L ^ 2)), lt_min (by positivity) (by positivity),
      min_le_left _ _, (s5b_n (s5b_m (s5b_o (min_le_right _ _) hρ.le) zero_le_two)
        (sq_nonneg L)).trans_eq (by field_simp [hρ.ne', hα.ne', hL.ne']; ring)⟩
  obtain ⟨_, Tp, Tt⟩ := s5_closedTube_props hδ; set pt := P.real (s5_closedTube δ)
  have o7 : 0 < pt := toReal_pos Tp.ne' (measure_ne_top _ _)
  obtain ⟨q, m0, tl⟩ := s5b_2 1 (lt_min (half_pos one_pos)
    (lt_min (show 0 < η / 2 * pt by positivity) (show 0 < gp / (4 * e0 + gp) by positivity)))
  set τ : ℝ := 1 / 2 ^ q; have t0 : 0 < τ := by positivity
  have ht1 : 0 < 1 - τ := by linarith [tl.le.trans (min_le_left _ _)]
  have t3 : e0 / (1 - τ) ≤ e0 + gp / 4 := (div_le_iff₀ ht1).mpr <| by
    nlinarith [(le_div_iff₀ (show 0 < 4 * e0 + gp by positivity)).mp
      (tl.le.trans ((min_le_right _ _).trans (min_le_right _ _)))]
  set q0 := pt / 2; have qq : 0 < q0 := half_pos o7
  let Xn := fun (n : ℕ) w => lm * (D1 W W' n w + if bt then D2 W W' n w else 0)
  have Xl (n) : MemLp (Xn n) 2 P := by
    have s := qs n 0 0 1 le_rfl rfl rfl fun _ _ _ _ => by simp [euclidDist]
    have a : MemLp (D1 W W' n) 2 P := by simpa [add_zero, sub_self, mul_zero] using s.1.1
    have b : MemLp (D2 W W' n) 2 P := by simpa [add_zero, sub_self, mul_zero] using s.2.1.1
    cases bt <;> [simpa [Xn] using a.const_mul lm; exact (a.add b).const_mul lm]
  set Cl := max 1 (-log ρ); have c1 : 1 ≤ Cl := le_max_left _ _
  refine s5b_6 qq fun B => ?_
  obtain ⟨N, hN, NB⟩ := s5b_k hα qc qe qg t0 (α * (8 * Cl * L)) B (q0 / 2)
  set sc : ℝ := N / (1 - τ); have c3 : 0 < sc := div_pos (by positivity) ht1
  let br := s5b_a τ sc; let g := br g1; let g' := br g2
  have g5 : g 0 = (0, 0) := by simp [g, br, s5b_a, t0.le]
  have z8 : g' 0 = (0, 0) := by simp [g', br, s5b_a, t0.le]
  have hi1 : ∀ s ≥ τ, g s = g1 (sc * (s - τ)) := fun _ => s5b_b t0 yo.1
  have y7 : (g2 0).2 = 0 := y0.symm ▸ yo.2.1
  have hi2 : ∀ s ≥ τ, g' s = g2 (sc * (s - τ)) := fun _ => s5b_b t0 y7
  obtain ⟨y3, x3, z3⟩ := s5b_5 (q := q) c3 g5 (Or.inl rfl) (contDiff_fst.comp c4) hi1
    (L := L) fun u => (v3 u).trans (by linarith)
  obtain ⟨y4, x4, z4⟩ := s5b_5 (q := q) c3 g5 (Or.inr rfl) (contDiff_snd.comp c4) hi1
    (L := L) fun u => (v4 u).trans (by linarith)
  obtain ⟨y5, x5, z5⟩ := s5b_5 (q := q) c3 z8 (Or.inl rfl) (contDiff_fst.comp c2) hi2
    (L := L) fun u => (v5 u).trans (by linarith)
  obtain ⟨y6, x6, z6⟩ := s5b_5 (q := q) c3 z8 (Or.inr rfl) (contDiff_snd.comp c2) hi2
    (L := L) fun u => (v6 u).trans (by linarith)
  have ep : 0 < 1 / (8 * Cl * (sc * L + 1)) := by positivity
  obtain ⟨r1, o3, i1⟩ := z3 _ ep; obtain ⟨r2, o4, i2⟩ := z4 _ ep
  obtain ⟨r3, o5, i3⟩ := z5 _ ep; obtain ⟨r4, o6, i4⟩ := z6 _ ep
  obtain ⟨m, mm, ml⟩ := s5b_2 q (lt_min (lt_min (lt_min o3 o4) (lt_min o5 o6))
    (show 0 < δ / (8 * sc * L) by positivity))
  have mr := ml.trans_le (min_le_left _ _)
  have p5 : 4 * sc * L * ((1 : ℝ) / 2 ^ m) ≤ δ / 2 := by
    have : 0 < 8 * sc * L := by positivity
    linarith [(lt_div_iff₀ this).mp (ml.trans_le (min_le_right _ _))]
  have tM : ((2 ^ (m - q) : ℕ) : ℝ) / 2 ^ m = τ := s5b_3 mm
  let gm := pl m g; let g4 := pl m g'
  have m1 : gm 0 = (0, 0) := by simpa [g5] using s2_dyadicPL_node m 0 zero_le g g5
  have m2 : g4 0 = (0, 0) := by simpa [z8] using s2_dyadicPL_node m 0 zero_le g' z8
  have bp {γ g} := s5_bridge_pl_one (γ := γ) (g := g) m0 mm t0 ht1 c3 hL hδ tM p5
  obtain ⟨gc, lo1, ap1⟩ := bp c4.continuous yo.1 (fun _ => rfl) fun s t a b =>
    ⟨x3 s t a b, x4 s t a b⟩
  obtain ⟨z7, lo2, ap2⟩ := bp c2.continuous y7 (fun _ => rfl) fun s t a b =>
    ⟨x5 s t a b, x6 s t a b⟩
  obtain ⟨sm, Bm⟩ := s5b_d t0 hρ dr yo.1 y7 yo.2.2.1 (y0.symm ▸ yo.2.2.2) x0.1 x0.2 zp k9
    (fun x a b => m8 x a (y0 ▸ b)) ap1 ap2
  obtain ⟨T, G, E, e3, z9, Tm, hG, sf, GE, cm, ac⟩ := s2_canon_cm_shift m g g' g5 z8
  have El : E / 2 ≤ 1 / τ + (e0 + gp / 4) * N ^ 2 := by
    have pe := s5_piecewise_energy_le (N := N) (sc := sc) mm hN t0 ht1 tM rfl
    have e1 := pe g g1 _ _ gc x0.1 (fun _ h => if_pos h) (fun s h => ⟨y3 s h, y4 s h⟩)
      rfl rfl u3 u4 fun u => ⟨f3 u, f4 u⟩
    have e2 := pe g' g2 _ _ z7 x0.2 (fun _ h => if_pos h) (fun s h => ⟨y5 s h, y6 s h⟩)
      rfl rfl u5 u6 fun u => ⟨f5 u, f6 u⟩
    rw [z9]; simp_rw [sum_add_distrib, mul_add] at e1 e2 ⊢
    have h := s5b_m en (show 0 ≤ (N : ℝ) ^ 2 / (1 - τ) by positivity)
    rw [mul_add] at h
    linarith only [e1, e2, h, s5b_n t3 (sq_nonneg (N : ℝ)), div_pos one_pos t0,
      show 1 / (2 * τ) = 1 / τ / 2 by ring,
      show (N : ℝ) ^ 2 / (1 - τ) * (2 * e0) = 2 * (e0 / (1 - τ) * N ^ 2) by ring]
  obtain ⟨S, Sm, Sg, Ss, Jl⟩ := s5_small_ilt_event hJ hδ (show 0 < 3 * ρ / 4 by positivity)
    (by linarith) t0 (by linarith) hη (tl.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (s2_dyadicPL_continuous m g) (s2_dyadicPL_continuous m g')
    (fun s hs t ht h => sm s hs t ht (h.imp le_of_lt le_of_lt)) Tm sf ac
  have Sp : ofReal q0 ≤ P S := by
    dsimp only [q0, pt, Measure.real]
    rwa [ofReal_div_of_pos two_pos, ofReal_toReal (measure_ne_top _ _), ofReal_ofNat]
  let d1 := fun s => sc * v1 (sc * (s - τ))
  let d2 := fun s => sc * v2 (sc * (s - τ))
  let d3 := fun t => sc * deriv (fun u => (g2 u).1) (sc * (t - τ))
  let d4 := fun t => sc * deriv (fun u => (g2 u).2) (sc * (t - τ))
  let Fk := fun s t => sg * (-log (ed (g s) (g' t)) * (d1 s * d3 t + if bt then d2 s * d4 t else 0))
  have fk := s5_loop_fker bt t0 ht1 c3 rfl hρ c4 c2 pr zp kr
  have fe : ∀ p ∈ Icc τ 1 ×ˢ Icc τ 1, Fk p.1 p.2 =
      sg * (-log (ed (g1 (sc * (p.1 - τ))) (g2 (sc * (p.2 - τ)))) *
        (d1 p.1 * d3 p.2 + if bt then d2 p.1 * d4 p.2 else 0)) := fun p hp => by
    dsimp only [Fk]; rw [hi1 p.1 hp.1.1, hi2 p.2 hp.2.1]
  have fi : K * N ^ 2 ≤ ∫ s in Icc τ 1, ∫ t in Icc τ 1, Fk s t := fk.1.trans_eq
    (setIntegral_congr_fun measurableSet_Icc fun s hs =>
      setIntegral_congr_fun measurableSet_Icc fun t ht => (fe (s, t) ⟨hs, ht⟩).symm)
  let Dn := fun n : ℕ => (1 / 2 ^ n : ℝ) ^ 2 *
    ∑ j ∈ Finset.Ico (2 ^ (n - q) : ℕ) (2 ^ n), ∑ k ∈ Finset.Ico (2 ^ (n - q) : ℕ) (2 ^ n),
      Fk (j / 2 ^ n) (k / 2 ^ n)
  obtain ⟨n0, m6⟩ := Metric.tendsto_atTop.mp (s5_2d_riemann_tendsto (f := Fk) t0.le (by linarith)
    (fk.2.congr fe) q rfl) (1 / (α + 1)) (by positivity)
  set Md := (e0 + 3 * gp / 4) * N ^ 2 - α - α * (8 * Cl * L) * N
  let Mn := fun n : ℕ => α * (Dn n - 1 - gp / (4 * α) * N ^ 2 - 8 * Cl * L * N)
  have Me : ∀ᶠ n in atTop, Md - 1 ≤ Mn n := eventually_atTop.mpr ⟨n0, fun n hn => by
    have hd := (abs_lt.mp (Real.dist_eq _ _ ▸ m6 n hn)).1
    have : α * (1 / (α + 1)) ≤ 1 := mul_one_div α _ ▸ (div_le_one (by linarith)).mpr (by linarith)
    have : α * (K * N ^ 2) - α * (gp / (4 * α) * N ^ 2) = (e0 + 3 * gp / 4) * N ^ 2 := by
      dsimp only [gp]; field_simp [hα.ne']; ring
    dsimp only [Mn, Md]; linarith [mul_sub α (K * N ^ 2) (1 / (α + 1)) ▸
      s5b_m (show K * N ^ 2 - 1 / (α + 1) ≤ Dn n by linarith) hα.le]⟩
  set V := 8 * α ^ 2 * c0 * (1 + 2 * E) + 12 * α ^ 2 * c0 * (1 / τ) ^ 4
  let Wg := fun s (w : CanonOmega) => ((W s w).1 + (gm s).1, (W s w).2 + (gm s).2)
  let W2 := fun t (w : CanonOmega) => ((W' t w).1 + (g4 t).1, (W' t w).2 + (g4 t).2)
  let ds := fun (p : ℝ × ℝ → ℝ) k0 (n : ℕ) w => ∑ j ∈ range k0, ∑ k ∈ range k0,
    logPlusInv (Wg (j / 2 ^ n) w) (W2 (k / 2 ^ n) w) * (p (gm (((j : ℝ) + 1) / 2 ^ n)) -
      p (gm (j / 2 ^ n))) * (p (g4 (((k : ℝ) + 1) / 2 ^ n)) - p (g4 (k / 2 ^ n)))
  let Rn := fun (n : ℕ) w => lm * (D1 Wg W2 n w - ds (·.1) (2 ^ n) n w +
      (if bt then D2 Wg W2 n w - ds (·.2) (2 ^ n) n w else 0) +
      ds (·.1) (2 ^ (n - q)) n w)
  have Re : ∀ᶠ n in atTop, MemLp (Rn n) 2 P ∧ ∫ w, Rn n w ^ 2 ∂P ≤ V ∧
      ∀ᵐ w ∂P, w ∈ S → Mn n - |Rn n w| ≤ Xn n (T w) :=
    eventually_atTop.mpr ⟨m, fun n nm => by
      have n2 : (0 : ℝ) < 2 ^ n := by positivity
      have tN : ((2 ^ (n - q) : ℕ) : ℝ) / 2 ^ n = τ := s5b_3 (mm.trans nm)
      have nt : ((2 ^ (n - q) : ℕ) : ℝ) = τ * 2 ^ n := (div_eq_iff n2.ne').mp tN
      have nl : 2 ^ (n - q) ≤ 2 ^ n := Nat.pow_le_pow_right two_pos (by omega)
      obtain ⟨⟨l1, b1⟩, ⟨l2, b2⟩, -, h4⟩ := qs n gm g4 3 (by norm_num) m1 m2 Bm
      have fn : ∀ (f : ℝ → ℝ × ℝ), f = g ∨ f = g' → ∀ p, p = Prod.fst ∨ p = Prod.snd →
          (2 : ℝ) ^ n * ∑ j ∈ range (2 ^ n), (p (pl m f (((j : ℝ) + 1) / 2 ^ n)) -
            p (pl m f (j / 2 ^ n))) ^ 2 ≤ E := fun f hf p hp => by
        rw [s5_dyadicPL_fine_energy nm (by rcases hf with rfl | rfl <;> assumption) p hp, z9]
        refine s5b_m (sum_le_sum fun j _ => ?_) (by positivity)
        have z := fun (f : ℝ → ℝ × ℝ) (p : ℝ × ℝ → ℝ) =>
          sq_nonneg (p (f (((j : ℝ) + 1) / 2 ^ m)) - p (f (j / 2 ^ m)))
        rcases hf with rfl | rfl <;> rcases hp with rfl | rfl <;>
          linarith [z g Prod.fst, z g Prod.snd, z g' Prod.fst, z g' Prod.snd]
      have bi (j) (hj : j < 2 ^ (n - q)) :=
        And.intro (s5b_c t0 tN x0.1 lo1 hj) (s5b_c t0 tN x0.2 lo2 hj)
      obtain ⟨lb, bb⟩ := s5_box_dsum_l2 qc (by norm_num) (by positivity) n nl m1 m2 Bm
        (fun j hj => ⟨(bi j hj).1.1, (bi j hj).2.1⟩) fun s t Δ a b c d => (h4 s t Δ a b c d).1
      let u1 := fun w => D1 Wg W2 n w - ds (·.1) (2 ^ n) n w
      let u2 := fun w => if bt then D2 Wg W2 n w - ds (·.2) (2 ^ n) n w else 0
      have x4 : MemLp u2 2 P := by cases bt <;> [exact MemLp.zero; exact l2]
      have Rl : MemLp (Rn n) 2 P := ((l1.add x4).add lb).const_mul lm
      have k3 : ∫ w, u1 w ^ 2 ∂P ≤ c0 * (1 + 2 * E) := b1.trans (s5b_m
        (by linarith only [fn g (Or.inl rfl) _ (Or.inl rfl), fn g' (Or.inr rfl) _ (Or.inl rfl)])
        qc.le)
      have k4 : ∫ w, u2 w ^ 2 ∂P ≤ c0 * (1 + 2 * E) := by
        cases bt
        · change ∫ _, (0 : ℝ) ^ 2 ∂P ≤ _; rw [zero_pow two_ne_zero, integral_zero]
          exact mul_nonneg qc.le (by linarith)
        · exact b2.trans (s5b_m
            (by linarith only [fn g (Or.inl rfl) _ (Or.inr rfl), fn g' (Or.inr rfl) _ (Or.inr rfl)])
            qc.le)
      have qa : Integrable (fun w => u1 w ^ 2) P := l1.integrable_sq
      have qb : Integrable (fun w => u2 w ^ 2) P := x4.integrable_sq
      let uz := ds (·.1) (2 ^ (n - q)) n
      have qz : Integrable (fun w => uz w ^ 2) P := lb.integrable_sq
      have qd : Integrable (fun w => u1 w ^ 2 + u2 w ^ 2) P := qa.add qb
      have k5 : ∫ w, Rn n w ^ 2 ∂P ≤ ∫ w, 4 * α ^ 2 * ((u1 w ^ 2 + u2 w ^ 2) + uz w ^ 2) ∂P :=
        integral_mono Rl.integrable_sq ((qd.add qz).const_mul _) fun w => by
          change (lm * (u1 w + u2 w + uz w)) ^ 2 ≤ _
          rw [mul_pow, ← sq_abs lm, mul_assoc 4, mul_left_comm 4]; refine s5b_m ?_ (sq_nonneg α)
          linarith only [sq_nonneg (u1 w - u2 w), sq_nonneg (u1 w + u2 w - uz w), sq_nonneg (uz w)]
      rw [integral_const_mul, integral_add qd qz, integral_add qa qb] at k5
      refine ⟨Rl, k5.trans ((s5b_m (add_le_add (add_le_add k3 k4) bb)
        (by positivity)).trans_eq (by dsimp only [V]; ring)), sf.mono fun w s3 hS => ?_⟩
      have o9 := Tt w (Ss hS); let Ih := Finset.Ico (2 ^ (n - q)) (2 ^ n)
      have si : ∑ _j ∈ Ih, sc * L / 2 ^ n = L * N := by
        simp only [Ih, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub nl, nt, Nat.cast_pow,
          Nat.cast_ofNat, sc]; field_simp [ht1.ne', n2.ne']
      have o8 : ∑ _j ∈ range (2 ^ (n - q)), 1 / τ / 2 ^ n = 1 := by
        simp only [sum_const, card_range, nsmul_eq_mul, nt]; field_simp [t0.ne', n2.ne']
      have gτ : ∀ {k : ℕ}, 2 ^ (n - q) ≤ k → τ ≤ (k : ℝ) / 2 ^ n := fun hk =>
        tN.symm.trans_le (s5b_l hk)
      have Ko : ∀ (j : ℕ), j < 2 ^ n → ∀ (k : ℕ), k < 2 ^ n → 2 ^ (n - q) ≤ j ∨ 2 ^ (n - q) ≤ k →
          |logPlusInv (Wg (j / 2 ^ n) w) (W2 (k / 2 ^ n) w)| ≤ Cl := fun j hj k hk h =>
        (s5_loop_log_bounds (g := (0, 0)) (g' := (0, 0)) hρ hδ dr rfl (o9 _ (s5b_1 hj.le)).1
          (o9 _ (s5b_1 hk.le)).2).1 (sm _ (s5b_1 hj.le) _ (s5b_1 hk.le) (h.imp gτ gτ))
      let Kf := fun j k : ℕ => -log (ed (g (j / 2 ^ n)) (g' (k / 2 ^ n)))
      have Ks : ∀ j ∈ Ih, ∀ k ∈ Ih,
          |logPlusInv (Wg (j / 2 ^ n) w) (W2 (k / 2 ^ n) w) - Kf j k| ≤ δ / ρ ∧
          |Kf j k| ≤ Cl := fun j hj k hk => by
        obtain ⟨j1, j2⟩ := Finset.mem_Ico.mp hj; obtain ⟨k1, k2⟩ := Finset.mem_Ico.mp hk
        have d := hi1 _ (gτ j1) ▸ hi2 _ (gτ k1) ▸ zp (sc * (j / 2 ^ n - τ)) (sc * (k / 2 ^ n - τ))
        exact (s5_loop_log_bounds hρ hδ dr rfl (o9 _ (s5b_1 j2.le)).1 (o9 _ (s5b_1 k2.le)).2).2
          (ap1 _ (s5b_1 j2.le)) (ap2 _ (s5b_1 k2.le)) d.1 d.2
      have j1 := i1 mm nm tM tN (mr.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have j2 := i2 mm nm tM tN (mr.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have j3 := i3 mm nm tM tN (mr.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have j4 := i4 mm nm tM tN (mr.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have sq {u v a b} := s5_sq_strip_lb (u := u) (v := v) (d1 := a) (d2 := b) nl c1
        (by positivity) c3 hL rfl si o8 Ko Ks
      have q1 := sq (fun j h => ⟨(j1 j h).1, (j3 j h).1, (j1 j h).2, (j3 j h).2⟩)
        fun j h => ⟨(bi j h).1.1, (bi j h).2.1⟩
      have q2 := sq (fun j h => ⟨(j2 j h).1, (j4 j h).1, (j2 j h).2, (j4 j h).2⟩) fun j h =>
        ⟨by rw [(bi j h).1.2, abs_zero]; positivity, by rw [(bi j h).2.2, abs_zero]; positivity⟩
      have k6 := q2.2; rw [show ∑ j ∈ range (2 ^ (n - q)), _ = (0 : ℝ) from
        sum_eq_zero fun j h => sum_eq_zero fun _ _ => by rw [(bi j (mem_range.mp h)).1.2]; ring,
        sub_zero] at k6
      have t1 := (abs_sub_le _ _ _).trans (add_le_add q1.2 q1.1)
      have t2 := (abs_sub_le _ _ _).trans (add_le_add k6 q2.1)
      set S1 := (1 / 2 ^ n : ℝ) ^ 2 * ∑ j ∈ Ih, ∑ k ∈ Ih, Kf j k * (d1 (j / 2 ^ n) * d3 (k / 2 ^ n))
      set S2 := (1 / 2 ^ n : ℝ) ^ 2 * ∑ j ∈ Ih, ∑ k ∈ Ih, Kf j k * (d2 (j / 2 ^ n) * d4 (k / 2 ^ n))
      have de : Dn n = sg * (S1 + if bt then S2 else 0) := by
        dsimp only [Dn, Fk, Kf, S1, S2, Ih]; cases bt <;> simp only [↓reduceIte,
          Bool.false_eq_true, add_zero, mul_sum, ← sum_add_distrib] <;>
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      let dA := ds (·.1) (2 ^ n) n w - ds (·.1) (2 ^ (n - q)) n w; let dB := ds (·.2) (2 ^ n) n w
      have hd : Dn n - 1 - gp / (4 * α) * N ^ 2 - 8 * Cl * L * N ≤
          sg * (dA + if bt then dB else 0) := by
        have p1 := s5b_n dp (sq_nonneg (N : ℝ)); have p2 : 0 ≤ Cl * L * N := by positivity
        have p3 : 0 ≤ δ / ρ * L ^ 2 * N ^ 2 := by positivity
        obtain ⟨a1, b1⟩ := abs_le.mp t1; obtain ⟨a2, b2⟩ := abs_le.mp t2; rw [de]
        cases bt <;> rcases sg1 with rfl | rfl <;>
          simp only [↓reduceIte, Bool.false_eq_true, add_zero, one_mul, neg_one_mul] <;>
          linarith only [p1, p2, p3, a1, b1, a2, b2]
      obtain ⟨e1, e2⟩ := s5b_7 logPlusInv Wg W2 n s3
      have hx : Xn n (T w) = Rn n w + α * (sg * (dA + if bt then dB else 0)) := by
        dsimp only [Xn, Rn, dA, dB, D1, D2, W, W']; rw [e1, e2, ls]
        cases bt <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero] <;> ring
      dsimp only [Mn]; rw [hx]; linarith only [s5b_m hd hα.le, neg_abs_le (Rn n w)]⟩
  have hV : 0 ≤ V := by positivity
  exact ⟨_, NB E El,
    s5_cm_seq_lower_bound hX hJ.1 Xl m4 e3 Tm hG GE cm ac Sm qq Sp Jl hV Me Re⟩

private noncomputable def s5b_9 (τ R c s t : ℝ) : ℝ × ℝ :=
  if t ≤ τ then (0, s * R * (t / τ)) else (c * R * (t - τ), s * R)

private theorem s5b_e (q : ℕ) {R c s : ℝ} (hR : 0 < R) (hc : c ^ 2 = 1) (hs : s ^ 2 = 1) :
    let τ : ℝ := 1 / 2 ^ q; let f := s5b_9 τ R c s
    (∀ u ≥ τ, f u = (c * R * (u - τ), s * R)) ∧
    (∀ u ∈ Icc 0 1, s2_dyadicPL q f u = f u ∧ |(f u).1| ≤ R ∧ |(f u).2| ≤ R) ∧
    (2 : ℝ) ^ q * (∑ j ∈ range (2 ^ q), ((f (((j : ℝ) + 1) / 2 ^ q)).1 -
      (f (j / 2 ^ q)).1) ^ 2) ≤ R ^ 2 ∧
    (2 : ℝ) ^ q * ∑ j ∈ range (2 ^ q), (((f (((j : ℝ) + 1) / 2 ^ q)).1 - (f (j / 2 ^ q)).1) ^ 2 +
       ((f (((j : ℝ) + 1) / 2 ^ q)).2 - (f (j / 2 ^ q)).2) ^ 2) ≤ (1 / τ + 1) * R ^ 2 := by
  intro τ f; have h2 : (0 : ℝ) < 2 ^ q := by positivity
  have hτ : 0 < τ := by positivity
  have f0 : f 0 = (0, 0) := by simp [f, s5b_9, hτ.le]
  have fh (u) (hu : τ ≤ u) : f u = (c * R * (u - τ), s * R) := by
    rcases eq_or_lt_of_le hu with rfl | h
    · simp [f, s5b_9, div_self hτ.ne']
    · simp [f, s5b_9, h.not_ge]
  have ic (j : ℕ) : (f (((j : ℝ) + 1) / 2 ^ q)).1 - (f (j / 2 ^ q)).1 =
        (if j = 0 then 0 else c * R * τ) ∧
      (f (((j : ℝ) + 1) / 2 ^ q)).2 - (f (j / 2 ^ q)).2 = if j = 0 then s * R else 0 := by
    by_cases h : j = 0
    · subst h; simp [f, s5b_9, τ]
    · have a : τ ≤ (j : ℝ) / 2 ^ q :=
        by simpa [τ] using s5b_l (n := q) (Nat.one_le_iff_ne_zero.mpr h)
      rw [fh _ a, fh _ (a.trans (s5b_o (by linarith) h2.le))]
      simp only [h, ↓reduceIte, sub_self, and_true, τ]; ring
  have e1 : (2 : ℝ) ^ q * ∑ j ∈ range (2 ^ q),
      ((f (((j : ℝ) + 1) / 2 ^ q)).1 - (f (j / 2 ^ q)).1) ^ 2 ≤ R ^ 2 :=
    (s5b_m (sum_le_sum fun j _ => show _ ≤ (R * τ) ^ 2 by
      rw [(ic j).1]; split_ifs <;> [simp [sq_nonneg]; rw [mul_assoc, mul_pow, hc, one_mul]])
      h2.le).trans_eq (by simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, τ]; field_simp [h2.ne'])
  have e2 : ∑ j ∈ range (2 ^ q),
      ((f (((j : ℝ) + 1) / 2 ^ q)).2 - (f (j / 2 ^ q)).2) ^ 2 = R ^ 2 := by
    rw [sum_eq_single 0 (fun j _ h => by simp [(ic j).2, h]) (by simp), (ic 0).2,
      if_pos rfl, mul_pow, hs, one_mul]
  refine ⟨fh, fun u hu => ⟨?_, ?_⟩, e1, by
    simp_rw [sum_add_distrib, mul_add, e2]; dsimp only [τ]; rw [one_div_one_div]; linarith⟩
  · rcases eq_or_lt_of_le hu.2 with rfl | hl
    · simpa [div_self h2.ne'] using s2_dyadicPL_node q (2 ^ q) le_rfl f f0
    · set a := ⌊u * 2 ^ q⌋₊; have nn := mul_nonneg hu.1 h2.le
      have ha : a < 2 ^ q := (Nat.floor_lt nn).mpr (by simpa using mul_lt_mul_of_pos_right hl h2)
      have ua : (a : ℝ) / 2 ^ q ≤ u := (div_le_iff₀ h2).mpr (Nat.floor_le nn)
      have ub : u ≤ ((a : ℝ) + 1) / 2 ^ q := (le_div_iff₀ h2).mpr (Nat.lt_floor_add_one _).le
      have pl := s2_dyadicPL_inc q a ha f f0 le_rfl ua ub
      rw [s2_dyadicPL_node q a ha.le f f0] at pl; by_cases h0 : a = 0
      · rw [h0] at ub pl; have uτ : u ≤ τ := by simpa [τ] using ub
        obtain ⟨j1, j2⟩ := ic 0; rw [if_pos rfl] at j1 j2; refine Prod.ext ?_ ?_
        · rw [eq_add_of_sub_eq' pl.1, j1, mul_zero, add_zero, Nat.cast_zero, zero_div, f0]
          simp [f, s5b_9, uτ]
        · rw [eq_add_of_sub_eq' pl.2, j2, Nat.cast_zero, zero_div, sub_zero, f0, zero_add]
          dsimp only [f, s5b_9, τ]; rw [if_pos uτ, one_div, div_inv_eq_mul]; ring
      · have aτ : τ ≤ (a : ℝ) / 2 ^ q := by simpa [τ] using s5b_l (n := q) (Nat.pos_of_ne_zero h0)
        obtain ⟨i1, i2⟩ := ic a; rw [if_neg h0] at i1 i2
        refine Prod.ext (by
          rw [eq_add_of_sub_eq' pl.1, i1, fh _ aτ, fh _ (aτ.trans ua)]; dsimp only [τ]
          field_simp [h2.ne']; ring)
          (by rw [eq_add_of_sub_eq' pl.2, i2, fh _ aτ, fh _ (aτ.trans ua)]; ring)
  · have ca : |c| = 1 := by nlinarith [sq_abs c, abs_nonneg c]
    have sa : |s| = 1 := by nlinarith [sq_abs s, abs_nonneg s]
    dsimp only [f, s5b_9]; split_ifs with h
    · simp only [abs_zero, hR.le, true_and, mul_assoc, abs_mul, sa, one_mul, abs_of_pos hR,
        abs_of_nonneg (div_nonneg hu.1 hτ.le)]
      exact mul_le_of_le_one_right hR.le ((div_le_one hτ).mpr h)
    · simp only [mul_assoc, abs_mul, ca, sa, one_mul, abs_of_pos hR, le_rfl, and_true,
        abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
      exact mul_le_of_le_one_right hR.le (by linarith [hu.2])
private theorem s5b_f {lm η : ℝ} (zl : lm ≠ 0) (hη : 0 < η) {Ir J : CanonOmega → ℝ}
    (hI : IsDoubleRawLogIntegral s2_canonW s2_canonW' s2_canonP Ir)
    (hJ : IsIntersectionLocalTime s2_canonW s2_canonW' s2_canonP J) :
    ∫⁻ w in {w | J w ≤ η}, ofReal (exp (lm * Ir w)) ∂s2_canonP = ⊤ := by
  have hW := s2_canon_isIndepPlanarBMs; have := hW.1.1; have hla : 0 < |lm| := abs_pos.mpr zl
  let P := s2_canonP; let W := s2_canonW; let W' := s2_canonW'
  let D := @dyadicDoubleSum CanonOmega logInv; let I1 := Icc (0 : ℝ) 1; let pl := s2_dyadicPL
  obtain ⟨c0, qc, qs⟩ := s3_shifted_doubleSum_l2 hW
  obtain ⟨_, Tp, Tt⟩ := s5_closedTube_props (half_pos one_pos)
  set pt := P.real (s5_closedTube (1 / 2))
  have o7 : 0 < pt := toReal_pos Tp.ne' (measure_ne_top _ _)
  obtain ⟨q, _, tl⟩ := s5b_2 2 (lt_min (show (0 : ℝ) < 1 / 4 by norm_num)
    (show 0 < η / 2 * pt by positivity))
  set τ : ℝ := 1 / 2 ^ q; have t0 : 0 < τ := by positivity
  have t4 : τ ≤ 1 / 4 := tl.le.trans (min_le_left _ _)
  set q0 := pt / 2; have qq : 0 < q0 := half_pos o7; set σ : ℝ := if 0 < lm then -1 else 1
  have s2 : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have sl : lm * -σ = |lm| := by
    dsimp only [σ]; split_ifs with h
    · simp [abs_of_pos h]
    · simp [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) zl)]
  let Xn := fun (n : ℕ) w => lm * D W W' n w
  have Xl (n) : MemLp (Xn n) 2 P :=
    (by simpa [add_zero, sub_self, mul_zero] using (qs n 0 0 1
      le_rfl rfl rfl fun _ _ _ _ => by simp [euclidDist]).2.2.1.1 :
      MemLp (D W W' n) 2 P).const_mul lm
  have m4 : Tendsto (fun n => ∫ w, (Xn n w - lm * Ir w) ^ 2 ∂P) atTop (nhds 0) := by
    simpa [Xn, ← integral_const_mul, ← mul_sub, mul_pow] using hI.2.const_mul (lm ^ 2)
  refine s5b_6 qq fun B => ?_
  set Kc := 2 + 1 / τ + (3 * |lm| * sqrt c0 + 2 / τ + 4) / sqrt (q0 / 2) + |B| + 1
  set R := max 8 (exp (2 * Kc / |lm|)); have hR : 8 ≤ R := le_max_left _ _
  have lr : 1 + log (4 * R) ≤ R := by
    rw [show 4 * R = R / 2 * 2 ^ 3 by ring, log_mul (by linarith) (by norm_num), log_pow]
    push_cast; linarith [log_le_sub_one_of_pos (show 0 < R / 2 by linarith),
      log_le_sub_one_of_pos two_pos]
  let g := s5b_9 τ R 1 (-1); let g' := s5b_9 τ R σ 1
  have g5 : g 0 = (0, 0) := by simp [g, s5b_9, t0.le]
  have z8 : g' 0 = (0, 0) := by simp [g', s5b_9, t0.le]
  obtain ⟨n6, pg, n5, eg⟩ := s5b_e q (show 0 < R by linarith) (one_pow 2) neg_one_sq
  obtain ⟨n7, n8, n4, n9⟩ := s5b_e q (show 0 < R by linarith) s2 (one_pow 2)
  obtain ⟨T, G, E, e3, z9, Tm, hG, sf, GE, cm, ac⟩ := s2_canon_cm_shift q g g' g5 z8
  have El : E ≤ (2 / τ + 2) * R ^ 2 := by
    rw [z9]; dsimp only [g, g', τ] at eg n9 ⊢
    simp_rw [sum_add_distrib, mul_add] at eg n9 ⊢; linarith
  let gm := pl q g; let g4 := pl q g'
  obtain ⟨S, Sm, Sg, Ss, Jl⟩ := s5_small_ilt_event hJ (half_pos one_pos)
    one_pos (half_le_self zero_le_one)
    t0 (by linarith) hη (tl.le.trans (min_le_right _ _)) (s2_dyadicPL_continuous q g)
    (s2_dyadicPL_continuous q g') (fun s hs t ht h => by
      have q1 : s2_dyadicPL q g s = g s := (pg s hs).1; rw [q1, show _ = g' t from (n8 t ht).1]
      have p := div_nonneg hs.1 t0.le; have q' := div_nonneg ht.1 t0.le
      have a : (g s).2 ≤ 0 := by
        dsimp only [g, s5b_9]
        split_ifs <;> [exact mul_nonpos_of_nonpos_of_nonneg (by linarith) p; linarith]
      have b : 0 ≤ (g' t).2 := by
        dsimp only [g', s5b_9]; split_ifs <;> [exact mul_nonneg (by linarith) q'; linarith]
      refine (show 3 * 1 ≤ R by linarith).trans (le_trans ?_ (s5_coord_le_euclidDist _ _).2)
      have : (g s).2 - (g' t).2 ≤ -R := by
        rcases h with h | h
        · rw [show g s = _ from n6 s h.le]; dsimp only; linarith
        · rw [show g' t = _ from n7 t h.le]; dsimp only; linarith
      rw [abs_of_nonpos (by linarith)]; linarith) Tm sf ac
  have Sp : ofReal q0 ≤ P S := by
    dsimp only [q0, pt, Measure.real]
    rwa [ofReal_div_of_pos two_pos, ofReal_toReal (measure_ne_top _ _), ofReal_ofNat]
  have Bl : ∀ s ∈ I1, ∀ t ∈ I1, euclidDist (gm s) (g4 t) ≤ 4 * R := fun s hs t ht => by
    obtain ⟨e1, a1, a2⟩ := pg s hs; obtain ⟨e2, b1, b2⟩ := n8 t ht
    rw [show gm s = g s from e1, show g4 t = g' t from e2]; linarith [
      s5_euclidDist_le_add (g s) (g' t), abs_sub (g s).1 (g' t).1, abs_sub (g s).2 (g' t).2]
  set V := (3 * |lm| * sqrt c0 * R ^ 2) ^ 2; set Md := |lm| / 2 * R ^ 2 * log R
  let Wg := fun s (w : CanonOmega) => ((W s w).1 + (gm s).1, (W s w).2 + (gm s).2)
  let W2 := fun t (w : CanonOmega) => ((W' t w).1 + (g4 t).1, (W' t w).2 + (g4 t).2)
  let ds := fun (n : ℕ) w => ∑ j ∈ range (2 ^ n), ∑ k ∈ range (2 ^ n),
    logInv (Wg (j / 2 ^ n) w) (W2 (k / 2 ^ n) w) *
      ((gm (((j : ℝ) + 1) / 2 ^ n)).1 - (gm (j / 2 ^ n)).1) *
      ((g4 (((k : ℝ) + 1) / 2 ^ n)).1 - (g4 (k / 2 ^ n)).1)
  let Rn := fun n w => lm * (D Wg W2 n w - ds n w)
  refine ⟨_, ?_, s5_cm_seq_lower_bound (hI.1.const_mul lm) hJ.1 Xl m4 e3 Tm hG GE cm ac Sm qq
    Sp Jl (V := V) (Mdet := Md) (Mn := fun _ => Md) (Rn := Rn) (sq_nonneg _)
    (Eventually.of_forall fun _ => by linarith) (eventually_atTop.mpr ⟨q, fun n hn => ?_⟩)⟩
  · have kg : Kc ≤ |lm| / 2 * log R := by
      have := log_le_log (exp_pos _) (le_max_right 8 (exp (2 * Kc / |lm|)))
      rw [log_exp, div_le_iff₀ hla] at this; linarith
    have R1 : 1 ≤ R ^ 2 := by nlinarith
    set v := 3 * |lm| * sqrt c0 * R ^ 2; have vp : 0 ≤ v := by positivity
    have sV : sqrt (V + 1) ≤ v + 1 := sqrt_sq (show 0 ≤ v + 1 by linarith) ▸
      sqrt_le_sqrt (by rw [add_sq, one_pow]; dsimp only [V, v]; linarith)
    have ep : 0 ≤ 2 / τ := by positivity
    have sE : sqrt (E + 1) ≤ (2 / τ + 3) * R ^ 2 :=
      sqrt_sq (show 0 ≤ (2 / τ + 3) * R ^ 2 by positivity) ▸ sqrt_le_sqrt
      ((show E + 1 ≤ (2 / τ + 3) * R ^ 2 by linarith).trans
        (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) R1) two_ne_zero))
    have : (sqrt (V + 1) + sqrt (E + 1)) / sqrt (q0 / 2) ≤
        (3 * |lm| * sqrt c0 + 2 / τ + 4) / sqrt (q0 / 2) * R ^ 2 := by
      rw [div_mul_eq_mul_div]; exact s5b_o (by dsimp only [v] at sV; linarith) (sqrt_nonneg _)
    have hm := s5b_n kg (sq_nonneg R)
    have := le_mul_of_one_le_right (show 0 ≤ 2 + |B| by positivity) R1
    rw [mul_right_comm (|lm| / 2)] at hm; dsimp only [Kc, Md] at hm ⊢
    linarith [le_abs_self B, show (2 / τ + 2) * R ^ 2 = 2 * ((1 / τ + 1) * R ^ 2) by ring]
  · have n2 : (0 : ℝ) < 2 ^ n := by positivity
    set k0 := 2 ^ (n - q)
    have Kl : k0 ≤ 2 ^ n := Nat.pow_le_pow_right two_pos (by omega)
    have Kq : (k0 : ℝ) / 2 ^ n = τ := s5b_3 hn
    have sh := (qs n gm g4 (4 * R) (by linarith) ((pg 0 ⟨le_rfl, zero_le_one⟩).1.trans g5)
      ((n8 0 ⟨le_rfl, zero_le_one⟩).1.trans z8) Bl).2.2.1
    have fe1 := (s5_dyadicPL_fine_energy hn g5 Prod.fst (Or.inl rfl)).trans_le n5
    have fe2 := (s5_dyadicPL_fine_energy hn z8 Prod.fst (Or.inl rfl)).trans_le n4
    have h9 : (1 + log (4 * R)) ^ 2 * (1 + R ^ 2 + R ^ 2) ≤ 9 * R ^ 4 := (mul_le_mul
      (pow_le_pow_left₀ (by have := log_nonneg (by linarith : (1 : ℝ) ≤ 4 * R); linarith) lr 2)
      (show _ ≤ 9 * R ^ 2 by nlinarith) (by positivity) (sq_nonneg R)).trans_eq (by ring)
    have Ri : ∫ w, Rn n w ^ 2 ∂P ≤ V := by
      dsimp only [Rn]; simp_rw [mul_pow]; rw [integral_const_mul]
      exact (s5b_m (sh.2.trans ((s5b_m (by linarith) (by positivity)).trans
          ((mul_assoc c0 _ _).trans_le
          (s5b_m h9 qc.le)))) (sq_nonneg lm)).trans_eq
        (by dsimp only [V]; rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_sqrt qc.le]; ring)
    refine ⟨sh.1.const_mul lm, Ri, sf.mono fun w hω hS => ?_⟩
    have o9 := Tt w (Ss hS); have ic : ∀ {c s : ℝ}, let f := s5b_9 τ R c s
        (∀ u ∈ I1, pl q f u = f u) →
        (∀ u ≥ τ, f u = (c * R * (u - τ), s * R)) → ∀ j : ℕ, j < 2 ^ n →
        (pl q f (((j : ℝ) + 1) / 2 ^ n)).1 - (pl q f (j / 2 ^ n)).1 =
          if j < k0 then 0 else c * R / 2 ^ n := fun o7 hh j hj => by
      have b := s5b_1 (j := j + 1) hj; push_cast at b
      rw [o7 _ b, o7 _ (s5b_1 hj.le)]; split_ifs with h
      · have bt : ((j : ℝ) + 1) / 2 ^ n ≤ τ :=
          by simpa only [Nat.cast_succ] using (s5b_l (a := j + 1) h).trans_eq Kq
        rw [s5b_9, s5b_9, if_pos bt, if_pos ((s5b_o (by linarith) n2.le).trans bt), sub_self]
      · have n3 : τ ≤ (j : ℝ) / 2 ^ n :=
          Kq.symm.trans_le (s5b_l (not_lt.mp h))
        rw [hh _ n3, hh _ (n3.trans (s5b_o (by linarith) n2.le))]
        dsimp only; ring
    have ig := ic (fun u h => (pg u h).1) n6; have m3 := ic (fun u h => (n8 u h).1) n7
    have sp (f : ℕ → ℝ) (hf : ∀ i < k0, f i = 0) : ∑ i ∈ range (2 ^ n), f i =
        ∑ i ∈ Finset.Ico k0 (2 ^ n), f i := by
      rw [← sum_range_add_sum_Ico f Kl, sum_eq_zero fun i h => hf i (mem_range.mp h), zero_add]
    set d := R / 2 ^ n; have dl : Md ≤ lm * ds n w := by
      dsimp only [ds]; rw [mul_sum, sp _ fun j hj => by
        rw [sum_eq_zero fun _ _ => by rw [ig j (hj.trans_le Kl), if_pos hj]; ring, mul_zero]]
      refine le_trans (b := ∑ _j ∈ Finset.Ico k0 (2 ^ n), ∑ _k ∈ Finset.Ico k0 (2 ^ n),
        |lm| * log R * d ^ 2) ?_ (sum_le_sum fun j hj => by
        obtain ⟨j1, j2⟩ := Finset.mem_Ico.mp hj
        rw [mul_sum, sp _ fun k hk => by rw [m3 k (hk.trans_le Kl), if_pos hk]; ring]
        refine sum_le_sum fun k hk => ?_; obtain ⟨k1, k2⟩ := Finset.mem_Ico.mp hk
        rw [ig j j2, if_neg j1.not_gt, one_mul, m3 k k2, if_neg k1.not_gt]
        have z1 := (s5_coord_le_euclidDist _ (0, 0)).2.trans (o9 _ (s5b_1 j2.le)).1
        have z2 := (s5_coord_le_euclidDist _ (0, 0)).2.trans (o9 _ (s5b_1 k2.le)).2
        rw [sub_zero] at z1 z2
        have lg : log R ≤ -logInv (Wg (j / 2 ^ n) w) (W2 (k / 2 ^ n) w) := by
          rw [logInv, neg_neg]; refine log_le_log (by linarith)
            (le_trans ?_ (s5_coord_le_euclidDist _ _).2)
          have gτ {i : ℕ} (h : k0 ≤ i) : (1 : ℝ) / 2 ^ q ≤ i / 2 ^ n :=
            Kq.symm.trans_le (s5b_l h)
          have e1 := (pg _ (s5b_1 j2.le)).1.trans (n6 _ (gτ j1))
          have e2 := (n8 _ (s5b_1 k2.le)).1.trans (n7 _ (gτ k1))
          dsimp only [Wg, W2]; rw [show (gm _).2 = -R by rw [show gm _ = _ from e1]; ring,
            show (g4 _).2 = R by rw [show g4 _ = _ from e2]; ring]
          rw [abs_of_nonpos (by linarith [(abs_le.mp z1).2, (abs_le.mp z2).1])]
          linarith [(abs_le.mp z1).2, (abs_le.mp z2).1]
        exact (s5b_n (s5b_m lg hla.le) (sq_nonneg d)).trans_eq (by simp only [← sl, d]; ring))
      simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub Kl, Nat.cast_pow,
        Nat.cast_ofNat, (div_eq_iff n2.ne').mp Kq, d, Md]
      rw [show ((2 : ℝ) ^ n - τ * 2 ^ n) * ((2 ^ n - τ * 2 ^ n) *
        (|lm| * log R * (R / 2 ^ n) ^ 2)) =
        (1 - τ) ^ 2 * (|lm| * R ^ 2 * log R) by field_simp [n2.ne']]
      refine (show |lm| / 2 * R ^ 2 * log R = 1 / 2 * (|lm| * R ^ 2 * log R) by ring).trans_le
        (s5b_n (by rw [sub_sq, one_pow]; linarith [sq_nonneg τ])
          (mul_nonneg (mul_nonneg (abs_nonneg lm) (sq_nonneg R)) (log_nonneg (by linarith))))
    have hr : lm * D Wg W2 n w = Rn n w + lm * ds n w := by dsimp only [Rn]; ring
    dsimp only [Xn, D, W, W'] at hr ⊢
    rw [(s5b_7 logInv Wg W2 n hω).1, hr]; linarith [neg_abs_le (Rn n w)]

private theorem s5b_g {Ω1 Ω2 : Type*} [MeasurableSpace Ω1] [MeasurableSpace Ω2]
    {P1 : Measure Ω1} {P2 : Measure Ω2} {X1 J1 : Ω1 → ℝ} {X2 J2 : Ω2 → ℝ}
    (a1 : MemLp X1 2 P1) (b1 : MemLp J1 2 P1) (a2 : MemLp X2 2 P2) (b2 : MemLp J2 2 P2)
    (hl : P1.map (fun w => (X1 w, J1 w)) = P2.map (fun w => (X2 w, J2 w))) :
    (∀ l m, expMoment P1 X1 J1 l m = expMoment P2 X2 J2 l m) ∧
    ∀ l η, ∫⁻ w in {w | J1 w ≤ η}, ofReal (exp (l * X1 w)) ∂P1 =
      ∫⁻ w in {w | J2 w ≤ η}, ofReal (exp (l * X2 w)) ∂P2 := by
  have g (G : ℝ × ℝ → ENNReal) (hG : Measurable G) :
      ∫⁻ w, G (X1 w, J1 w) ∂P1 = ∫⁻ w, G (X2 w, J2 w) ∂P2 := by
    rw [← lintegral_map' hG.aemeasurable (a1.1.aemeasurable.prodMk b1.1.aemeasurable), hl,
      lintegral_map' hG.aemeasurable (a2.1.aemeasurable.prodMk b2.1.aemeasurable)]
  refine ⟨fun l m => g (fun p => ofReal (exp (l * p.1 - m * p.2))) (by fun_prop), fun l η => ?_⟩
  rw [← lintegral_indicator₀ (s := {w | J1 w ≤ η})
      (b1.1.aemeasurable.nullMeasurable measurableSet_Iic),
    ← lintegral_indicator₀ (s := {w | J2 w ≤ η})
      (b2.1.aemeasurable.nullMeasurable measurableSet_Iic)]
  exact g (indicator {p | p.2 ≤ η} fun p => ofReal (exp (l * p.1)))
    (Measurable.indicator (by fun_prop) (measurableSet_le measurable_snd measurable_const))

private theorem s5b_h {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X J : Ω → ℝ}
    {l η B : ℝ} {Φ : ℝ → ℝ} (h0 : ∀ᵐ w ∂P, 0 ≤ J w) (m5 : MemLp J 2 P)
    (hΦ : ∀ y ∈ Icc 0 η, Φ y ≤ B)
    (ht : ∫⁻ w in {w | J w ≤ η}, ofReal (exp (l * X w)) ∂P = ⊤) :
    ∫⁻ w, ofReal (exp (l * X w - Φ (J w))) ∂P = ⊤ := by
  refine top_unique ?_; rw [← mul_top (ofReal_pos.mpr (exp_pos (-B))).ne', ← ht,
    ← lintegral_indicator₀ (s := {w | J w ≤ η})
      (m5.1.aemeasurable.nullMeasurable measurableSet_Iic),
    ← lintegral_const_mul' _ _ ofReal_ne_top]
  refine lintegral_mono_ae (h0.mono fun w h1 => ?_); by_cases h : w ∈ {w | J w ≤ η}
  · rw [indicator_of_mem h, ← ofReal_mul (exp_pos _).le, ← exp_add]
    exact ofReal_le_ofReal (exp_le_exp.mpr (by linarith [hΦ _ ⟨h1, h⟩]))
  · rw [indicator_of_notMem h, mul_zero]; exact zero_le
end

/-- Canonical realization: on `CanonOmega = Fin 4 -> N -> R` there exist a probability measure `P`,
two independent standard planar Brownian motions `W` and `W'` on `[0, 1]`, their `L^2(P)` truncated
logarithmic double stochastic integral `I`, and their planar mutual intersection local time `J`. -/
theorem exists_indepPlanarBMs_with_integrals :
    ∃ (P : MeasureTheory.Measure CanonOmega) (W W' : ℝ → CanonOmega → ℝ × ℝ)
      (I J : CanonOmega → ℝ),
      IsIndepPlanarBMs W W' P ∧ IsDoubleLogIntegral W W' P I ∧
      IsIntersectionLocalTime W W' P J := by
  have h := s2_canon_isIndepPlanarBMs; exact (s3_exists_doubleLogIntegral h).elim fun I a =>
    (s3_exists_intersectionLocalTime h).elim fun J b => ⟨_, _, _, I, J, h, a, b⟩

/-- `L^2(P)` existence, almost-sure uniqueness, centering `E[I] = 0`, strict variance positivity
`0 < E[I^2]`, and the exact two-parameter Ito isometry for the truncated logarithmic double
stochastic integral `I = int_0^1 int_0^1 log_+(|W_s - W'_t|^{-1}) dW_{1, s} dW'_{1, t}`. -/
theorem doubleLogIntegral_exists_unique_and_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} (hW : IsIndepPlanarBMs W W' P) :
    (∃ I : Ω → ℝ, IsDoubleLogIntegral W W' P I) ∧
    ∀ I : Ω → ℝ, IsDoubleLogIntegral W W' P I →
      (∀ I' : Ω → ℝ, IsDoubleLogIntegral W W' P I' → I =ᵐ[P] I') ∧
      (∫ ω, I ω ∂P = 0) ∧ (0 < ∫ ω, (I ω) ^ 2 ∂P) ∧
      (∫ ω, (I ω) ^ 2 ∂P = ∫ s in Set.Icc (0 : ℝ) 1, ∫ t in Set.Icc (0 : ℝ) 1,
        ∫ ω, (logPlusInv (W s ω) (W' t ω)) ^ 2 ∂P) :=
  ⟨s3_exists_doubleLogIntegral hW, fun _ => s3_doubleLogIntegral_props hW⟩

/-- Mollified consistency: for every `eps in (0, 1 / 2)` the smoothly regularized double Ito
integral `I_eps = int_0^1 int_0^1 regLogPlusInv eps (W_s) (W'_t) dW_{1, s} dW'_{1, t}` exists in
`L^2(P)`, and `I_eps -> I` in `L^2(P)` as `eps -> 0+`. -/
theorem doubleLogIntegral_reg_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I) :
    (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∃ Iε : Ω → ℝ, IsDoubleKernelIntegral (regLogPlusInv ε) W W' P Iε) ∧
    (∀ Iε : ℝ → Ω → ℝ,
      (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), IsDoubleKernelIntegral (regLogPlusInv ε) W W' P (Iε ε)) →
      Filter.Tendsto (fun ε : ℝ => ∫ ω, (Iε ε ω - I ω) ^ 2 ∂P)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  refine ⟨fun ε h => ?_, s3_regLogPlusInv_tendsto hW hI⟩
  have p : 0 ≤ -Real.log ε := neg_nonneg.mpr (Real.log_nonpos h.1.le (by linarith [h.2]))
  refine s3_exists_regKernelIntegral hW (continuous_const.max ((Continuous.log (by fun_prop)
    fun _ => (Real.sqrt_pos.mpr (by have := h.1; positivity)).ne').neg)) ⟨_, p, fun z w => ?_⟩
  rw [abs_of_nonneg (le_max_left _ _)]; refine max_le p (neg_le_neg (Real.log_le_log h.1 ?_))
  exact (Real.sqrt_sq h.1.le).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_left
    (by positivity)))

/-- `L^2(P)` existence, almost-sure uniqueness, and exact first moment `E[J] = (log 2) / pi` for
the planar mutual intersection local time `J` of two independent planar Brownian motions on
`[0, 1]`. -/
theorem intersectionLocalTime_exists_unique_and_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} (hW : IsIndepPlanarBMs W W' P) :
    (∃ J : Ω → ℝ, IsIntersectionLocalTime W W' P J) ∧
    ∀ J : Ω → ℝ, IsIntersectionLocalTime W W' P J →
      (∀ J' : Ω → ℝ, IsIntersectionLocalTime W W' P J' → J =ᵐ[P] J') ∧
      (∫ ω, J ω ∂P = Real.log 2 / Real.pi) :=
  ⟨s3_exists_intersectionLocalTime hW, fun _ => s3_intersectionLocalTime_props hW⟩

/-- Realization invariance: the joint distribution of `(I, J)` and all joint exponential moments
`expMoment P I J lam mu` depend only on the joint Wiener law and not on the underlying probability
space or version of `(I, J)`. -/
theorem expMoment_invariance {Ω1 Ω2 : Type*} [MeasurableSpace Ω1] [MeasurableSpace Ω2]
    {P1 : MeasureTheory.Measure Ω1} {P2 : MeasureTheory.Measure Ω2}
    {W1 W1' : ℝ → Ω1 → ℝ × ℝ} {W2 W2' : ℝ → Ω2 → ℝ × ℝ}
    {I1 J1 : Ω1 → ℝ} {I2 J2 : Ω2 → ℝ}
    (hW1 : IsIndepPlanarBMs W1 W1' P1) (hI1 : IsDoubleLogIntegral W1 W1' P1 I1)
    (hJ1 : IsIntersectionLocalTime W1 W1' P1 J1)
    (hW2 : IsIndepPlanarBMs W2 W2' P2) (hI2 : IsDoubleLogIntegral W2 W2' P2 I2)
    (hJ2 : IsIntersectionLocalTime W2 W2' P2 J2) :
    P1.map (fun ω => (I1 ω, J1 ω)) = P2.map (fun ω => (I2 ω, J2 ω)) ∧
    ∀ lam mu : ℝ, expMoment P1 I1 J1 lam mu = expMoment P2 I2 J2 lam mu := by
  have h := s3_joint_law_eq hW1 hI1 hJ1 hW2 hI2 hJ2; exact ⟨h, (s5b_g hI1.1 hJ1.1 hI2.1
    hJ2.1 h).1⟩

/-- Universal small-`|lam|` exponential integrability: for every `lam : R` with
`|lam| < 1 / (3 * pi)` and every `mu >= 0`, `E[exp(lam * I - mu * J)] <= E[exp(lam * I)]` is
bounded by `smallLambdaBound lam < infinity`, and `exp(lam * I - mu * J)` is integrable. -/
theorem expMoment_lt_top_of_abs_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I)
    (hJ : IsIntersectionLocalTime W W' P J) {lam mu : ℝ}
    (hlam : |lam| < 1 / (3 * Real.pi)) (hmu : 0 ≤ mu) :
    expMoment P I J lam mu ≤ expMoment P I J lam 0 ∧
    expMoment P I J lam 0 ≤ ENNReal.ofReal (smallLambdaBound lam) ∧
    expMoment P I J lam mu < ⊤ ∧
    MeasureTheory.Integrable (fun ω => Real.exp (lam * I ω - mu * J ω)) P := by
  obtain ⟨a, b, c⟩ := s4_expMoment_le_bound hW hI hJ hlam hmu
  exact ⟨a, b, (a.trans b).trans_lt ENNReal.ofReal_lt_top, c⟩

/-- Explicit exponential upper tail for `|I|`: `P(|I| >= u) <= 4 * exp(-u / (4 * pi))` for every
`u >= 0`. -/
theorem doubleLogIntegral_abs_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I)
    {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ |I ω|} ≤ ENNReal.ofReal (4 * Real.exp (-u / (4 * Real.pi))) :=
  s4_abs_tail_le hW hI hu

/-- Quantitative bounds on the variational confocal-ellipse threshold:
`1 / (3 * pi) <= ellipseThreshold` (hence `0 < ellipseThreshold`) and
`ellipseThreshold < 71 / 20`. -/
theorem ellipseThreshold_bounds :
    0 < ellipseThreshold ∧ ellipseThreshold < 71 / 20 :=
  s1_ellipseThreshold_bounds

/-- Small-intersection-local-time exponential blow-up: for every `lam : R` with
`ellipseThreshold < |lam|` and every `eta > 0`, `E[exp(lam * I) * 1_{J <= eta}] = infinity`. -/
theorem lintegral_exp_small_intersection_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I)
    (hJ : IsIntersectionLocalTime W W' P J) {lam η : ℝ}
    (hlam : ellipseThreshold < |lam|) (hη : 0 < η) :
    ∫⁻ ω in {ω | J ω ≤ η}, ENNReal.ofReal (Real.exp (lam * I ω)) ∂P = ⊤ := by
  obtain ⟨_, ⟨q, hq, rfl⟩, hl⟩ := (csInf_lt_iff ⟨0, by
    rintro _ ⟨r, hr, rfl⟩; have := hr.1; unfold ellipseRatio; positivity⟩
    (⟨_, 1 / 2, by norm_num, rfl⟩ : (ellipseRatio '' _).Nonempty)).mp hlam
  obtain ⟨_, _, _, _, _, p, k, e, r, c, d, q, t, u, v, z, s, f, g, h, j⟩ :=
    s1_ellipse_arclength_pair hq (half_pos (sub_pos.mpr hl))
  have w := s2_canon_isIndepPlanarBMs; obtain ⟨Ic, a⟩ := s3_exists_doubleLogIntegral w
  obtain ⟨Jc, b⟩ := s3_exists_intersectionLocalTime w
  rw [(s5b_g hI.1 hJ.1 a.1 b.1 (s3_joint_law_eq hW hI hJ w a b)).2]
  refine s5b_8 false (abs_pos.mp (s1_ellipseThreshold_bounds.1.trans hlam)) hη p e
    ((div_lt_iff₀ k).mp (r.trans (by linarith))) c d q ⟨t, u, v, z⟩ s f g h
    (by simpa [mul_assoc] using j) (a.1.const_mul lam) b ?_
  simpa [dyadicDoubleLogSum, ← MeasureTheory.integral_const_mul, ← mul_sub, mul_pow] using
    a.2.const_mul (lam ^ 2)

/-- Nonlinear intersection-local-time non-rescue: for every `lam : R` with
`ellipseThreshold < |lam|`, every `eta > 0`, and every penalty `Phi : R -> R` bounded above on
`[0, eta]`, `E[exp(lam * I - Phi(J))] = infinity`. -/
theorem lintegral_exp_sub_penalty_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I)
    (hJ : IsIntersectionLocalTime W W' P J) {lam η B : ℝ} {Φ : ℝ → ℝ}
    (hlam : ellipseThreshold < |lam|) (hη : 0 < η)
    (hΦ : ∀ y ∈ Set.Icc (0 : ℝ) η, Φ y ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * I ω - Φ (J ω))) ∂P = ⊤ :=
  s5b_h hJ.2.1 hJ.1 hΦ (lintegral_exp_small_intersection_eq_top hW hI hJ hlam hη)

/-- Universal large-`|lam|` divergence for all `mu >= 0`: whenever `ellipseThreshold < |lam|`
(in particular whenever `71 / 20 <= |lam|`) and `mu >= 0`, `E[exp(lam * I - mu * J)] = infinity`;
no linear intersection-local-time damping `-mu * J` rescues exponential integrability. -/
theorem expMoment_eq_top_of_abs_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I)
    (hJ : IsIntersectionLocalTime W W' P J) {lam mu : ℝ}
    (hlam : ellipseThreshold < |lam|) (hmu : 0 ≤ mu) :
    expMoment P I J lam mu = ⊤ :=
  lintegral_exp_sub_penalty_eq_top hW hI hJ hlam one_pos fun _ h => by nlinarith [h.2]

/-- Explicit rational divergence threshold corollary: whenever `71 / 20 <= |lam|` and `mu >= 0`,
`E[exp(lam * I - mu * J)] = infinity`. -/
theorem expMoment_eq_top_of_ge_rational {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I)
    (hJ : IsIntersectionLocalTime W W' P J) {lam mu : ℝ}
    (hlam : 71 / 20 ≤ |lam|) (hmu : 0 ≤ mu) :
    expMoment P I J lam mu = ⊤ :=
  expMoment_eq_top_of_abs_gt hW hI hJ (s1_ellipseThreshold_bounds.2.trans_le hlam) hmu

/-- Sharp two-sided critical threshold curves: for every `mu >= 0`, the upper and lower critical
thresholds `lam_+(mu) = critLambda P I J mu` and `lam_-(mu) = critLambda P (-I) J mu` are
realization-invariant, nondecreasing on `[0, infinity)`, satisfy the uniform bounds
`1 / (3 * pi) <= lam_-(mu), lam_+(mu) <= ellipseThreshold < 71 / 20`, and separate exponential
integrability (`lam in (-lam_-(mu), lam_+(mu))`) from divergence
(`lam < -lam_-(mu)` or `lam > lam_+(mu)`). -/
theorem critLambda_phase_transition {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {I J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hI : IsDoubleLogIntegral W W' P I)
    (hJ : IsIntersectionLocalTime W W' P J) :
    MonotoneOn (critLambda P I J) (Set.Ici 0) ∧
    MonotoneOn (critLambda P (fun ω => -I ω) J) (Set.Ici 0) ∧
    (∀ {Ω2 : Type*} [MeasurableSpace Ω2] {P2 : MeasureTheory.Measure Ω2}
      {W2 W2' : ℝ → Ω2 → ℝ × ℝ} {I2 J2 : Ω2 → ℝ},
      IsIndepPlanarBMs W2 W2' P2 → IsDoubleLogIntegral W2 W2' P2 I2 →
      IsIntersectionLocalTime W2 W2' P2 J2 → ∀ mu : ℝ,
        critLambda P I J mu = critLambda P2 I2 J2 mu ∧
        critLambda P (fun ω => -I ω) J mu = critLambda P2 (fun ω => -I2 ω) J2 mu) ∧
    (∀ mu : ℝ, 0 ≤ mu →
      1 / (3 * Real.pi) ≤ critLambda P I J mu ∧ critLambda P I J mu ≤ ellipseThreshold ∧
      1 / (3 * Real.pi) ≤ critLambda P (fun ω => -I ω) J mu ∧
      critLambda P (fun ω => -I ω) J mu ≤ ellipseThreshold ∧
      (∀ lam : ℝ, -critLambda P (fun ω => -I ω) J mu < lam → lam < critLambda P I J mu →
        expMoment P I J lam mu < ⊤) ∧
      (∀ lam : ℝ, (lam < -critLambda P (fun ω => -I ω) J mu ∨ critLambda P I J mu < lam) →
        expMoment P I J lam mu = ⊤)) := by
  have := hW.1.1; set c0 := 1 / (3 * Real.pi); let em := expMoment P; let cl := critLambda P
  have hc0 : 0 < c0 := by have := Real.pi_pos; positivity
  have ng : ∀ r m, expMoment P (fun w => -I w) J r m = expMoment P I J (-r) m := fun _ _ =>
    congrArg _ (funext fun _ => by simp only [mul_neg, neg_mul])
  have sd : ∀ s : ℝ, |s| = 1 → let F : Ω → ℝ := fun w => s * I w
      MonotoneOn (cl F J) (Set.Ici 0) ∧ ∀ m ≥ 0,
        c0 ≤ cl F J m ∧ cl F J m ≤ ellipseThreshold ∧
        (∀ r ≥ 0, r < cl F J m → em F J r m < ⊤) ∧
        ∀ r > cl F J m, em F J r m = ⊤ := fun s hs => by
    intro F
    have fe : ∀ r m, expMoment P F J r m = em I J (r * s) m := fun _ _ =>
      congrArg _ (funext fun _ => by dsimp only [F]; rw [← mul_assoc])
    have up : ∀ {m r : ℝ}, 0 ≤ m → 0 ≤ r ∧ em F J r m < ⊤ → r ≤ ellipseThreshold :=
      fun hm hr => not_lt.mp fun h => hr.2.ne <| (fe _ _).trans <|
        expMoment_eq_top_of_abs_gt hW hI hJ (by rwa [abs_mul, hs, mul_one, abs_of_nonneg hr.1]) hm
    have bd : ∀ {m : ℝ}, 0 ≤ m → BddAbove _ := fun hm => ⟨_, fun _ => up hm⟩
    have ne : ∀ {m : ℝ}, 0 ≤ m → {r | 0 ≤ r ∧ em F J r m < ⊤}.Nonempty := fun {m} hm =>
      ⟨0, le_rfl, by rw [show em F J 0 m = _ from fe 0 m, zero_mul]; exact
        (expMoment_lt_top_of_abs_lt hW hI hJ (by rwa [abs_zero]) hm).2.2.1⟩
    refine ⟨fun a ha b hb _ => csSup_le_csSup (bd hb) (ne ha) fun r hr =>
      ⟨hr.1, (MeasureTheory.lintegral_mono_ae (hJ.2.1.mono fun _ _ =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith)))).trans_lt hr.2⟩,
      fun m hm => ?_⟩
    have lo : c0 ≤ cl F J m := le_of_forall_lt fun r hr => by
      set u := max 0 ((r + c0) / 2); have hu : 0 ≤ u := le_max_left _ _
      exact (lt_max_of_lt_right (by linarith)).trans_le (le_csSup (bd hm) ⟨hu, by
        rw [fe u m]; exact (expMoment_lt_top_of_abs_lt hW hI hJ
          (by rw [abs_mul, abs_of_nonneg hu, hs, mul_one]; exact max_lt hc0 (by linarith))
          hm).2.2.1⟩)
    refine ⟨lo, csSup_le (ne hm) fun _ => up hm, fun r _ hl => ?_, fun r hg =>
      not_ne_iff.mp fun h =>
        hg.not_ge (le_csSup (bd hm) ⟨(hc0.le.trans lo).trans hg.le, lt_top_iff_ne_top.mpr h⟩)⟩
    obtain ⟨r', p, _⟩ := exists_lt_of_lt_csSup (ne hm) hl; refine (MeasureTheory.lintegral_mono_ae
      (g := fun w => 1 + ENNReal.ofReal (Real.exp (r' * F w - m * J w))) (hJ.2.1.mono fun w _ => by
        by_cases hF : 0 ≤ F w
        · exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))).trans le_add_self
        · exact (ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith))).trans
            le_self_add)).trans_lt ?_
    simpa [MeasureTheory.lintegral_add_left measurable_const, ENNReal.add_lt_top, em, expMoment]
      using p.2
  have s1 := sd 1 (by norm_num); have s2 := sd (-1) (by norm_num)
  simp only [one_mul, neg_one_mul] at s1 s2
  refine ⟨s1.1, s2.1, @fun _ _ P2 _ _ I2 J2 a b c m => ?_, fun m hm => ?_⟩
  · have i := (expMoment_invariance hW hI hJ a b c).2
    exact ⟨congrArg sSup (Set.ext fun r => by simp [i r m]),
      congrArg sSup (Set.ext fun r => by
        have e : expMoment P2 (fun w => -I2 w) J2 r m = expMoment P2 I2 J2 (-r) m :=
          congrArg _ (funext fun _ => by simp only [mul_neg, neg_mul])
        change _ ∧ _ ↔ _ ∧ _; rw [ng r m, e, i (-r) m])⟩
  · obtain ⟨a, b, f1, d1⟩ := s1.2 m hm; obtain ⟨c, d, f2, d2⟩ := s2.2 m hm
    refine ⟨a, b, c, d, fun l hl hh => ?_, fun l h => h.elim
      (fun _ => by rw [← neg_neg l, ← ng (-l) m]; exact d2 (-l) (by linarith)) (d1 l)⟩
    by_cases h0 : 0 ≤ l
    · exact f1 l h0 hh
    · rw [← neg_neg l, ← ng (-l) m]; exact f2 (-l) (by linarith) (by linarith)

/-- Companion two-sided exponential-moment phase transition for the truncated planar mutual
Amperean Ito integral `Idot = (2 pi)^{-1} int_0^1 int_0^1 log_+(|W_s - W'_t|^{-1}) (dW_s . dW'_t)`:
`Idot` exists in `L^2(P)`, has finite exponential moments `E[exp(beta * Idot - mu * J)] < infinity`
for all `|beta| < 1 / 3` and `mu >= 0`, and diverges `E[exp(beta * Idot) 1_{J <= eta}] = infinity`
and `E[exp(beta * Idot - mu * J)] = infinity` for BOTH `beta > 4 * pi` and `beta < -4 * pi` across
all `eta > 0` and all `mu >= 0` (including the `-beta * J / 4` Amperean shift when `beta < -4 pi`).
-/
theorem mutualAmpereanIto_expMoment_transition {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hJ : IsIntersectionLocalTime W W' P J) :
    (∃ Idot : Ω → ℝ, IsMutualAmpereanIto W W' P Idot) ∧
    ∀ Idot : Ω → ℝ, IsMutualAmpereanIto W W' P Idot →
      (∀ β mu : ℝ, |β| < 1 / 3 → 0 ≤ mu → expMoment P Idot J β mu < ⊤) ∧
      (∀ β : ℝ, 4 * Real.pi < |β| →
        (∀ η : ℝ, 0 < η →
          ∫⁻ ω in {ω | J ω ≤ η}, ENNReal.ofReal (Real.exp (β * Idot ω)) ∂P = ⊤) ∧
        (∀ mu : ℝ, 0 ≤ mu → expMoment P Idot J β mu = ⊤)) := by
  refine ⟨s3_exists_mutualAmpereanIto hW, fun F hF => ⟨fun β m hβ hm =>
    (s4_amperean_expMoment_le hW hF hJ hβ hm).trans_lt ENNReal.ofReal_lt_top, fun β hβ => ?_⟩⟩
  have p : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have ha : 2 < |β / (2 * Real.pi)| := by rw [abs_div, abs_of_pos p, lt_div_iff₀ p]; linarith
  have ht : ∀ η > 0, ∫⁻ w in {w | J w ≤ η}, ENNReal.ofReal (Real.exp (β * F w)) ∂P = ⊤ :=
    fun η hη => by
      obtain ⟨_, _, _, _, _, p, k, e, r, c, d, q, t, u, v, z, s, f, g, h, j⟩ :=
        s1_circle_amperean_pair (half_pos (sub_pos.mpr ha))
      have w := s2_canon_isIndepPlanarBMs; obtain ⟨Ic, a⟩ := s3_exists_mutualAmpereanIto w
      obtain ⟨Jc, b⟩ := s3_exists_intersectionLocalTime w
      rw [(s5b_g hF.1 hJ.1 a.1 b.1 (s3_joint_law_amperean_eq hW hF hJ w a b)).2]
      refine s5b_8 true (abs_pos.mp (by linarith)) hη p e
        ((div_lt_iff₀ k).mp (r.trans (by linarith))) c d q ⟨t, u, v, z⟩ s f g h j
        (a.1.const_mul β) b ?_
      simpa only [↓reduceIte, ← MeasureTheory.integral_const_mul, ← mul_sub, mul_pow,
        div_eq_mul_inv, mul_assoc, mul_zero] using a.2.const_mul (β ^ 2)
  exact ⟨ht, fun _ _ => s5b_h hJ.2.1 hJ.1 (fun _ h => by nlinarith [h.2]) (ht 1 one_pos)⟩

/-- Companion universal divergence for the untruncated logarithmic double integral
`Iraw = int_0^1 int_0^1 log(|W_s - W'_t|^{-1}) dW_{1, s} dW'_{1, t}`: `Iraw` exists in `L^2(P)`,
yet for EVERY `lam != 0` and EVERY `eta > 0` and `mu >= 0`,
`E[exp(lam * Iraw) 1_{J <= eta}] = infinity` and `E[exp(lam * Iraw - mu * J)] = infinity`, driven
by separated large-distance excursions where `-log |W_s - W'_t| -> -infinity`. -/
theorem doubleRawLogIntegral_expMoment_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {W W' : ℝ → Ω → ℝ × ℝ} {J : Ω → ℝ}
    (hW : IsIndepPlanarBMs W W' P) (hJ : IsIntersectionLocalTime W W' P J) :
    (∃ Iraw : Ω → ℝ, IsDoubleRawLogIntegral W W' P Iraw) ∧
    ∀ Iraw : Ω → ℝ, IsDoubleRawLogIntegral W W' P Iraw →
      ∀ lam : ℝ, lam ≠ 0 →
        (∀ η : ℝ, 0 < η →
          ∫⁻ ω in {ω | J ω ≤ η}, ENNReal.ofReal (Real.exp (lam * Iraw ω)) ∂P = ⊤) ∧
        (∀ mu : ℝ, 0 ≤ mu → expMoment P Iraw J lam mu = ⊤) := by
  refine ⟨s3_exists_doubleRawLogIntegral hW, fun F hF l hl => ?_⟩
  have ht : ∀ η > 0, ∫⁻ w in {w | J w ≤ η}, ENNReal.ofReal (Real.exp (l * F w)) ∂P = ⊤ :=
    fun η hη => by
      have w := s2_canon_isIndepPlanarBMs; obtain ⟨Ic, a⟩ := s3_exists_doubleRawLogIntegral w
      obtain ⟨Jc, b⟩ := s3_exists_intersectionLocalTime w
      rw [(s5b_g hF.1 hJ.1 a.1 b.1 (s3_joint_law_raw_eq hW hF hJ w a b)).2]
      exact s5b_f hl hη a b
  exact ⟨ht, fun _ _ => s5b_h hJ.2.1 hJ.1 (fun _ h => by nlinarith [h.2]) (ht 1 one_pos)⟩

/-- Main theorem resolving the open problem of `Isao` (August 15, 2024): independent planar
Brownian motions `W, W'` on `[0, 1]` together with `I` and `J` exist in `L^2(P)`, and there exist
strictly positive thresholds `0 < lam0 <= lam1` (explicitly `lam0 = 1 / (3 * pi)` and
`lam1 = ellipseThreshold < 71 / 20`) such that for every realization `(P, W, W', I, J)`,
`E[exp(lam * I - mu * J)] < infinity` whenever `lam != 0`, `|lam| < lam0`, and `mu >= 0`, whereas
`E[exp(lam * I - mu * J)] = infinity` whenever `|lam| > lam1` and `mu >= 0`. -/
theorem mo_476975 :
    (∃ (P : MeasureTheory.Measure (Fin 4 → ℕ → ℝ))
        (W W' : ℝ → (Fin 4 → ℕ → ℝ) → ℝ × ℝ)
        (I J : (Fin 4 → ℕ → ℝ) → ℝ),
      IsIndepPlanarBMs W W' P ∧
      IsDoubleLogIntegral W W' P I ∧
      IsIntersectionLocalTime W W' P J) ∧
    (∃ lam0 lam1 : ℝ, 0 < lam0 ∧ lam0 ≤ lam1 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
        (W W' : ℝ → Ω → ℝ × ℝ) (I J : Ω → ℝ),
        IsIndepPlanarBMs W W' P →
        IsDoubleLogIntegral W W' P I →
        IsIntersectionLocalTime W W' P J →
        (∀ lam mu : ℝ, lam ≠ 0 → |lam| < lam0 → 0 ≤ mu →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * I ω - mu * J ω)) ∂P < ⊤) ∧
        (∀ lam mu : ℝ, |lam| > lam1 → 0 ≤ mu →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * I ω - mu * J ω)) ∂P = ⊤)) := by
  obtain ⟨_, _, _, _, _, w, i, j⟩ := exists_indepPlanarBMs_with_integrals
  obtain ⟨h1, h2, _⟩ := (critLambda_phase_transition.{0, 0} w i j).2.2.2 0 le_rfl
  exact ⟨exists_indepPlanarBMs_with_integrals, _, _, by have := Real.pi_pos; positivity,
    h1.trans h2,
    fun _ _ _ _ _ a b c => ⟨fun _ _ _ h m => (expMoment_lt_top_of_abs_lt a b c h m).2.2.1,
      fun _ _ h m => expMoment_eq_top_of_abs_gt a b c h m⟩⟩

end Mathoverflow476975

theorem OMA.solution : type_of% @OMA.S_mo_476975.main := Mathoverflow476975.mo_476975
