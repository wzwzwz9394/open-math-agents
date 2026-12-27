-- Credit: @longvvy
import OMAReductions.R_finance_relative_arbitrage_eigenvalue_bound_R1

/-!
## Comparison by quadratic envelopes

Contract the first copy of K towards an interior point, with ratio t < 1.
For a positive gap choose b / a > 1 / t², and keep a and b small. Take
quadratic suprema f, g of a u* and -b v_* in the two copies. The maximum
of f(z) + g(z+s) - ‖s‖⁴ then occurs with the second contact interior.
The quartic term rules out zero slope by a direct lower test.

For fixed s, tilt the sum by small affine functions and a small quadratic.
On the resulting contact set each summand has two-sided quadratic bounds.
The tilt is a Lipschitz function of the contact point, with image containing
a ball. Rademacher applied to the first slope and the distance to this set,
followed by subdivision along lines, gives the needed second order expansion.
The upper bound for the sum gives the other test with opposite curvature.

In the limit the two Hessians are multiples t² / a and 1 / b of the same
matrix. Transport covariances by reflections and compare their trace costs.
The strict inequality between these two factors yields the contradiction.
-/

open OMA.S_finance_relative_arbitrage_eigenvalue_bound
open Set Filter Matrix
open scoped Topology RealInnerProductSpace ContDiff Matrix.Norms.Elementwise MatrixOrder NNReal

noncomputable section
namespace Comparison

private abbrev Vec (n : ℕ) := Fin n → ℝ
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n k : ℕ} {L : ℝ} {p : Vec n} {M : Mat n}

/- Second order expansion on a set of quadratic contacts. A differentiability
point of distance to the set gives approximations in every direction. -/
section Expansion
open MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Set E} {z : E} {f : E → ℝ} {P : E → E}

private lemma approxDir (hz : z ∈ S)
    (hd : DifferentiableAt ℝ (fun x => Metric.infDist x S) z)
    {h : ℕ → E} {v : E} (h0 : Tendsto h atTop (𝓝 0))
    (hne : ∀ i, h i ≠ 0) (hv : Tendsto (fun i => ‖h i‖⁻¹ • h i) atTop (𝓝 v))
    (a : ℝ) : ∃ d : ℕ → E, (∀ i, z + d i ∈ S) ∧ Tendsto d atTop (𝓝 0) ∧
      Tendsto (fun i => ‖h i‖⁻¹ • d i) atTop (𝓝 (a • v)) := by
  have hm : IsLocalMin (fun x => Metric.infDist x S) z :=
    Eventually.of_forall fun _ => (Metric.infDist_zero_of_mem hz).le.trans Metric.infDist_nonneg
  have ha : Tendsto (fun i => a • h i) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a)).smul h0
  have hb : Tendsto (fun i => ‖h i‖⁻¹ • a • h i) atTop (𝓝 (a • v)) := by
    simpa only [smul_comm a] using (tendsto_const_nhds (x := a)).smul hv
  have he : Tendsto (fun i => ‖h i‖⁻¹ * Metric.infDist (z + a • h i) S) atTop (𝓝 0) := by
    simpa [hm.fderiv_eq_zero, Metric.infDist_zero_of_mem hz] using (hd.hasFDerivAt.hasFDerivWithinAt (s := univ)).lim ha (Eventually.of_forall fun _ => mem_univ _) hb
  have ex (i : ℕ) : ∃ y ∈ S, dist (z + a • h i) y <
      Metric.infDist (z + a • h i) S + ‖h i‖ ^ 2 :=
    (Metric.infDist_lt_iff ⟨_, hz⟩).mp
      (lt_add_of_pos_right _ (sq_pos_of_pos (norm_pos_iff.mpr (hne i))))
  choose y hy hy' using ex
  let d := fun i => y i - z
  have hh : Tendsto (fun i => ‖h i‖) atTop (𝓝 0) := by simpa using h0.norm
  have herr : Tendsto (fun i => ‖h i‖⁻¹ • a • h i - ‖h i‖⁻¹ • d i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (show
        Tendsto (fun i => ‖h i‖⁻¹ * Metric.infDist (z + a • h i) S + ‖h i‖) atTop (𝓝 0)
        by simpa using he.add hh)
    have hi := norm_pos_iff.mpr (hne i)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hi.le),
      show a • h i - d i = z + a • h i - y i by unfold d; abel, ← dist_eq_norm]
    apply (mul_le_mul_of_nonneg_left (hy' i).le (inv_nonneg.mpr hi.le)).trans
    rw [mul_add, sq, ← mul_assoc, inv_mul_cancel₀ hi.ne', one_mul]
  have ht : Tendsto (fun i => ‖h i‖⁻¹ • d i) atTop (𝓝 (a • v)) := by
    simpa using hb.sub herr
  refine ⟨d, fun i => by simpa [d] using hy i, ?_, ht⟩
  simpa only [smul_inv_smul₀ (norm_ne_zero_iff.mpr (hne _)), zero_smul] using hh.smul ht



private def Touch (f : E → ℝ) (z p : E) : Prop :=
  ∀ w, |f w - f z - ⟪p, w - z⟫| ≤ 2 * ‖w - z‖ ^ 2

private lemma touch_diff {x p : E} (ht : Touch f x p) (u w : E) (c : ℝ) :
    |c ^ 2 * (f u - f w - ⟪p, u - w⟫)| ≤
      2 * ‖c • (u - x)‖ ^ 2 + 2 * ‖c • (w - x)‖ ^ 2 := by
  have he := abs_sub_le (f u - f x - ⟪p, u - x⟫) 0 (f w - f x - ⟪p, w - x⟫)
  rw [sub_zero, zero_sub, abs_neg, show f u - f x - ⟪p, u - x⟫ -
      (f w - f x - ⟪p, w - x⟫) = f u - f w - ⟪p, u - w⟫ by
        simp only [inner_sub_right]; ring] at he
  rw [abs_mul, abs_of_nonneg (sq_nonneg c), norm_smul, norm_smul, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs]
  apply (mul_le_mul_of_nonneg_left (he.trans (add_le_add (ht u) (ht w))) (sq_nonneg c)).trans
  exact le_of_eq (by ring)

private lemma subdivide (R : ℝ → ℕ → ℝ)
    (h : ∀ a b r : ℝ, (b-a)^2 < r → ∀ᶠ i in atTop, |R b i - R a i| < r)
    (a b : ℝ) : Tendsto (fun i => R b i - R a i) atTop (𝓝 0) := by
  have H (n : ℕ) (a b r : ℝ) (hr : (1/2:ℝ)^n * (b-a)^2 < r) :
      ∀ᶠ i in atTop, |R b i - R a i| < r := by
    induction n generalizing a b r with
    | zero => exact h _ _ _ (by simpa using hr)
    | succ n ih =>
      rw [pow_succ] at hr
      have ha := ih a ((a+b)/2) (r/2) (by linarith)
      have hb := ih ((a+b)/2) b (r/2) (by linarith)
      filter_upwards [ha, hb] with i hi hj
      linarith [abs_sub_le (R b i) (R ((a+b)/2) i) (R a i)]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const ((b-a)^2)
  obtain ⟨n, hn⟩ := (hl.eventually (gt_mem_nhds (by simpa using hε : 0 * (b-a)^2 < ε))).exists
  simpa [Real.dist_eq] using H n a b ε hn

private lemma expansion_seq (ht : ∀ x ∈ S, Touch f x (P x)) (hz : z ∈ S)
    (hd : DifferentiableAt ℝ (fun x => Metric.infDist x S) z)
    {D : E →L[ℝ] E} (hp : HasFDerivWithinAt P D S z)
    {h : ℕ → E} {v : E} (h0 : Tendsto h atTop (𝓝 0))
    (hne : ∀ i, h i ≠ 0) (hv : Tendsto (fun i => ‖h i‖⁻¹ • h i) atTop (𝓝 v))
    (hu : ‖v‖ = 1) :
    Tendsto (fun i => (‖h i‖⁻¹)^2 * (f (z+h i) - f z - ⟪P z,h i⟫)) atTop
      (𝓝 (⟪D v,v⟫ / 2)) := by
  let c := fun i => ‖h i‖⁻¹
  let R := fun (a : ℝ) i => c i ^ 2 * (f (z + a • h i) - f z - ⟪P z,a • h i⟫)
    - a^2 * ⟪D v,v⟫ / 2
  have step (a b r : ℝ) (hr : (b-a)^2 < r) : ∀ᶠ i in atTop, |R b i - R a i| < r := by
    let m := (a+b)/2
    obtain ⟨d, hdS, hd0, hdv⟩ := approxDir hz hd h0 hne hv m
    have ha (t : ℝ) : Tendsto (fun i => c i • t • h i) atTop (𝓝 (t • v)) := by
      simpa only [smul_comm t] using (tendsto_const_nhds (x := t)).smul hv
    have hb (t : ℝ) : Tendsto (fun i => 2 * ‖c i • ((z + t • h i) - (z + d i))‖ ^ 2)
        atTop (𝓝 (2 * (t-m)^2)) := by
      simpa only [add_sub_add_left_eq_sub, smul_sub, ← sub_smul, norm_smul,
        Real.norm_eq_abs, hu, mul_one, sq_abs] using
        (((ha t).sub hdv).norm.pow 2).const_mul 2
    let e := fun i => ⟪c i • (P (z + d i) - P z), c i • b • h i - c i • a • h i⟫ -
      (b^2 - a^2) * ⟪D v,v⟫ / 2
    have he : Tendsto e atTop (𝓝 0) := by
      have hl := ((hp.lim hd0 (Eventually.of_forall hdS) hdv).inner (𝕜 := ℝ)
        ((ha b).sub (ha a))).sub_const ((b^2-a^2)*⟪D v,v⟫/2)
      rw [map_smul, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, show m * (b * ⟪D v,v⟫ - a * ⟪D v,v⟫) -
          (b^2-a^2)*⟪D v,v⟫/2 = 0 by unfold m; ring] at hl
      exact hl
    have hl := ((hb b).add (hb a)).add he.abs
    have hr' : 2*(b-m)^2 + 2*(a-m)^2 + |(0:ℝ)| < r := by
      rw [abs_zero]; unfold m; linarith
    filter_upwards [hl.eventually (gt_mem_nhds hr')] with i hi
    have hh := touch_diff (ht _ (hdS i)) (z + b • h i) (z + a • h i) (c i)
    apply lt_of_le_of_lt _ hi
    refine le_trans ?_ (add_le_add hh (le_refl |e i|))
    rw [show R b i - R a i = c i ^ 2 * (f (z + b • h i) - f (z + a • h i) -
        ⟪P (z + d i), z + b • h i - (z + a • h i)⟫) + e i by
      unfold R e
      simp only [inner_sub_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, inner_sub_left]
      ring]
    exact abs_add_le ..
  have hl := (subdivide R step 0 1).add_const (⟪D v,v⟫ / 2)
  simpa [R, c] using hl


private lemma expansion [FiniteDimensional ℝ E] (ht : ∀ x ∈ S, Touch f x (P x)) (hz : z ∈ S)
    (hd : DifferentiableAt ℝ (fun x => Metric.infDist x S) z)
    {D : E →L[ℝ] E} (hp : HasFDerivWithinAt P D S z)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (0:E), |f (z+h) - f z - ⟪P z,h⟫ - ⟪D h,h⟫ / 2| ≤ ε * ‖h‖^2 := by
  by_contra hbad
  obtain ⟨u,hu,hb⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  have hn (i) : u i ≠ 0 := by
    intro he
    simpa [he] using hb i
  have hs (i) : ‖u i‖⁻¹ • u i ∈ Metric.sphere (0:E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn i))
  obtain ⟨v,hv,φ,hφ,hlim⟩ := (isCompact_sphere _ _).tendsto_subseq hs
  rw [Metric.mem_sphere, dist_zero_right] at hv
  let h := u ∘ φ
  have hl := expansion_seq ht hz hd hp (hu.comp hφ.tendsto_atTop) (fun i => hn (φ i)) hlim hv
  have hl' := ((D.continuous.tendsto _ |>.comp hlim).inner (𝕜 := ℝ) hlim).div_const 2
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp (hl.sub hl') ε hε).exists
  change dist ((‖h i‖⁻¹)^2 * (f (z+h i) - f z - ⟪P z,h i⟫) -
    ⟪D (‖h i‖⁻¹ • h i), ‖h i‖⁻¹ • h i⟫ / 2) (_ - _) < ε at hi
  rw [sub_self, dist_zero_right, Real.norm_eq_abs, map_smul, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, ← sq, mul_div_assoc, ← mul_sub, abs_mul,
    abs_of_nonneg (sq_nonneg _), inv_pow, inv_mul_lt_iff₀ (sq_pos_of_pos
      (norm_pos_iff.mpr (show h i ≠ 0 from hn _))), mul_comm] at hi
  exact hb (φ i) hi.le

private lemma touch_lip {x y p q : E} (hx : Touch f x p) (hy : Touch f y q) :
    ‖p-q‖ ≤ 12 * ‖x-y‖ := by
  by_cases he : p-q = 0
  · rw [he, norm_zero]; positivity
  let s := ‖x-y‖ / ‖p-q‖
  have aux (w : E) : ⟪p-q,w⟫ ≤ 2*‖x-y‖^2 + 2*‖w‖^2 + 2*(‖x-y‖+‖w‖)^2 := by
    have ha := (abs_le.mp (hx (x+w))).1
    have hb := (abs_le.mp (hy (x+w))).2
    have hc := (abs_le.mp (hy x)).1
    rw [add_sub_cancel_left] at ha
    rw [show x+w-y = x-y+w by abel, inner_add_right] at hb
    rw [inner_sub_left]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x-y) w) 2
    linarith
  have hp := norm_pos_iff.mpr he
  have ha := aux (s • (p-q))
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg (by dsimp [s]; positivity : 0 ≤ s),
    sq, ← mul_assoc, show s * ‖p-q‖ = ‖x-y‖ from div_mul_cancel₀ _ hp.ne'] at ha
  by_cases hxy : x-y = 0
  · have h := aux ((1/8:ℝ) • (p-q))
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8), hxy, norm_zero] at h
    nlinarith
  exact le_of_mul_le_mul_left (by linarith) (norm_pos_iff.mpr hxy)

private lemma deriv_bound (ht : ∀ x ∈ S, Touch f x (P x)) (hz : z ∈ S)
    (hd : DifferentiableAt ℝ (fun x => Metric.infDist x S) z)
    {D : E →L[ℝ] E} (hp : HasFDerivWithinAt P D S z) : ‖D‖ ≤ 12 := by
  apply D.opNorm_le_bound (by norm_num)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let t := fun i : ℕ => ((i:ℝ)+1)⁻¹
  have ht0 : Tendsto t atTop (𝓝 0) := by
    simpa only [t, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hpos (i) : 0 < t i := by unfold t; positivity
  let h := fun i => t i • v
  have h0 : Tendsto h atTop (𝓝 0) := by simpa [h] using ht0.smul_const v
  have hn (i) : h i ≠ 0 := smul_ne_zero (hpos i).ne' hv
  have hl : Tendsto (fun i => ‖h i‖⁻¹ • h i) atTop (𝓝 (‖v‖⁻¹ • v)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards with i
    simp only [h, norm_smul, Real.norm_of_nonneg (hpos i).le, smul_smul,
      _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ (hpos i).ne', mul_one]
  obtain ⟨d,hs,hd0,hdv⟩ := approxDir hz hd h0 hn hl ‖v‖
  rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hv)] at hdv
  apply le_of_tendsto_of_tendsto (hp.lim hd0 (Eventually.of_forall hs) hdv).norm
    (hdv.norm.const_mul 12)
  filter_upwards with i
  simp only [norm_smul]
  rw [mul_left_comm (12:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa using touch_lip (ht _ (hs i)) (ht _ hz)

private lemma regular [FiniteDimensional ℝ E] {b : E → E} {C : ℝ≥0}
    (ht : ∀ x ∈ S, Touch f x (P x)) (hb : LipschitzOnWith C b S)
    (ho : (interior (b '' S)).Nonempty) :
    ∃ z ∈ S, ∃ D : E →L[ℝ] E, ‖D‖ ≤ 12 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h in 𝓝 (0:E), |f (z+h) - f z - ⟪P z,h⟫ - ⟪D h,h⟫ / 2| ≤ ε * ‖h‖^2 := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := μH[Module.finrank ℝ E]
  have hn : μ S ≠ 0 := by
    intro he
    have hu := hb.hausdorffMeasure_image_le (d := (Module.finrank ℝ E : ℝ)) (by positivity)
    change μ (b '' S) ≤ _ * μ S at hu
    rw [he, mul_zero] at hu
    exact (isOpen_interior.measure_pos μ ho).not_ge
      ((measure_mono interior_subset).trans hu)
  have hp : LipschitzOnWith 12 P S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    simpa using touch_lip (ht x hx) (ht y hy)
  by_contra hf
  apply hn
  apply measure_mono_null _ (ae_iff.mp ((hp.ae_differentiableWithinAt_of_mem (μ := μ)).and
    ((Metric.lipschitz_infDist_pt S).ae_differentiableAt (μ := μ))))
  intro x hx h
  exact hf ⟨x,hx,_,deriv_bound ht hx h.2 (h.1 hx).hasFDerivWithinAt,fun _ he => expansion ht hx h.2 (h.1 hx).hasFDerivWithinAt he⟩

end Expansion


section Doubling
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f g : E → ℝ} {z p q : E}

private def Support (f : E → ℝ) (z p : E) : Prop :=
  ∀ w, ⟪p,w-z⟫ - ‖w-z‖^2 / 2 ≤ f w - f z

private def AtPair (f g : E → ℝ) (z p q : E) (e : ℝ) : Prop :=
  Support f z p ∧ Support g z q ∧
    ∀ w, f w + g w - (f z + g z) ≤ ⟪p+q,w-z⟫ + e * ‖w-z‖^2

private lemma pair_touch {e : ℝ} (h : AtPair f g z p q e) (he : e ≤ 1) :
    Touch f z p ∧ Touch g z q := by
  have aux (w : E) := h.2.2 w
  constructor <;> intro w <;>
    have hu := aux w <;> rw [inner_add_left] at hu <;>
    have ha := h.1 w <;> have hb := h.2.1 w <;>
    have hc := mul_le_mul_of_nonneg_right he (sq_nonneg ‖w-z‖) <;>
    apply abs_le.mpr <;> constructor <;> linarith [sq_nonneg ‖w-z‖]

private lemma pair_of_max {b : E} {e : ℝ} (he' : e ≤ 1)
    (hp : Support f z p) (hq : Support g z q)
    (hm : ∀ w, f w + g w - (f z + g z) ≤ ⟪b,w-z⟫ + e * ‖w-z‖^2) :
    p + q = b ∧ AtPair f g z p q e := by
  have aux (h : E) : ⟪p+q-b,h⟫ ≤ 2 * ‖h‖^2 := by
    have h₁ := hp (z+h)
    have h₂ := hq (z+h)
    have h₃ := hm (z+h)
    rw [add_sub_cancel_left] at h₁ h₂ h₃
    rw [inner_sub_left, inner_add_left]
    linarith [mul_le_mul_of_nonneg_right he' (sq_nonneg ‖h‖)]
  have h := aux ((1/4 : ℝ) • (p+q-b))
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)] at h
  have heq : p+q = b := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  exact ⟨heq, hp, hq, heq.symm ▸ hm⟩

private lemma tilt [FiniteDimensional ℝ E] (hc : Continuous (fun w => f w + g w))
    (hm : ∀ w, f w + g w ≤ f z + g z)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 1) {b : E} (hb : ‖b‖ < e^2) :
    ∃ x, ‖x-z‖ ≤ e ∧ ∀ w, f w + g w - (f x + g x) ≤
      ⟪b + (2*e) • (x-z),w-x⟫ + e * ‖w-x‖^2 := by
  let F := fun w => f w + g w - ⟪b,w-z⟫ - e * ‖w-z‖^2
  have hF : Continuous F := (hc.sub (by fun_prop)).sub (by fun_prop)
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall z 1).exists_isMaxOn
    ⟨z, Metric.mem_closedBall_self zero_le_one⟩ hF.continuousOn
  have h0 := isMaxOn_iff.mp hmax z (Metric.mem_closedBall_self zero_le_one)
  have aux (w : E) (hw : e < ‖w-z‖) : F w < F z := by
    have hi := abs_real_inner_le_norm b (w-z)
    have hd : ‖b‖ < e * ‖w-z‖ := hb.trans (by rw [sq]; gcongr)
    have h' := mul_lt_mul_of_pos_right hd (he.trans hw)
    simp only [F, sub_self, inner_zero_right, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
    linarith [hm w, (abs_le.mp hi).1]
  have hx' : ‖x-z‖ ≤ e := le_of_not_gt fun h => (aux x h).not_ge h0
  refine ⟨x,hx',fun w => ?_⟩
  have hw : F w ≤ F x := by
    by_cases h : w ∈ Metric.closedBall z 1
    · exact isMaxOn_iff.mp hmax w h
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h
      exact (aux w (he'.trans_lt h)).le.trans h0
  unfold F at hw
  rw [show w-z = (w-x)+(x-z) by abel, norm_add_sq_real, inner_add_right] at hw
  rw [inner_add_left, real_inner_smul_left, real_inner_comm (w-x) (x-z)]
  linarith

private lemma jets [FiniteDimensional ℝ E] (hc : Continuous (fun w => f w + g w))
    (hf : ∀ w, ∃ r, Support f w r) (hg : ∀ w, ∃ r, Support g w r)
    (hm : ∀ w, f w + g w ≤ f z + g z)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 1) :
    ∃ x p q, ‖x-z‖ ≤ e ∧ AtPair f g x p q e ∧
      ∃ D : E →L[ℝ] E, ‖D‖ ≤ 12 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h in 𝓝 (0:E), |f (x+h) - f x - ⟪p,h⟫ - ⟪D h,h⟫ / 2| ≤ ε * ‖h‖^2 := by
  choose P hP using hf
  choose Q hQ using hg
  let S := {x | ‖x-z‖ ≤ e ∧ AtPair f g x (P x) (Q x) e}
  let B := fun x => P x + Q x - (2*e) • (x-z)
  have ht (x) (hx : x ∈ S) := pair_touch hx.2 he'
  have hB : LipschitzOnWith 26 B S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    have hb : B x - B y = (P x - P y) + (Q x - Q y) - (2*e) • (x-y) := by
      unfold B; rw [smul_sub, smul_sub, smul_sub]; abel
    rw [hb]
    refine (norm_sub_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*e)]
    norm_num
    linarith [touch_lip (ht x hx).1 (ht y hy).1, touch_lip (ht x hx).2 (ht y hy).2,
      mul_le_mul_of_nonneg_right he' (norm_nonneg (x-y))]
  have ho : (interior (B '' S)).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨e^2, by positivity, ?_⟩)⟩
    intro b hb
    rw [Metric.mem_ball, dist_zero_right] at hb
    obtain ⟨x,hx,hm'⟩ := tilt hc hm he he' hb
    obtain ⟨heq,ha⟩ := pair_of_max he' (hP x) (hQ x) hm'
    exact ⟨x, ⟨hx,ha⟩, by unfold B; rw [heq, add_sub_cancel_right]⟩
  obtain ⟨x,hx,h⟩ := regular (fun x hx => (ht x hx).1) hB ho
  exact ⟨x,P x,Q x,hx.1,hx.2,h⟩
end Doubling


section Envelope
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : Type} {K : Set A} {u : A → ℝ} {X : A → E} {f : E → ℝ}

private def Peaks (K : Set A) (u : A → ℝ) (X : A → E) (f : E → ℝ) : Prop :=
  ∀ z, (∀ x ∈ K, u x - ‖X x - z‖^2 / 2 ≤ f z) ∧
    ∃ x ∈ K, f z = u x - ‖X x - z‖^2 / 2

omit [InnerProductSpace ℝ E] in
private lemma makePeaks [TopologicalSpace A] (hk : IsCompact K) (hne : K.Nonempty) (hu : UpperSemicontinuousOn u K)
    (hX : Continuous X) : ∃ f, Peaks K u X f := by
  have h (z : E) : UpperSemicontinuousOn (fun x => u x - ‖X x - z‖^2 / 2) K := by
    simp only [sub_eq_add_neg]
    exact hu.add (show Continuous (fun x => -(‖X x + -z‖^2 / 2)) by
      fun_prop).continuousOn.upperSemicontinuousOn
  choose x hx hm using fun z => (h z).exists_isMaxOn hne hk
  exact ⟨fun z => u (x z) - ‖X (x z) - z‖^2 / 2, fun z =>
    ⟨isMaxOn_iff.mp (hm z), x z,hx z,rfl⟩⟩

private lemma peak_support (hf : Peaks K u X f) {x} (hx : x ∈ K) {z : E}
    (he : f z = u x - ‖X x - z‖^2 / 2) : Support f z (X x - z) := by
  intro w
  have h := (hf w).1 x hx
  rw [show X x - w = X x - z - (w-z) by abel, norm_sub_sq_real] at h
  linarith

private lemma supports (hf : Peaks K u X f) (z) : ∃ p, Support f z p := by
  obtain ⟨x,hx,he⟩ := (hf z).2
  exact ⟨_,peak_support hf hx he⟩

private lemma peak_cont [TopologicalSpace A] (hf : Peaks K u X f) (hk : IsCompact K) (hX : Continuous X) :
    Continuous f := by
  obtain ⟨R,hR⟩ := hk.bddAbove_image hX.norm.continuousOn
  have aux (z w) : f z - f w ≤ (R+‖z‖)*‖w-z‖ + ‖w-z‖^2 / 2 := by
    obtain ⟨x,hx,he⟩ := (hf z).2
    have hh := peak_support hf hx he w
    have hb : ‖X x - z‖ ≤ R + ‖z‖ :=
      (norm_sub_le ..).trans (add_le_add (hR (mem_image_of_mem _ hx)) le_rfl)
    have hi := (abs_le.mp ((abs_real_inner_le_norm (X x-z) (w-z)).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))).1
    linarith
  apply continuous_iff_continuousAt.mpr
  intro z
  have h₁ : Continuous (fun w => -((R+‖z‖)*‖w-z‖ + ‖w-z‖^2 / 2)) := by fun_prop
  have h₂ : Continuous (fun w => (R+‖w‖)*‖z-w‖ + ‖z-w‖^2 / 2) := by fun_prop
  suffices Tendsto (fun w => f w - f z) (𝓝 z) (𝓝 0) by
    simpa [ContinuousAt] using this.add_const (f z)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using h₁.tendsto z) (by simpa using h₂.tendsto z)
    (Eventually.of_forall fun w => by linarith [aux z w]) (Eventually.of_forall fun w => aux w z)

omit [InnerProductSpace ℝ E] in
private lemma peak_translate (hf : Peaks K u X f) (s : E) :
    Peaks K u (fun x => X x - s) (fun z => f (z+s)) := by
  intro z
  simpa only [add_comm z s, sub_add_eq_sub_sub] using hf (z+s)

private lemma peak_eq (hf : Peaks K u X f) {z p : E} (hp : Touch f z p) :
    ∃ x ∈ K, X x = z+p ∧ f z = u x - ‖p‖^2 / 2 ∧
      ∀ y ∈ K, u y - u x ≤ f (z + (X y - X x)) - f z := by
  obtain ⟨x,hx,he⟩ := (hf z).2
  have hs := peak_support hf hx he
  have eq : X x - z = p := by
    let h := (1/5:ℝ) • (X x-z-p)
    have h₁ := hs (z+h)
    have h₂ := (abs_le.mp (hp (z+h))).2
    rw [add_sub_cancel_left] at h₁ h₂
    have h₃ : ⟪X x-z-p,h⟫ ≤ 5/2 * ‖h‖^2 := by rw [inner_sub_left]; linarith
    unfold h at h₃
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/5)] at h₃
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  rw [eq] at he
  refine ⟨x,hx,by rw [← eq]; abel,he,fun y hy => ?_⟩
  have h := (hf (z + (X y - X x))).1 y hy
  rw [show X y - (z + (X y - X x)) = X x - z by abel,eq] at h
  linarith

end Envelope


private abbrev EndE (n : ℕ) := Eu n →L[ℝ] Eu n
private abbrev emb : Vec n ≃L[ℝ] Eu n := (EuclideanSpace.equiv (Fin n) ℝ).symm
private def basisV (i : Fin n) := emb (Pi.single i (1:ℝ))

private def first (p : Eu n) : Vec n := fun i => ⟪p,basisV i⟫
private def second (D : EndE n) : Mat n :=
  fun i j => (⟪D (basisV i),basisV j⟫ + ⟪D (basisV j),basisV i⟫) / 2

private lemma second_symm (D : EndE n) : (second D)ᵀ = second D := by
  ext i j
  exact congrArg (· / (2:ℝ)) (add_comm _ _)

private lemma first_ne {p : Eu n} (hp : p ≠ 0) : first p ≠ 0 := by
  intro he
  apply hp
  apply WithLp.ofLp_injective 2
  ext i
  have hi := congrFun he i
  simpa [first, basisV, emb, EuclideanSpace.inner_eq_star_dotProduct, single_dotProduct] using hi

private def poly (x : Vec n) (p : Eu n) (D : EndE n) (C : ℝ) (y : Vec n) :=
  let h := emb y - emb x
  ⟪p,h⟫ + ⟪D h,h⟫ / 2 + C * (⟪h,h⟫ * ⟪h,h⟫)

private lemma poly_smooth (x : Vec n) (p : Eu n) (D : EndE n) (C : ℝ) :
    ContDiff ℝ 2 (poly x p D C) := by
  have h : ContDiff ℝ 2 (fun y => emb y - emb x) := emb.contDiff.sub contDiff_const
  have a := (contDiff_const (c := p)).inner ℝ h
  have b := (D.contDiff.comp h).inner ℝ h
  exact (a.add (b.div_const _)).add (contDiff_const.mul ((h.inner ℝ h).mul (h.inner ℝ h)))

private lemma poly_grad (x : Vec n) (p : Eu n) (D : EndE n) (C : ℝ) (y : Vec n) (i : Fin n) :
    grad (poly x p D C) y i =
      let h := emb y - emb x
      ⟪p,basisV i⟫ + (⟪D h,basisV i⟫ + ⟪D (basisV i),h⟫) / 2 +
      C * ((⟪h,basisV i⟫ + ⟪basisV i,h⟫) * ⟪h,h⟫ +
        ⟪h,h⟫ * (⟪h,basisV i⟫ + ⟪basisV i,h⟫)) := by
  have h := (emb.hasFDerivAt (x := y)).sub_const (emb x)
  have a := (hasFDerivAt_const p y (𝕜 := ℝ)).inner ℝ h
  have b := ((D.hasFDerivAt.comp y h).inner ℝ h).mul_const (2:ℝ)⁻¹
  have d := h.inner ℝ h
  have hh := (a.fun_add b).fun_add ((d.fun_mul d).const_mul C)
  unfold grad poly
  simp only [Function.comp_def] at hh
  simp only [div_eq_mul_inv]
  rw [hh.fderiv]
  simp [fderivInnerCLM_apply, basisV]
  ring

private lemma poly_data (x : Vec n) (p : Eu n) (D : EndE n) (C : ℝ) :
    grad (poly x p D C) x = first p ∧ hess (poly x p D C) x = second D := by
  constructor
  · ext i; simp [poly_grad, first]
  ext i j
  have h := (emb.hasFDerivAt (x := x)).sub_const (emb x)
  have t := hasFDerivAt_const (basisV j) x (𝕜 := ℝ)
  have u := hasFDerivAt_const (D (basisV j)) x (𝕜 := ℝ)
  have a := hasFDerivAt_const ⟪p,basisV j⟫ x (𝕜 := ℝ)
  have b := (((D.hasFDerivAt.comp x h).inner ℝ t).fun_add (u.inner ℝ h)).mul_const (2:ℝ)⁻¹
  have d := h.inner ℝ h
  have g := (h.inner ℝ t).fun_add (t.inner ℝ h)
  have hh := (a.fun_add b).fun_add (((g.fun_mul d).fun_add (d.fun_mul g)).const_mul C)
  simp only [Function.comp_def] at hh
  simp only [hess,poly_grad]
  simp only [div_eq_mul_inv]
  rw [hh.fderiv]
  simp [fderivInnerCLM_apply, basisV, second]
  ring

private def Admissible (k : ℕ) (L : ℝ) (p : Vec n) (a : Mat n) : Prop :=
  aᵀ = a ∧
  (∀ v, 0 ≤ v ⬝ᵥ (a *ᵥ v)) ∧
  a *ᵥ p = 0 ∧
  (∃ W : Submodule ℝ (Vec n), Module.finrank ℝ W = n - k ∧
    ∀ v ∈ W, v ⬝ᵥ v ≤ v ⬝ᵥ (a *ᵥ v)) ∧
  ∀ v, v ⬝ᵥ (a *ᵥ v) ≤ L * (v ⬝ᵥ v)

private def cost (M a : Mat n) : ℝ := -(1 / 2 : ℝ) * (M * a).trace

/-- Factor every capped positive form through a fixed compact ball.
The cap bounds the squared norm of every column of the factor. -/
private lemma factor {a : Mat n} (hs : aᵀ = a)
    (hpos : ∀ v, 0 ≤ v ⬝ᵥ (a *ᵥ v)) (hker : a *ᵥ p = 0)
    (hcap : ∀ v, v ⬝ᵥ (a *ᵥ v) ≤ L * (v ⬝ᵥ v)) :
    ∃ B : Mat n, B ∈ Metric.closedBall (0 : Mat n) (Real.sqrt L) ∧
      B *ᵥ p = 0 ∧ a = Bᵀ * B := by
  have hps : a.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · exact (conjTranspose_eq_transpose_of_trivial a).trans hs
    · simpa only [star_trivial] using hpos
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hps.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hB
  have h (x : Vec n) : x ⬝ᵥ (a *ᵥ x) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    rw [hB, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  refine ⟨B, ?_, ?_, hB⟩
  · rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff (Real.sqrt_nonneg _)]
    intro i j
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    have hx := hcap (Pi.single j 1)
    rw [h, mulVec_single_one, single_dotProduct, Pi.single_eq_same, one_mul, mul_one] at hx
    rw [sq]
    exact le_trans (Finset.single_le_sum
      (f := fun t => B t j * B t j) (fun t _ => mul_self_nonneg _) (Finset.mem_univ i)) hx
  · rw [← dotProduct_self_eq_zero, ← h, hker, dotProduct_zero]

private lemma cost_continuous :
    Continuous (fun z : Mat n × Mat n => cost z.1 (z.2ᵀ * z.2)) :=
  continuous_const.mul (continuous_fst.matrix_mul
    (continuous_snd.matrix_transpose.matrix_mul continuous_snd)).matrix_trace

private def costs (k : ℕ) (L : ℝ) (p : Vec n) (M : Mat n) : Set ℝ :=
  {r | ∃ a : Mat n, Admissible k L p a ∧ r = cost M a}

private lemma pdeF_eq : pdeF n k L p M = sInf (costs k L p M) := by
  simp only [pdeF, costs, Admissible, cost, and_assoc]

private lemma cost_bound (M : Mat n) (L d : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : Mat n), dist N M ≤ d →
      ∀ (q : Vec n) (r : ℝ), r ∈ costs k L q N → |r| ≤ C := by
  have hc := (isCompact_closedBall M d).prod
    (isCompact_closedBall (0 : Mat n) (Real.sqrt L))
  obtain ⟨C, hC⟩ := hc.bddAbove_image cost_continuous.abs.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  rintro N hN q r ⟨a, ⟨hs, hpos, hker, -, hcap⟩, rfl⟩
  obtain ⟨B, hb, -, rfl⟩ := factor hs hpos hker hcap
  exact (hC (mem_image_of_mem _ (x := (N, B)) ⟨hN, hb⟩)).trans (le_max_left C 0)

private lemma costs_bdd : BddBelow (costs k L p M) := by
  obtain ⟨C, -, hC⟩ := cost_bound (k := k) M L 0
  exact ⟨-C, fun r hr => (abs_le.mp (hC M (dist_self M).le p r hr)).1⟩

private def nearby (k : ℕ) (L : ℝ) (p : Vec n) (M : Mat n) (d : ℝ) : Set ℝ :=
  {r | ∃ (q : Vec n) (N : Mat n), Nᵀ = N ∧
    (∀ i, |q i - p i| < d) ∧ (∀ i j, |N i j - M i j| < d) ∧ r = pdeF n k L q N}

private lemma center {d : ℝ} (hs : Mᵀ = M) (hd : 0 < d) :
    pdeF n k L p M ∈ nearby k L p M d :=
  ⟨p, M, hs, fun _ => by simpa using hd, fun _ _ => by simpa using hd, rfl⟩

private lemma nearby_bdd {d : ℝ} (hd : 0 < d) :
    BddBelow (nearby k L p M d) ∧ BddAbove (nearby k L p M d) := by
  obtain ⟨C, hc, hb⟩ := cost_bound (k := k) M L d
  have h : ∀ r ∈ nearby k L p M d, -C ≤ r ∧ r ≤ C := by
    rintro r ⟨q, N, -, -, hN, rfl⟩
    have hdN : dist N M < d := by
      rw [dist_eq_norm_sub, Matrix.norm_lt_iff hd]
      exact hN
    rw [pdeF_eq]
    by_cases he : (costs k L q N).Nonempty
    · have ht (r) (hr : r ∈ costs k L q N) := abs_le.mp (hb N hdN.le q r hr)
      refine ⟨le_csInf he (fun r hr => (ht r hr).1), ?_⟩
      obtain ⟨r, hr⟩ := he
      exact (csInf_le costs_bdd hr).trans (ht r hr).2
    · rw [not_nonempty_iff_eq_empty.mp he, Real.sInf_empty]
      exact ⟨neg_nonpos.mpr hc, hc⟩
  exact ⟨⟨-C, fun r hr => (h r hr).1⟩, ⟨C, fun r hr => (h r hr).2⟩⟩

private def extrema (g : Set ℝ → ℝ) (k : ℕ) (L : ℝ) (p : Vec n) (M : Mat n) : Set ℝ :=
  {r | ∃ d : ℝ, 0 < d ∧ r = g (nearby k L p M d)}


private def lower (S : ℝ → Set ℝ) :=
  sSup {m | ∃ ε : ℝ, 0 < ε ∧ m = sInf (S ε)}

private def upper (S : ℝ → Set ℝ) :=
  sInf {m | ∃ ε : ℝ, 0 < ε ∧ m = sSup (S ε)}

private structure Windows (S : ℝ → Set ℝ) (z : ℝ) : Prop where
  point : ∀ ε : ℝ, 0 < ε → z ∈ S ε
  below : ∀ ε : ℝ, 0 < ε → BddBelow (S ε)
  above : ∀ ε : ℝ, 0 < ε → BddAbove (S ε)

namespace Windows

variable {S : ℝ → Set ℝ} {z ε : ℝ}

private lemma sandwich (h : Windows S z) : lower S ≤ z ∧ z ≤ upper S := by
  constructor
  · refine csSup_le ⟨_, 1, one_pos, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    exact csInf_le (h.below r hr) (h.point r hr)
  · refine le_csInf ⟨_, 1, one_pos, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    exact le_csSup (h.above r hr) (h.point r hr)

private lemma inf_le (h : Windows S z) (he : 0 < ε) : sInf (S ε) ≤ lower S := by
  refine le_csSup ⟨z, ?_⟩ ⟨ε, he, rfl⟩
  rintro _ ⟨r, hr, rfl⟩
  exact csInf_le (h.below r hr) (h.point r hr)

private lemma le_sup (h : Windows S z) (he : 0 < ε) : upper S ≤ sSup (S ε) := by
  refine csInf_le ⟨z, ?_⟩ ⟨ε, he, rfl⟩
  rintro _ ⟨r, hr, rfl⟩
  exact le_csSup (h.above r hr) (h.point r hr)

end Windows

private def values (K : Set (Vec n)) (u : Vec n → ℝ) (x : Vec n) (ε : ℝ) : Set ℝ :=
  {r | ∃ y ∈ K, (∀ i, |y i - x i| < ε) ∧ r = u y}

-- A box of half the radius about a nearby centre lies in the original box.
private lemma nested {K : Set (Vec n)} {u : Vec n → ℝ} {x y : Vec n} {ε : ℝ}
    (hε : 0 < ε) (hy : dist y x < ε / 2) :
    values K u y (ε / 2) ⊆ values K u x ε := by
  rw [dist_eq_norm] at hy
  rintro _ ⟨z, hz, hzy, rfl⟩
  refine ⟨z, hz, fun i => ?_, rfl⟩
  have hyi := (pi_norm_lt_iff (half_pos hε)).mp hy i
  rw [Pi.sub_apply, Real.norm_eq_abs] at hyi
  linarith [abs_sub_le (z i) (y i) (x i), hzy i]

private lemma semicont {K : Set (Vec n)} {u : Vec n → ℝ}
    (hb : ∃ B : ℝ, ∀ x ∈ K, |u x| ≤ B) :
    UpperSemicontinuousOn (uUpper K u) K ∧ LowerSemicontinuousOn (uLower K u) K ∧
    ∀ x ∈ K, uLower K u x ≤ u x := by
  obtain ⟨B, hB⟩ := hb
  have h (x) (hx : x ∈ K) : Windows (values K u x) (u x) := by
    refine ⟨fun ε hε => ⟨x, hx, fun i => by simpa using hε, rfl⟩,
      fun _ _ => ⟨-B, ?_⟩, fun _ _ => ⟨B, ?_⟩⟩
    · rintro _ ⟨y, hy, _, rfl⟩
      exact (abs_le.mp (hB y hy)).1
    · rintro _ ⟨y, hy, _, rfl⟩
      exact (abs_le.mp (hB y hy)).2
  refine ⟨?_, ?_, fun x hx => (h x hx).sandwich.1⟩
  · intro x hx b hb
    change upper (values K u x) < b at hb
    unfold upper at hb
    obtain ⟨_, ⟨ε, hε, rfl⟩, he⟩ := exists_lt_of_csInf_lt (by exact ⟨_, 1, one_pos, rfl⟩) hb
    filter_upwards [self_mem_nhdsWithin,
      (Metric.eventually_nhds_iff.mpr ⟨ε / 2, half_pos hε, fun _ hy => hy⟩ :
        ∀ᶠ y in 𝓝 x, dist y x < ε / 2).filter_mono nhdsWithin_le_nhds] with y hy hyx
    exact ((h y hy).le_sup (half_pos hε)).trans_lt
      ((csSup_le_csSup ((h x hx).above _ hε)
        ⟨_, (h y hy).point _ (half_pos hε)⟩ (nested hε hyx)).trans_lt he)
  · intro x hx b hb
    change b < lower (values K u x) at hb
    unfold lower at hb
    obtain ⟨_, ⟨ε, hε, rfl⟩, he⟩ := exists_lt_of_lt_csSup (by exact ⟨_, 1, one_pos, rfl⟩) hb
    filter_upwards [self_mem_nhdsWithin,
      (Metric.eventually_nhds_iff.mpr ⟨ε / 2, half_pos hε, fun _ hy => hy⟩ :
        ∀ᶠ y in 𝓝 x, dist y x < ε / 2).filter_mono nhdsWithin_le_nhds] with y hy hyx
    exact (he.trans_le (csInf_le_csInf ((h x hx).below _ hε)
      ⟨_, (h y hy).point _ (half_pos hε)⟩ (nested hε hyx))).trans_le
        ((h y hy).inf_le (half_pos hε))



/- Use an orthogonal change of coordinates through a fixed reference direction.
Two reflections coincide in the limit, so their product tends to the identity. -/
private def unitV (v : Vec n) := ‖emb v‖⁻¹ • emb v
private def reflE (p x : Vec n) :=
  (ℝ ∙ (unitV x - -unitV p))ᗮ.reflection
private def reflM (p x : Vec n) : Mat n :=
  LinearMap.toMatrix' (emb.symm.toLinearMap ∘ₗ
    (reflE p x).toLinearEquiv.toLinearMap ∘ₗ emb.toLinearMap)

private lemma refl_apply (p x v : Vec n) :
    emb (reflM p x *ᵥ v) = reflE p x (emb v) := by
  rw [reflM, LinearMap.toMatrix'_mulVec]
  exact emb.apply_symm_apply _

private lemma refl_sq (p x : Vec n) : reflM p x * reflM p x = 1 := by
  apply Matrix.mulVec_injective
  funext v
  apply emb.injective
  rw [← mulVec_mulVec, refl_apply, refl_apply, one_mulVec]
  exact Submodule.reflection_reflection _ _

private lemma refl_send {x : Vec n} (hp : p ≠ 0) (hx : x ≠ 0) :
    reflM p x *ᵥ (‖emb x‖⁻¹ • x) = -(‖emb p‖⁻¹ • p) := by
  have hu (q : Vec n) (hq : q ≠ 0) : ‖unitV q‖ = 1 := by
    have h : emb q ≠ 0 := (map_ne_zero_iff emb emb.injective).mpr hq
    rw [unitV, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)
  apply emb.injective
  rw [refl_apply, map_smul emb, map_neg, map_smul emb]
  exact Submodule.reflection_sub (show ‖unitV x‖ = ‖-unitV p‖ by rw [norm_neg, hu p hp, hu x hx])

private lemma refl_dot (p x v : Vec n) :
    (reflM p x *ᵥ v) ⬝ᵥ (reflM p x *ᵥ v) = v ⬝ᵥ v := by
  have h := (reflE p x).inner_map_map (emb v) (emb v)
  rw [← refl_apply, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial] at h
  exact h

set_option maxHeartbeats 600000 in
private lemma refl_adm {x : Vec n} {a : Mat n} (hp : p ≠ 0) (hx : x ≠ 0)
    (ha : Admissible k L x a) : Admissible k L p ((reflM p x)ᵀ * a * reflM p x) := by
  let R := reflM p x
  have hh (v : Vec n) : R *ᵥ (R *ᵥ v) = v := by
    rw [mulVec_mulVec, refl_sq, one_mulVec]
  have h (v : Vec n) : v ⬝ᵥ ((Rᵀ * a * R) *ᵥ v) = (R *ᵥ v) ⬝ᵥ (a *ᵥ (R *ᵥ v)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  obtain ⟨hs,hpos,he,⟨W,hw,hq⟩,hc⟩ := ha
  have hinj : Function.Injective R.toLin' := Function.LeftInverse.injective
    (show Function.LeftInverse R.toLin' R.toLin' from hh)
  refine ⟨by rw [transpose_mul, transpose_mul, transpose_transpose, hs, Matrix.mul_assoc],
    fun v => (hpos _).trans_eq (h v).symm, ?_, ⟨W.map R.toLin', ?_, ?_⟩, fun v => ?_⟩
  · have he' : R *ᵥ (‖emb p‖⁻¹ • p) = -(‖emb x‖⁻¹ • x) := by
      rw [← neg_eq_iff_eq_neg, ← mulVec_neg, ← refl_send hp hx, hh]
    have hp' : emb p ≠ 0 := (map_ne_zero_iff emb emb.injective).mpr hp
    apply (smul_right_injective (Vec n) (inv_ne_zero (norm_ne_zero_iff.mpr hp')))
    dsimp only
    rw [smul_zero, ← mulVec_smul, ← mulVec_mulVec, he', ← mulVec_mulVec, mulVec_neg,
      mulVec_smul, he, smul_zero, neg_zero, mulVec_zero]
  · exact (Submodule.equivMapOfInjective _ hinj W).finrank_eq.symm.trans hw
  · rintro _ ⟨v,hv,rfl⟩
    rw [h, toLin'_apply, hh, refl_dot]
    exact hq v hv
  · rw [h]
    simpa only [refl_dot] using hc (reflM p x *ᵥ v)

private lemma refl_lim {p₀ x₀ : Vec n} (h₀ : p₀ ≠ 0) (h₁ : x₀ ≠ 0)
    (hs : unitV x₀ - -unitV p₀ ≠ 0)
    {p x : ℕ → Vec n} (hp : Tendsto p atTop (𝓝 p₀)) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun i => reflM (p i) (x i)) atTop (𝓝 (reflM p₀ x₀)) := by
  have hu {v : ℕ → Vec n} {w : Vec n} (hw : w ≠ 0) (hv : Tendsto v atTop (𝓝 w)) :
      Tendsto (fun i => unitV (v i)) atTop (𝓝 (unitV w)) := by
    have he := (emb.continuous.tendsto w).comp hv
    exact (he.norm.inv₀ (norm_ne_zero_iff.mpr ((map_ne_zero_iff emb emb.injective).mpr hw))).smul he
  have ht := (hu h₁ hx).sub (hu h₀ hp).neg
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [reflM, LinearMap.toMatrix'_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    reflE, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  have ha := (ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := emb (Pi.single j 1)))).div
    (ht.norm.pow 2) (pow_ne_zero _ (norm_ne_zero_iff.mpr hs))
  have hc := ((tendsto_const_nhds (x := (2:ℕ))).smul (ha.smul ht)).sub
    (tendsto_const_nhds (x := emb (Pi.single j 1)))
  exact (tendsto_pi_nhds.mp ((emb.symm.continuous.tendsto _).comp hc.neg)) i


private lemma upper_approx (hs : Mᵀ = M) (hu : 1 ≤ pdeFUpper n k L p M)
    {d : ℝ} (hd : 0 < d) :
    ∃ q N, dist q p < d ∧ dist N M < d ∧ 1-d < pdeF n k L q N := by
  have hb : BddBelow (extrema sSup k L p M) := by
    refine ⟨pdeF n k L p M, ?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact le_csSup (nearby_bdd hr).2 (center hs hr)
  have hh : 1-d < sSup (nearby k L p M d) :=
    (sub_lt_self 1 hd).trans_le (hu.trans (csInf_le hb ⟨d,hd,rfl⟩))
  obtain ⟨_,⟨q,N,_,hq,hN,rfl⟩,he⟩ := exists_lt_of_lt_csSup ⟨_,center hs hd⟩ hh
  refine ⟨q,N,?_,?_,he⟩
  · rw [dist_eq_norm, pi_norm_lt_iff hd]; exact hq
  · rw [dist_eq_norm, Matrix.norm_lt_iff hd]; exact hN

private lemma lower_approx (hs : Mᵀ = M) (hu : pdeFLower n k L p M ≤ 1)
    {d : ℝ} (hd : 0 < d) :
    ∃ q N B, dist q p < d ∧ dist N M < d ∧ B ∈ Metric.closedBall (0 : Mat n) (Real.sqrt L) ∧
      cost N (Bᵀ * B) < 1+d ∧ ((costs k L q N).Nonempty → Admissible k L q (Bᵀ * B)) := by
  have hb : BddAbove (extrema sInf k L p M) := by
    refine ⟨pdeF n k L p M, ?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact csInf_le (nearby_bdd hr).1 (center hs hr)
  have hh : sInf (nearby k L p M d) < 1+d :=
    ((le_csSup hb ⟨d,hd,rfl⟩).trans hu).trans_lt (lt_add_of_pos_right 1 hd)
  obtain ⟨_,⟨q,N,_,hq,hN,rfl⟩,he⟩ := exists_lt_of_csInf_lt ⟨_,center hs hd⟩ hh
  have hq' : dist q p < d := by rw [dist_eq_norm, pi_norm_lt_iff hd]; exact hq
  have hN' : dist N M < d := by rw [dist_eq_norm, Matrix.norm_lt_iff hd]; exact hN
  by_cases h : (costs k L q N).Nonempty
  · rw [pdeF_eq] at he
    obtain ⟨_,⟨a,ha,rfl⟩,hc⟩ := exists_lt_of_csInf_lt h he
    obtain ⟨B,hB,_,rfl⟩ := factor ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.2
    exact ⟨q,N,B,hq',hN',hB,hc,fun _ => ha⟩
  · exact ⟨q,N,0,hq',hN',Metric.mem_closedBall_self (Real.sqrt_nonneg _),
      by simp [cost]; linarith, fun hh => (h hh).elim⟩

private def small (i : ℕ) := 1 / ((i:ℝ)+1)
private lemma small_pos (i : ℕ) : 0 < small i := by unfold small; positivity
private lemma small_lim : Tendsto small atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private lemma nearby_lim {A : Type} [PseudoMetricSpace A] {x y : ℕ → A} {z : A}
    (hx : Tendsto x atTop (𝓝 z)) (hy : ∀ i, dist (y i) (x i) < small i) :
    Tendsto y atTop (𝓝 z) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun i =>
    (dist_triangle _ (x i) _).trans (add_le_add (hy i).le le_rfl)) ?_
  simpa using small_lim.add (tendsto_iff_dist_tendsto_zero.mp hx)

private lemma upper_zero (k : ℕ) (L : ℝ) : ¬ 1 ≤ pdeFUpper n k L 0 0 := by
  intro h
  choose q N hq hN hh using fun i => upper_approx (transpose_zero) h (small_pos i)
  have hlim : Tendsto N atTop (𝓝 0) := nearby_lim tendsto_const_nhds hN
  have hex (i : ℕ) : ∃ B ∈ Metric.closedBall (0 : Mat n) (Real.sqrt L),
      1 - small i < cost (N i) (Bᵀ * B) := by
    have hi := hh i
    rw [pdeF_eq] at hi
    by_cases he : (costs k L (q i) (N i)).Nonempty
    · obtain ⟨r,a,ha,hr⟩ := he
      have ht := hi.trans_le (csInf_le costs_bdd (show r ∈ costs k L (q i) (N i)
        from ⟨a,ha,hr⟩))
      obtain ⟨B,hB,_,rfl⟩ := factor ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.2
      exact ⟨B,hB,hr ▸ ht⟩
    · rw [not_nonempty_iff_eq_empty.mp he, Real.sInf_empty] at hi
      exact ⟨0,Metric.mem_closedBall_self (Real.sqrt_nonneg _), by simpa [cost] using hi⟩
  choose B hB ht using hex
  obtain ⟨b,_,φ,hφ,hb⟩ := (isCompact_closedBall _ _).tendsto_subseq hB
  have hc := (cost_continuous.tendsto (0,b)).comp
    ((hlim.comp hφ.tendsto_atTop).prodMk_nhds hb)
  have hl := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := (1:ℝ))).sub
    (small_lim.comp hφ.tendsto_atTop)) hc (Eventually.of_forall fun i => (ht (φ i)).le)
  norm_num [cost] at hl


private lemma adm_scale {a : Mat n} (ha : Admissible k L p a) (r : ℝ) :
    Admissible k L (r • p) a :=
  ⟨ha.1,ha.2.1,by rw [mulVec_smul, ha.2.2.1, smul_zero],ha.2.2.2⟩

private def changeDir (p x : Vec n) (a : Mat n) := (reflM p x)ᵀ * a * reflM p x

private lemma change_lim {x y : ℕ → Vec n} {a : ℕ → Mat n} {A : Mat n}
    (hp : p ≠ 0) (hx : Tendsto x atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 p))
    (ha : Tendsto a atTop (𝓝 A)) :
    Tendsto (fun i => changeDir (y i) p (changeDir p (x i) (a i))) atTop (𝓝 A) := by
  have hs : unitV p - -unitV p ≠ 0 := by
    rw [sub_neg_eq_add, ← two_smul ℝ]
    have hp' := (map_ne_zero_iff emb emb.injective).mpr hp
    exact smul_ne_zero two_ne_zero (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hp')) hp')
  have h₁ := refl_lim hp hp hs tendsto_const_nhds hx
  have h₂ := refl_lim hp hp hs hy tendsto_const_nhds
  let F := fun t : Mat n × Mat n × Mat n =>
    t.1ᵀ * (t.2.1ᵀ * t.2.2 * t.2.1) * t.1
  have hc : Continuous F := (continuous_fst.matrix_transpose.matrix_mul
    ((continuous_snd.fst.matrix_transpose.matrix_mul continuous_snd.snd).matrix_mul
      continuous_snd.fst)).matrix_mul continuous_fst
  have h := (hc.tendsto _).comp (h₂.prodMk_nhds (h₁.prodMk_nhds ha))
  have he : F (reflM p p, reflM p p, A) = A := by
    let R := reflM p p
    change Rᵀ * (Rᵀ * A * R) * R = A
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, refl_sq,
      transpose_one, Matrix.one_mul, Matrix.mul_assoc, refl_sq, Matrix.mul_one]
  rw [he] at h
  exact h

private lemma cost_lim {N a : ℕ → Mat n} {A : Mat n} {r : ℝ}
    (hN : Tendsto N atTop (𝓝 (r • M))) (ha : Tendsto a atTop (𝓝 A)) :
    Tendsto (fun i => cost (N i) (a i)) atTop (𝓝 (r * cost M A)) := by
  have hc : Continuous (fun z : Mat n × Mat n => cost z.1 z.2) :=
    continuous_const.mul (continuous_fst.matrix_mul continuous_snd).matrix_trace
  have h := (hc.tendsto _).comp (hN.prodMk_nhds ha)
  have he : cost (r • M) A = r * cost M A := by
    rw [cost, cost, smul_mul_assoc, trace_smul, smul_eq_mul]; ring
  rw [← he]
  exact h


private lemma transfer_cost {x y : Vec n} {a N T : Mat n} {r s d : ℝ}
    (hp : p ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hr : 0 < r) (hs : 0 < s)
    (hl : (costs k L (r • x) N).Nonempty → Admissible k L (r • x) a)
    (hd : d < 1) (hu : 1-d < pdeF n k L (s • y) T) :
    1-d < cost T (changeDir y p (changeDir p x a)) := by
  rw [pdeF_eq] at hu
  have hn : (costs k L (s • y) T).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, Real.sInf_empty] at hu
    linarith
  obtain ⟨_,b,hb,_⟩ := hn
  have hb' := adm_scale hb s⁻¹
  rw [inv_smul_smul₀ hs.ne'] at hb'
  have hx' := adm_scale (refl_adm hx hy hb') r
  have ha := adm_scale (hl ⟨_,_,hx',rfl⟩) r⁻¹
  rw [inv_smul_smul₀ hr.ne'] at ha
  have he := adm_scale (refl_adm hy hp (refl_adm hp hx ha)) s
  exact hu.trans_le (csInf_le costs_bdd ⟨_,he,rfl⟩)

set_option maxHeartbeats 800000 in
private lemma incompatible {x y : ℕ → Vec n} {N T : ℕ → Mat n} {r s A B : ℝ}
    (hp : p ≠ 0) (hr : 0 < r) (hs : 0 < s) (hB : 0 < B) (hAB : B < A)
    (hx : Tendsto x atTop (𝓝 (r • p))) (hy : Tendsto y atTop (𝓝 (s • p)))
    (hN : Tendsto N atTop (𝓝 (A • M))) (hT : Tendsto T atTop (𝓝 (B • M)))
    (hl : ∀ i, (N i)ᵀ = N i ∧ pdeFLower n k L (x i) (N i) ≤ 1)
    (hu : ∀ i, (T i)ᵀ = T i ∧ 1 ≤ pdeFUpper n k L (y i) (T i)) : False := by
  choose q U W hq hU hW hc ha using fun i =>
    lower_approx (hl i).1 (hl i).2 (small_pos i)
  choose v V hv hV ht using fun i => upper_approx (hu i).1 (hu i).2 (small_pos i)
  obtain ⟨w,_,φ,hφ,hw⟩ := (isCompact_closedBall _ _).tendsto_subseq hW
  have hf := hφ.tendsto_atTop
  let X := fun i => r⁻¹ • q (φ i)
  let Y := fun i => s⁻¹ • v (φ i)
  have hX : Tendsto X atTop (𝓝 p) := by
    simpa only [X, Function.comp_apply, inv_smul_smul₀ hr.ne'] using
      (tendsto_const_nhds (x := r⁻¹)).smul ((nearby_lim hx hq).comp hf)
  have hY : Tendsto Y atTop (𝓝 p) := by
    simpa only [Y, Function.comp_apply, inv_smul_smul₀ hs.ne'] using
      (tendsto_const_nhds (x := s⁻¹)).smul ((nearby_lim hy hv).comp hf)
  have hW' : Tendsto (fun i => (W (φ i))ᵀ * W (φ i)) atTop (𝓝 (wᵀ * w)) :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_id :
      Continuous (fun a : Mat n => aᵀ * a)).tendsto _).comp hw
  have h₁ : A * cost M (wᵀ * w) ≤ 1 + 0 :=
    le_of_tendsto_of_tendsto (cost_lim ((nearby_lim hN hU).comp hf) hW')
      ((tendsto_const_nhds (x := (1:ℝ))).add (small_lim.comp hf))
      (Eventually.of_forall fun i => (hc (φ i)).le)
  have h₂ : 1 - 0 ≤ B * cost M (wᵀ * w) := by
    apply le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := (1:ℝ))).sub (small_lim.comp hf))
      (cost_lim ((nearby_lim hT hV).comp hf) (change_lim hp hX hY hW'))
    filter_upwards [hX.eventually_ne hp, hY.eventually_ne hp,
      (small_lim.comp hf).eventually (gt_mem_nhds zero_lt_one)] with i hxi hyi hi
    have he := transfer_cost (k := k) (L := L) (N := U (φ i)) (T := V (φ i))
      (a := (W (φ i))ᵀ * W (φ i)) hp hxi hyi hr hs (by
        simpa only [X, smul_inv_smul₀ hr.ne'] using ha (φ i)) hi
      (by simpa only [Y, Function.comp_apply, smul_inv_smul₀ hs.ne'] using ht (φ i))
    exact he.le
  have hpos : 0 < cost M (wᵀ * w) := pos_of_mul_pos_right (by linarith : 0 < B * cost M (wᵀ * w)) hB.le
  linarith [mul_lt_mul_of_pos_right hAB hpos]


variable {K : Set (Vec n)} {u v : Vec n → ℝ}

private lemma nonneg (hK : IsCompact K) (hv : IsViscSol n k L K v)
    (x) (hx : x ∈ K) : 0 ≤ uLower K v x := by
  obtain ⟨z,hz,hm⟩ := (semicont hv.1).2.1.exists_isMinOn ⟨x,hx⟩ hK
  refine le_trans ?_ (isMinOn_iff.mp hm x hx)
  by_contra! h
  have ht : z ∈ interior K ∨ z ∈ frontier K ∧ uLower K v z < 0 :=
    or_iff_not_imp_left.mpr fun hn => ⟨⟨subset_closure hz,hn⟩,h⟩
  have he := hv.2.2.2 z hz ht (poly z 0 0 0) (poly_smooth ..) (by
    intro y hy
    simpa [poly] using isMinOn_iff.mp hm y hy)
  rw [(poly_data ..).1, (poly_data ..).2, show first (0 : Eu n) = 0 by ext; simp [first],
    show second (0 : EndE n) = 0 by ext; simp [second]] at he
  exact upper_zero k L he

private lemma no_flat (hv : IsViscSol n k L K v) {y} (hy : y ∈ interior K)
    (C : ℝ) (h : ∀ w ∈ K, uLower K v y ≤ uLower K v w + C * ‖emb w - emb y‖^4) :
    False := by
  have he := hv.2.2.2 y (interior_subset hy) (.inl hy)
    (poly y 0 0 (-C)) (poly_smooth ..) (by
      intro w hw
      simp only [poly, inner_zero_left, _root_.zero_apply, sub_self,
        real_inner_self_eq_norm_sq]
      linarith [h w hw])
  rw [(poly_data ..).1, (poly_data ..).2, show first (0 : Eu n) = 0 by ext; simp [first],
    show second (0 : EndE n) = 0 by ext; simp [second]] at he
  exact upper_zero k L he

private lemma globalize (hK : IsCompact K) {x : Vec n} (hx : x ∈ K)
    (hu : UpperSemicontinuousOn u K) {p : Eu n} {D : EndE n}
    (hl : ∀ᶠ y in 𝓝[K] x, u y - u x ≤ poly x p D 0 y) :
    ∃ C, ∀ y ∈ K, u y - u x ≤ poly x p D C y := by
  let g := fun y => u y - poly x p D 0 y
  have hg : UpperSemicontinuousOn g K := by
    simp only [g, sub_eq_add_neg]
    exact hu.add (poly_smooth ..).continuous.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨z,hz,hm⟩ := hg.exists_isMaxOn ⟨x,hx⟩ hK
  have hl' : ∀ᶠ w in 𝓝 (emb x), emb.symm w ∈ K →
      u (emb.symm w) - u x ≤ poly x p D 0 (emb.symm w) := by
    have hh : Tendsto emb.symm (𝓝 (emb x)) (𝓝 x) := by simpa only [ContinuousLinearEquiv.symm_apply_apply] using emb.symm.continuous.tendsto (emb x)
    exact hh.eventually (eventually_nhdsWithin_iff.mp hl)
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp hl'
  let C := |g z - u x| / r^4
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,fun y hy => ?_⟩
  have he : poly x p D C y = poly x p D 0 y + C * ‖emb y - emb x‖^4 := by
    simp only [poly, real_inner_self_eq_norm_sq]; ring
  rw [he]
  rcases lt_or_ge ‖emb y - emb x‖ r with h | h
  · have ht := hh (y := emb y) (by rwa [dist_eq_norm]) (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy)
    exact (show u y - u x ≤ poly x p D 0 y by simpa only [ContinuousLinearEquiv.symm_apply_apply] using ht).trans
      (le_add_of_nonneg_right (by positivity))
  · have ha : g z - u x ≤ C * ‖emb y - emb x‖^4 := by
      refine (le_abs_self _).trans ?_
      calc
        _ = C * r^4 := (div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')).symm
        _ ≤ _ := by gcongr
    have hb : u y - poly x p D 0 y ≤ g z := isMaxOn_iff.mp hm y hy
    linarith

private lemma sub_test (hK : IsCompact K) (hu : IsViscSol n k L K u)
    {x} (hx : x ∈ K) (hpos : 0 < uUpper K u x) {p : Eu n} {D : EndE n}
    (hl : ∀ᶠ y in 𝓝[K] x, uUpper K u y - uUpper K u x ≤ poly x p D 0 y) :
    pdeFLower n k L (first p) (second D) ≤ 1 := by
  obtain ⟨C,hC⟩ := globalize hK hx (semicont hu.1).1 hl
  have ht := hu.2.2.1 x hx (or_iff_not_imp_left.mpr fun hn =>
    ⟨⟨subset_closure hx,hn⟩,hpos⟩) _ (poly_smooth x p D C) (by
      intro y hy
      rw [show poly x p D C x = 0 by simp [poly]]
      linarith [hC y hy])
  rwa [(poly_data ..).1, (poly_data ..).2] at ht

private lemma super_test (hK : IsCompact K) (hv : IsViscSol n k L K v)
    {x} (hx : x ∈ interior K) {p : Eu n} {D : EndE n}
    (hl : ∀ᶠ y in 𝓝[K] x, poly x p D 0 y ≤ uLower K v y - uLower K v x) :
    1 ≤ pdeFUpper n k L (first p) (second D) := by
  have ha : ∀ᶠ y in 𝓝[K] x, (-uLower K v) y - (-uLower K v) x ≤ poly x (-p) (-D) 0 y := by
    filter_upwards [hl] with y hy
    simp only [Pi.neg_apply, poly, inner_neg_left, _root_.neg_apply] at hy ⊢
    linarith
  obtain ⟨C,hC⟩ := globalize hK (interior_subset hx) (semicont hv.1).2.1.neg ha
  have ht := hv.2.2.2 x (interior_subset hx) (.inl hx) _ (poly_smooth x p D (-C)) (by
    intro y hy
    have he := hC y hy
    rw [show poly x p D (-C) x = 0 by simp [poly]]
    simp only [Pi.neg_apply, poly, inner_neg_left, _root_.neg_apply] at he ⊢
    linarith)
  rwa [(poly_data ..).1, (poly_data ..).2] at ht


private def shrink (c : Vec n) (t : ℝ) (x : Vec n) := t • x + (1-t) • c

private lemma choose_scale (hcv : Convex ℝ K) {c} (hc : c ∈ interior K)
    (hv : IsViscSol n k L K v) {x} (hx : x ∈ K)
    (h : v x < u x) :
    ∃ t B : ℝ, 0 < t ∧ t < 1 ∧ 0 < B ∧ 1 < t^2*B ∧
      B * uLower K v (shrink c t x) < u x := by
  obtain ⟨r,h₁,h₂⟩ := exists_between h
  have hh : ∀ᶠ y in 𝓝[K] x, uUpper K v y < r :=
    (semicont hv.1).1 x hx r (by change uUpper K v x < r; rwa [hv.2.1 x hx])
  have hs : Tendsto (fun t => shrink c t x) (𝓝[<] 1) (𝓝[K] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have he : Continuous (fun t => shrink c t x) := by unfold shrink; fun_prop
      simpa [shrink] using (he.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht ht'
      exact hcv hx (interior_subset hc) (le_of_lt ht') (sub_nonneg.mpr (le_of_lt ht))
        (by ring)
  have ht : Tendsto (fun t : ℝ => (t^3)⁻¹ * r) (𝓝[<] 1) (𝓝 r) := by
    have he : ContinuousAt (fun t : ℝ => (t^3)⁻¹ * r) 1 :=
      ((continuousAt_id.pow 3).inv₀ (by norm_num)).mul continuousAt_const
    simpa using (he.continuousWithinAt (s := Iio (1:ℝ))).tendsto
  have htpos : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  have htt : ∀ᶠ t in 𝓝[<] (1:ℝ), t < 1 := self_mem_nhdsWithin
  have hk : ∀ᶠ t in 𝓝[<] (1:ℝ), shrink c t x ∈ K := hs self_mem_nhdsWithin
  obtain ⟨t,ht₁,ht₀,ht₂,ht₃,ht₄⟩ := (htt.and (htpos.and ((hs.eventually hh).and
    (hk.and (ht.eventually (gt_mem_nhds h₂)))))).exists
  refine ⟨t,(t^3)⁻¹,ht₀,ht₁,by positivity,?_,?_⟩
  · rw [← div_eq_mul_inv, one_lt_div (by positivity)]
    nlinarith [mul_pos (sq_pos_of_pos ht₀) (sub_pos.mpr ht₁)]
  · change uUpper K v (shrink c t x) < r at ht₂
    rw [hv.2.1 _ ht₃] at ht₂
    exact (mul_lt_mul_of_pos_left (((semicont hv.1).2.2 _ ht₃).trans_lt ht₂)
      (by positivity : 0 < (t^3)⁻¹)).trans ht₄

private lemma usc_mul (hu : UpperSemicontinuousOn u K) {a : ℝ} (ha : 0 < a) :
    UpperSemicontinuousOn (fun x => a * u x) K := by
  intro x hx r hr
  filter_upwards [hu x hx (r/a) ((lt_div_iff₀' ha).mpr hr)] with y hy
  exact (lt_div_iff₀' ha).mp hy

section Shift
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f g : E → ℝ} {z s : E} {d : ℝ}

private lemma shift_zero (hm : ∀ w, g (z+w) - ‖w‖^4 ≤ g (z+s) - ‖s‖^4)
    (hg : Support (fun x => g (x+s)) z 0) : s = 0 := by
  by_contra h
  obtain ⟨t,ht,hu⟩ := exists_between (lt_min (zero_lt_one : (0:ℝ) < 1)
    (sq_pos_of_pos (norm_pos_iff.mpr h)))
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp hu
  have h₁ := hm ((1-t) • s)
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht₁.le), mul_pow] at h₁
  have h₂ := hg (z - t • s)
  dsimp only at h₂
  rw [show z-t • s+s = z+(1-t) • s by module, show z-t • s-z = -(t • s) by abel,
    inner_zero_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_of_le_one (sub_nonneg.mpr ht₁.le)
    (sub_le_self 1 ht.le) (by norm_num : 4 ≠ 0)) (show 0 ≤ ‖s‖^4 by positivity)
  have h₄ := mul_lt_mul_of_pos_left ht₂ (show 0 < t * ‖s‖^2 from mul_pos ht (ht.trans ht₂))
  linarith [show 0 < t * ‖s‖^4 from mul_pos ht (pow_pos (norm_pos_iff.mpr h) 4)]

private lemma shift_max [FiniteDimensional ℝ E] (hf : Continuous f) (hg : Continuous g)
    (h : ∃ z, 0 < f z + g z) {R : ℝ}
    (hb : ∀ z s, 0 < f z + g (z+s) - ‖s‖^4 → ‖z‖ ≤ R ∧ ‖s‖ < d) :
    ∃ z s, ‖s‖ < d ∧ 0 < f z + g (z+s) ∧
      (∀ w, f w + g (w+s) ≤ f z + g (z+s)) ∧
      (∀ w, g (z+w) - ‖w‖^4 ≤ g (z+s) - ‖s‖^4) := by
  let F := fun a : E × E => f a.1 + g (a.1+a.2) - ‖a.2‖^4
  obtain ⟨x,hx⟩ := h
  have h0 : 0 < F (x,0) := by simpa [F] using hx
  have hc : Continuous F := by unfold F; fun_prop
  have hs : ∀ a, 0 < F a → a ∈ Metric.closedBall (0:E) R ×ˢ Metric.closedBall (0:E) d := by
    rintro ⟨w,t⟩ ht
    simpa only [mem_prod, Metric.mem_closedBall, dist_zero_right] using
      And.intro (hb w t ht).1 (hb w t ht).2.le
  obtain ⟨⟨z,s⟩,_,hm⟩ := ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).exists_isMaxOn ⟨_,hs _ h0⟩ hc.continuousOn
  have hpos := h0.trans_le (isMaxOn_iff.mp hm _ (hs _ h0))
  have hu (a) : F a ≤ F (z,s) := by
    by_cases ha : 0 < F a
    · exact isMaxOn_iff.mp hm _ (hs _ ha)
    · exact (le_of_not_gt ha).trans hpos.le
  refine ⟨z,s,(hb z s hpos).2,(show 0 ≤ ‖s‖^4 by positivity).trans_lt (sub_pos.mp hpos),?_,?_⟩
  · intro w
    exact (sub_le_sub_iff_right _).mp (hu (w,s))
  · intro w
    have hh := hu (z,w)
    dsimp [F] at hh
    linarith

end Shift


private def Ready (K : Set (Vec n)) (u v : Vec n → ℝ) (X Y : Vec n → Eu n)
    (a b : ℝ) (f g : Eu n → ℝ) : Prop :=
  Peaks K (fun x => a * uUpper K u x) X f ∧
  Peaks K (fun y => b * -uLower K v y) Y g ∧
  ∀ w x y, x ∈ K → y ∈ K → 0 < f w + g w →
    f w = a * uUpper K u x - ‖X x-w‖^2/2 →
    g w = b * -uLower K v y - ‖Y y-w‖^2/2 →
      0 < uUpper K u x ∧ y ∈ interior K

set_option maxHeartbeats 1600000 in
private lemma prepare (hK : IsCompact K) (hu : IsViscSol n k L K u)
    (hv : IsViscSol n k L K v) {X : Vec n → Eu n} (hc : Continuous X)
    (hi : ∀ x ∈ K, emb.symm (X x) ∈ interior K)
    {B : ℝ} (hB : 0 < B) {x} (hx : x ∈ K)
    (h : B * uLower K v (emb.symm (X x)) < uUpper K u x) :
    ∃ (a : ℝ) (s : Eu n) (f g : Eu n → ℝ) (z p : Eu n),
      0 < a ∧ Ready K u v X (fun y => emb y - s) a (a*B) f g ∧
      Continuous f ∧ Continuous g ∧ 0 < f z + g z ∧
      p ≠ 0 ∧ AtPair f g z p (-p) 0 := by
  obtain ⟨δ,hδ,hsub⟩ := (hK.image hc).exists_thickening_subset_open
    (isOpen_interior.preimage emb.symm.continuous) (by
      rintro _ ⟨w,hw,rfl⟩
      exact hi w hw)
  let d := δ/4
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨R,hR⟩ := hu.1
  let C := |R| + 1
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨a,ha,ha'⟩ := exists_between (show 0 < min (d^2/2) (d^4) / C by positivity)
  obtain ⟨ha₁,ha₂⟩ := lt_min_iff.mp ((lt_div_iff₀ hC).mp ha')
  have hb := mul_pos ha hB
  obtain ⟨f,hf⟩ := makePeaks hK ⟨x,hx⟩ (usc_mul (semicont hu.1).1 ha) hc
  obtain ⟨g,hg⟩ := makePeaks hK ⟨x,hx⟩ (usc_mul (semicont hv.1).2.1.neg hb) emb.continuous
  have hf' := peak_cont hf hK hc
  have hg' := peak_cont hg hK emb.continuous
  have hmax : 0 < f (X x) + g (X x) := by
    have h₁ := (hf (X x)).1 x hx
    have h₂ := (hg (X x)).1 _ (interior_subset (hi x hx))
    simp only [Pi.neg_apply, ContinuousLinearEquiv.apply_symm_apply, sub_self,
      norm_zero] at h₁ h₂
    linarith [mul_lt_mul_of_pos_left h ha]
  have ub (w) (hw : w ∈ K) : a * uUpper K u w ≤ a * C := by
    rw [hu.2.1 w hw]
    apply mul_le_mul_of_nonneg_left _ ha.le
    unfold C
    linarith [(abs_le.mp (hR w hw)).2, le_abs_self R]
  have gn (w) (hw : w ∈ K) : a * B * -uLower K v w ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb.le (neg_nonpos.mpr (nonneg hK hv w hw))
  obtain ⟨T,hT⟩ := hK.bddAbove_image hc.norm.continuousOn
  have hbd (z s) (hpos : 0 < f z + g (z+s) - ‖s‖^4) :
      ‖z‖ ≤ T + d ∧ ‖s‖ < d := by
    obtain ⟨w,hw,he⟩ := (hf z).2
    obtain ⟨y,hy,he'⟩ := (hg (z+s)).2
    simp only [Pi.neg_apply] at he'
    have h₁ : ‖X w-z‖ < d := by
      apply lt_of_pow_lt_pow_left₀ 2 hd.le
      linarith [ub w hw, gn y hy, sq_nonneg ‖emb y-(z+s)‖, show 0 ≤ ‖s‖^4 by positivity]
    have hn : ‖X w‖ ≤ T := hT (mem_image_of_mem _ hw)
    constructor
    · exact (norm_le_norm_sub_add z (X w)).trans (by rw [norm_sub_rev]; linarith)
    · apply lt_of_pow_lt_pow_left₀ 4 hd.le
      linarith [ub w hw, gn y hy, sq_nonneg ‖emb y-(z+s)‖, sq_nonneg ‖X w-z‖]
  obtain ⟨z,s,hs,hz,hm,hm'⟩ := shift_max hf' hg' ⟨_,hmax⟩ hbd
  let G := fun w => g (w+s)
  have hG := peak_translate hg s
  have hr : Ready K u v X (fun y => emb y - s) a (a*B) f G := by
    refine ⟨hf,hG,?_⟩
    intro w i j hi' hj hw he he'
    have h₁ : ‖X i-w‖ < d := by
      apply lt_of_pow_lt_pow_left₀ 2 hd.le
      linarith [ub i hi',gn j hj,sq_nonneg ‖emb j-s-w‖]
    have h₂ : ‖emb j-s-w‖ < d := by
      apply lt_of_pow_lt_pow_left₀ 2 hd.le
      linarith [ub i hi',gn j hj,sq_nonneg ‖X i-w‖]
    constructor
    · apply pos_of_mul_pos_right _ ha.le
      linarith [gn j hj,sq_nonneg ‖emb j-s-w‖,sq_nonneg ‖X i-w‖]
    · have h₃ : dist (emb j) (X i) < δ := by
        rw [dist_eq_norm,show emb j-X i = (emb j-s-w) + s - (X i-w) by abel]
        refine (norm_sub_le ..).trans_lt ?_
        unfold d at hs h₁ h₂
        linarith [norm_add_le (emb j-s-w) s]
      have hh : emb.symm (emb j) ∈ interior K :=
        hsub (Metric.mem_thickening_iff.mpr ⟨X i,mem_image_of_mem _ hi',h₃⟩)
      rwa [ContinuousLinearEquiv.symm_apply_apply] at hh
  obtain ⟨p,hp⟩ := supports hf z
  obtain ⟨q,hq⟩ := supports hG z
  have ha0 : ∀ w, f w + G w - (f z + G z) ≤ ⟪(0:Eu n),w-z⟫ + 0 * ‖w-z‖^2 := by
    intro w
    simpa [G] using sub_nonpos.mpr (hm w)
  obtain ⟨he,hpair⟩ := pair_of_max zero_le_one hp hq ha0
  have heq : q = -p := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)
  subst q
  refine ⟨a,s,f,G,z,p,ha,hr,hf',hg'.comp (continuous_id.add continuous_const),hz,?_,hpair⟩
  intro hzero
  subst p
  rw [neg_zero] at hq hpair
  have hsz := shift_zero hm' hq
  obtain ⟨i,hi',hfi⟩ := (hf z).2
  obtain ⟨y,hy,hgy⟩ := (hG z).2
  have hyint := (hr.2.2 z i y hi' hy hz hfi hgy).2
  have hye : emb y - s = z := by
    have ht := peak_support hG hy hgy
    have hq' := (pair_of_max zero_le_one hp ht ha0).1
    rw [zero_add] at hq'
    exact sub_eq_zero.mp hq'
  apply no_flat hv hyint ((a*B)⁻¹)
  intro w hw
  have hgw := (hg (emb w)).1 w hw
  have hww := hm' (emb w - z)
  rw [hsz, sub_zero] at hye
  rw [hsz, add_zero, norm_zero, show z + (emb w - z) = emb w by abel] at hww
  simp only [hsz, sub_zero,hye, sub_self, norm_zero, add_zero, Pi.neg_apply] at hgy hgw
  rw [hye]
  apply le_of_mul_le_mul_left _ hb
  rw [mul_add, ← mul_assoc (a*B) (a*B)⁻¹, mul_inv_cancel₀ hb.ne']
  linarith


private def pert (D : EndE n) (e : ℝ) := D + (2*e) • ContinuousLinearMap.id ℝ (Eu n)

private lemma poly_scaled (x y : Vec n) (p : Eu n) (D : EndE n) (a t e : ℝ) (ha : 0 < a) :
    a * poly x ((t/a) • p) ((t^2/a) • pert D e) 0 y =
      ⟪p, t • (emb y - emb x)⟫ + ⟪D (t • (emb y - emb x)), t • (emb y - emb x)⟫ / 2 +
      e * ‖t • (emb y - emb x)‖^2 := by
  simp only [poly, pert, _root_.smul_apply, _root_.add_apply, ContinuousLinearMap.id_apply,
    map_smul, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

private lemma one_step (hK : IsCompact K) (hu : IsViscSol n k L K u) (hv : IsViscSol n k L K v)
    {c : Vec n} {s z p q : Eu n} {f g : Eu n → ℝ} {t a b e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (he' : e ≤ 1)
    (hr : Ready K u v (fun x => emb (shrink c t x)) (fun y => emb y - s) a b f g)
    (hz : 0 < f z + g z) (hp : AtPair f g z p q e)
    {D : EndE n} (hexp : ∀ᶠ h in 𝓝 (0 : Eu n),
      |f (z+h) - f z - ⟪p,h⟫ - ⟪D h,h⟫ / 2| ≤ e * ‖h‖^2) :
    pdeFLower n k L (first ((t/a) • p)) (second ((t^2/a) • pert D e)) ≤ 1 ∧
    1 ≤ pdeFUpper n k L (first ((1/b) • (-q))) (second ((1/b) • pert D (-2*e))) := by
  obtain ⟨h₁,h₂⟩ := pair_touch hp he'
  obtain ⟨x,hx,hX,hf,hu'⟩ := peak_eq hr.1 h₁
  obtain ⟨y,hy,hY,hg,hv'⟩ := peak_eq hr.2.1 h₂
  obtain ⟨hpos,hy'⟩ := hr.2.2 z x y hx hy hz
    (by dsimp only; rw [hX,add_sub_cancel_left]; exact hf) (by dsimp only; rw [hY,add_sub_cancel_left]; exact hg)
  constructor
  · apply sub_test hK hu hx hpos
    have hl : Tendsto (fun w => t • (emb w - emb x)) (𝓝[K] x) (𝓝 0) := by
      have hh : Continuous (fun w => t • (emb w - emb x)) := by fun_prop
      simpa only [sub_self, smul_zero] using (hh.continuousWithinAt (x := x) (s := K)).tendsto
    filter_upwards [self_mem_nhdsWithin,hl.eventually hexp] with w hw hh
    have ht := hu' w hw
    rw [show emb (shrink c t w) - emb (shrink c t x) = t • (emb w - emb x) by
      simp only [shrink,map_add,map_smul,add_sub_add_right_eq_sub,smul_sub]] at ht
    apply le_of_mul_le_mul_left _ ha
    rw [poly_scaled _ _ _ _ _ _ _ ha]
    linarith only [ht,(abs_le.mp hh).2]
  · apply super_test hK hv hy'
    have hl : Tendsto (fun w => emb w - emb y) (𝓝[K] y) (𝓝 0) := by
      have hh : Continuous (fun w => emb w - emb y) := by fun_prop
      simpa only [sub_self] using (hh.continuousWithinAt (x := y) (s := K)).tendsto
    filter_upwards [self_mem_nhdsWithin,hl.eventually hexp] with w hw hh
    have ht := hv' w hw
    rw [sub_sub_sub_cancel_right] at ht
    have hsum := hp.2.2 (z + (emb w - emb y))
    rw [add_sub_cancel_left,inner_add_left] at hsum
    apply le_of_mul_le_mul_left _ hb
    have hpoly := poly_scaled y w (-q) D b 1 (-2*e) hb
    rw [one_smul,inner_neg_left] at hpoly
    rw [one_pow] at hpoly
    rw [hpoly]
    linarith only [ht,hsum,(abs_le.mp hh).1]


private lemma first_lim {x : ℕ → Eu n} {p : Eu n} (r : ℝ) (hx : Tendsto x atTop (𝓝 p)) :
    Tendsto (fun i => first (r • x i)) atTop (𝓝 (r • first p)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [first, real_inner_smul_left, Pi.smul_apply, smul_eq_mul]
  exact (hx.inner (𝕜 := ℝ) tendsto_const_nhds).const_mul r

private lemma second_lim {d : ℕ → EndE n} {D : EndE n} {e : ℕ → ℝ}
    (r : ℝ) (hd : Tendsto d atTop (𝓝 D)) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun i => second (r • pert (d i) (e i))) atTop (𝓝 (r • second D)) := by
  have hc : Continuous (second (n := n)) := by
    apply continuous_matrix
    intro i j
    simp only [second]
    fun_prop
  have hp : Tendsto (fun i => pert (d i) (e i)) atTop (𝓝 D) := by
    have h := hd.add ((he.const_mul 2).smul_const (ContinuousLinearMap.id ℝ (Eu n)))
    have hz : (0:ℝ) • ContinuousLinearMap.id ℝ (Eu n) = 0 := by
      ext v
      simp
    rw [mul_zero, hz, add_zero] at h
    exact h
  have h : second (r • D) = r • second D := by
    ext i j
    simp only [second, _root_.smul_apply, real_inner_smul_left, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [← h]
  exact (hc.tendsto _).comp ((tendsto_const_nhds (x := r)).smul hp)

set_option maxHeartbeats 1200000 in
private lemma exclude (hK : IsCompact K) (hu : IsViscSol n k L K u) (hv : IsViscSol n k L K v)
    {c : Vec n} {s z p : Eu n} {f g : Eu n → ℝ} {t a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hab : 1/b < t^2/a)
    (hr : Ready K u v (fun x => emb (shrink c t x)) (fun y => emb y - s) a b f g)
    (hf : Continuous f) (hg : Continuous g)
    (hz : 0 < f z + g z) (hp : p ≠ 0) (hpz : AtPair f g z p (-p) 0) : False := by
  have hm (w) : f w + g w ≤ f z + g z := by
    simpa using hpz.2.2 w
  have hc : Continuous (fun w => f w + g w) := hf.add hg
  obtain ⟨δ,hδ,hgood⟩ := Metric.eventually_nhds_iff.mp
    ((hc.tendsto z).eventually (lt_mem_nhds hz))
  have hbase := pair_touch hpz zero_le_one
  have step (i : ℕ) : ∃ (x y : Eu n) (D : EndE n) (e : ℝ),
      dist x p < small i ∧ dist y p < small i ∧ ‖D‖ ≤ 12 ∧ dist e 0 < small i ∧
      pdeFLower n k L (first ((t/a) • x)) (second ((t^2/a) • pert D e)) ≤ 1 ∧
      1 ≤ pdeFUpper n k L (first ((1/b) • y)) (second ((1/b) • pert D (-2*e))) := by
    obtain ⟨e,he,he'⟩ := exists_between (lt_min zero_lt_one
      (lt_min hδ (div_pos (small_pos i) (by norm_num : (0:ℝ) < 12))))
    obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he'
    obtain ⟨hed,hei⟩ := lt_min_iff.mp he₂
    obtain ⟨w,x,q,hw,hw',D,hD,hj⟩ := jets hc (supports hr.1) (supports hr.2.1) hm he he₁.le
    have hpos : 0 < f w + g w := hgood (by rw [dist_eq_norm]; exact hw.trans_lt hed)
    have hpair := pair_touch hw' he₁.le
    have hi : 12 * ‖w-z‖ < small i := by linarith
    refine ⟨x,-q,D,e,?_,?_,hD,?_,one_step hK hu hv ha hb he₁.le hr hpos hw' (hj e he)⟩
    · rw [dist_eq_norm]
      exact (touch_lip hpair.1 hbase.1).trans_lt hi
    · have hh := (touch_lip hpair.2 hbase.2).trans_lt hi
      rw [dist_eq_norm, show -q-p = -(q - -p) by abel, norm_neg]
      exact hh
    · rw [dist_zero_right, Real.norm_of_nonneg he.le]
      linarith
  choose x y d e hx hy hd he hl hu' using step
  obtain ⟨D,_,φ,hφ,hD⟩ := (isCompact_closedBall (0:EndE n) 12).tendsto_subseq
    (x := d) (fun i => by rw [Metric.mem_closedBall, dist_zero_right]; exact hd i)
  have hφ' := hφ.tendsto_atTop
  have h₁ := (nearby_lim tendsto_const_nhds hx).comp hφ'
  have h₂ := (nearby_lim tendsto_const_nhds hy).comp hφ'
  have h₃ := (nearby_lim tendsto_const_nhds he).comp hφ'
  have h₄ : Tendsto (fun i => -2 * e (φ i)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using h₃.const_mul (-2)
  exact incompatible (k := k) (L := L) (first_ne hp) (div_pos ht ha) (div_pos one_pos hb)
    (div_pos one_pos hb) hab (first_lim _ h₁) (first_lim _ h₂)
    (second_lim _ hD h₃) (second_lim _ hD h₄)
    (fun i => ⟨second_symm _,hl (φ i)⟩) (fun i => ⟨second_symm _,hu' (φ i)⟩)

private lemma compare_on (hK : IsCompact K) (hcv : Convex ℝ K) (hi : (interior K).Nonempty)
    (hu : IsViscSol n k L K u) (hv : IsViscSol n k L K v) {x} (hx : x ∈ K) : u x ≤ v x := by
  by_contra! h
  obtain ⟨c,hc⟩ := hi
  obtain ⟨t,B,ht,ht',hB,hgap,hx'⟩ := choose_scale hcv hc hv hx h
  have hcont : Continuous (fun w => emb (shrink c t w)) := by unfold shrink; fun_prop
  have hint (w) (hw : w ∈ K) : emb.symm (emb (shrink c t w)) ∈ interior K := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hcv.combo_self_interior_mem_interior hw hc ht.le (sub_pos.mpr ht') (by ring)
  obtain ⟨a,s,f,g,z,p,ha,hr,hf,hg,hz,hp,hpair⟩ := prepare hK hu hv hcont hint hB hx
    (by rw [ContinuousLinearEquiv.symm_apply_apply, hu.2.1 _ hx]; exact hx')
  apply exclude hK hu hv ha (mul_pos ha hB) ht _ hr hf hg hz hp hpair
  rw [div_lt_div_iff₀ (mul_pos ha hB) ha]
  linarith [mul_lt_mul_of_pos_left hgap ha]

end Comparison

open Comparison

theorem OMA.solution : OMA.R_finance_relative_arbitrage_eigenvalue_bound_R1.H3 := by
  intro n k _ _ _ L _ K hK hcv hi _ u v hu hv x hx
  exact le_antisymm (compare_on hK hcv hi hu hv hx) (compare_on hK hcv hi hv hu hx)

end
