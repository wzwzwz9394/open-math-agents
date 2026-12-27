import OMAReductions.R_wpc_lang_trotter_conjecture_R1
import Mathlib

-- Reduction wpc-lang-trotter-conjecture.R1.H1.R2 of step wpc-lang-trotter-conjecture.R1.H1
-- Credit: @kumagi

/-!
# Exponential Tauberian reduction for the supersingular counting function

Use the Hardy–Littlewood–Karamata method with spectral parameters √p.
Since the desired count at t² is asymptotic to C t/(2 log t),
the transform is normalized by 2 log(t)/t. The exponential sum uses all trace-zero places and one real scale. Dilation
produces every moment on [0,1] after weighting each atom by its coordinate
u = exp(-√p/t). The limiting moments are those of C times Lebesgue measure.
Weierstrass approximation and continuous ramps recover the discontinuous
test 1_{u ≥ exp(-1)}/u. No sharp-count error bound or short interval
estimate is required. The arithmetic and exponential-sum inputs remain open.
-/

namespace OMA.R_wpc_lang_trotter_conjecture_R1_H1_R2

open Filter MeasureTheory OMA.S_wpc_lang_trotter_conjecture
open scoped Topology

variable {ι : Type} {u : ℝ → ι → ℝ} {w : ℝ → ℝ} {C : ℝ}

lemma threshold_count {v : ι → ℝ} (hv : Summable v) {a : ℝ} (ha : 0 < a) :
    Summable (fun i => if a ≤ v i then (1 : ℝ) else 0) ∧
    (∑' i, if a ≤ v i then (1 : ℝ) else 0) = ({i | a ≤ v i}.ncard : ℝ) := by
  classical
  have hf : {i | a ≤ v i}.Finite := by
    apply (Filter.mem_cofinite.mp (hv.tendsto_cofinite_zero.eventually (gt_mem_nhds ha))).subset
    exact fun i hi => not_lt.mpr (show a ≤ v i from hi)
  have hz : ∀ i ∉ hf.toFinset, (if a ≤ v i then (1 : ℝ) else 0) = 0 := by
    intro i hi
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi
    exact if_neg hi
  refine ⟨summable_of_ne_finset_zero hz, ?_⟩
  rw [tsum_eq_sum hz, Set.ncard_eq_toFinset_card _ hf]
  rw [Finset.sum_congr (s₂ := hf.toFinset) (g := fun _ => (1 : ℝ)) rfl
    (fun i hi => if_pos (show a ≤ v i from hf.mem_toFinset.mp hi))]
  simp

lemma polynomial_test
    (mom : ∀ n : ℕ, (∀ t : ℝ, 0 < t → Summable (fun i => u t i ^ (n+1))) ∧
      Tendsto (fun t => w t * ∑' i, u t i ^ (n+1)) atTop (𝓝 (C / (n+1))))
    (p : Polynomial ℝ) :
    (∀ t : ℝ, 0 < t → Summable (fun i => u t i * p.eval (u t i))) ∧
    Tendsto (fun t => w t * ∑' i, u t i * p.eval (u t i)) atTop
      (𝓝 (C * ∫ y in (0 : ℝ)..1, p.eval y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, mul_add]
    refine ⟨fun t ht => (hp.1 t ht).add (hq.1 t ht), ?_⟩
    rw [intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
      (q.continuous.intervalIntegrable _ _), mul_add]
    apply (hp.2.add hq.2).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Summable.tsum_add (hp.1 t ht) (hq.1 t ht), mul_add]
  | monomial n a =>
    have h (z : ℝ) : z * ((Polynomial.monomial n) a).eval z = a * z^(n+1) := by
      rw [Polynomial.eval_monomial, pow_succ]
      ring
    simp only [h]
    refine ⟨fun t ht => ((mom n).1 t ht).mul_left a, ?_⟩
    simp only [Polynomial.eval_monomial, intervalIntegral.integral_const_mul, integral_pow,
      one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, tsum_mul_left]
    convert ((mom n).2.const_mul a) using 2
    · ring
    · ring

/-- Order-preserving approximation, controlling the two integrals as well. -/
lemma brackets (f : ℝ → ℝ) (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p q : Polynomial ℝ,
      (∀ y ∈ Set.Icc (0 : ℝ) 1, p.eval y ≤ f y ∧ f y ≤ q.eval y) ∧
      (∫ y in (0 : ℝ)..1, f y) - 2*δ ≤ (∫ y in (0 : ℝ)..1, p.eval y) ∧
      (∫ y in (0 : ℝ)..1, q.eval y) ≤ (∫ y in (0 : ℝ)..1, f y) + 2*δ := by
  obtain ⟨r, hr⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn δ hδ
  refine ⟨r - Polynomial.C δ, r + Polynomial.C δ, ?_, ?_, ?_⟩
  · intro y hy
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C]
    constructor <;> linarith [(abs_lt.mp (hr y hy)).1, (abs_lt.mp (hr y hy)).2]
  · have h := intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
      ((show Continuous (fun y => f y - 2*δ) from hf.sub continuous_const).intervalIntegrable _ _ (μ := volume))
      ((r - Polynomial.C δ).continuous.intervalIntegrable _ _)
      (by intro y hy; simp only [Polynomial.eval_sub, Polynomial.eval_C]
          linarith [(abs_lt.mp (hr y hy)).1])
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul] at h
    exact h
  · have h := intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
      ((r + Polynomial.C δ).continuous.intervalIntegrable _ _ (μ := volume))
      ((show Continuous (fun y => f y + 2*δ) from hf.add continuous_const).intervalIntegrable _ _)
      (by intro y hy; simp only [Polynomial.eval_add, Polynomial.eval_C]
          linarith [(abs_lt.mp (hr y hy)).2])
    rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul] at h
    exact h

/-- A continuous transition on [a,b]. The integrals of the two sharp
cutoffs give bounds independent of the shape of the ramp. -/
lemma ramp {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    ∃ f : ℝ → ℝ, Continuous f ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1,
        (if b ≤ y then (1 : ℝ) else 0) ≤ y * f y ∧
        y * f y ≤ (if a ≤ y then (1 : ℝ) else 0)) ∧
      -Real.log b ≤ (∫ y in (0 : ℝ)..1, f y) ∧
      (∫ y in (0 : ℝ)..1, f y) ≤ -Real.log a := by
  let f := fun y : ℝ => min 1 (max 0 ((y-a)/(b-a))) / max a y
  have hd : 0 < b-a := by linarith
  have hc : Continuous f := by
    unfold f
    exact Continuous.div (by fun_prop) (by fun_prop)
      (fun y => (ha.trans_le (le_max_left a y)).ne')
  have hn (y : ℝ) : 0 ≤ f y := by
    unfold f
    positivity
  have hz (y : ℝ) (hy : y ≤ a) : f y = 0 := by
    simp [f, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hd.le)]
  have he (y : ℝ) (hy : b ≤ y) : f y = y⁻¹ := by
    have h : 1 ≤ (y-a)/(b-a) := (one_le_div hd).2 (by linarith)
    unfold f
    rw [min_eq_left (h.trans (le_max_right _ _)),
      max_eq_right (hab.le.trans hy), one_div]
  have hu (y : ℝ) (hy : a ≤ y) : f y ≤ y⁻¹ := by
    unfold f
    rw [max_eq_right hy, ← one_div]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (ha.le.trans hy)
  refine ⟨f, hc, ?_, ?_, ?_⟩
  · intro y hy
    constructor
    · split
      · next h => rw [he y h, mul_inv_cancel₀ (ha.trans_le (hab.le.trans h)).ne']
      · exact mul_nonneg hy.1 (hn y)
    · split
      · next h =>
          exact (mul_le_mul_of_nonneg_left (hu y h) hy.1).trans
            (mul_inv_cancel₀ (ha.trans_le h).ne').le
      · next h => rw [hz y (le_of_not_ge h), mul_zero]
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b 1)]
    have eq : (∫ y in b..1, f y) = ∫ y in b..1, y⁻¹ := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hb]
      exact fun y hy => he y hy.1
    rw [eq, integral_inv_of_pos (ha.trans hab) one_pos, one_div, Real.log_inv]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg
      (ha.trans hab).le (fun y _ => hn y))
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a 1)]
    have eq : (∫ y in (0 : ℝ)..a, f y) = ∫ _y in (0 : ℝ)..a, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le ha.le]
      exact fun y hy => hz y hy.2
    have hi : ContinuousOn (fun y : ℝ => y⁻¹) (Set.uIcc a 1) := by
      rw [Set.uIcc_of_le (hab.le.trans hb)]
      exact continuousOn_id.inv₀ (fun _ hy => (ha.trans_le hy.1).ne')
    have hm := intervalIntegral.integral_mono_on (hab.le.trans hb)
      (hc.intervalIntegrable _ _ (μ := volume)) hi.intervalIntegrable (fun y hy => hu y hy.1)
    rw [integral_inv_of_pos ha one_pos, one_div, Real.log_inv] at hm
    simpa [eq] using hm

/-- Transfer all positive integral moments of the atoms to a sharp count. -/
lemma recover (hC : 0 < C) (hw : ∀ᶠ t in atTop, 0 ≤ w t)
    (hu : ∀ t : ℝ, 0 < t → ∀ i, u t i ∈ Set.Icc (0 : ℝ) 1)
    (mom : ∀ n : ℕ, (∀ t : ℝ, 0 < t → Summable (fun i => u t i ^ (n+1))) ∧
      Tendsto (fun t => w t * ∑' i, u t i ^ (n+1)) atTop (𝓝 (C / (n+1)))) :
    Tendsto (fun t => w t * ({i | Real.exp (-1) ≤ u t i}.ncard : ℝ)) atTop (𝓝 C) := by
  have hcount (t : ℝ) (ht : 0 < t) := threshold_count
    (show Summable (u t) by simpa using (mom 0).1 t ht) (Real.exp_pos (-1))
  have he := Real.exp_pos (-1)
  have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  apply tendsto_order.mpr
  constructor
  · intro d hd
    obtain ⟨r, hr, hr'⟩ := exists_between (show max 0 (d/C) < 1 from
      max_lt zero_lt_one ((div_lt_iff₀ hC).mpr (by simpa using hd)))
    have hrd : d/C < r := (le_max_right _ _).trans_lt hr
    have hr0 : 0 < r := (le_max_left _ _).trans_lt hr
    obtain ⟨f,hf,hcut,hlo,_⟩ := ramp he
      (Real.exp_lt_exp.mpr (show -1 < -r by linarith))
      (Real.exp_le_one_iff.mpr (by linarith))
    rw [Real.log_exp, neg_neg] at hlo
    obtain ⟨p,_,hp,hp',_⟩ := brackets f hf (show 0 < (r-d/C)/4 by linarith)
    have hlim : d < C * ∫ y in (0 : ℝ)..1, p.eval y := by
      rw [mul_comm, ← div_lt_iff₀ hC]
      linarith
    obtain ⟨hs,hl⟩ := polynomial_test mom p
    filter_upwards [hl.eventually (lt_mem_nhds hlim), hw, eventually_gt_atTop 0]
      with t ht hwt ht0
    rw [← (hcount t ht0).2]
    refine lt_of_lt_of_le ht (mul_le_mul_of_nonneg_left
      ((hs t ht0).tsum_le_tsum ?_ (hcount t ht0).1) hwt)
    intro i
    have hi := hu t ht0 i
    exact (mul_le_mul_of_nonneg_left (hp _ hi).1 hi.1).trans (hcut _ hi).2
  · intro d hd
    obtain ⟨r,hr,hr'⟩ := exists_between (show 1 < d/C from
      (lt_div_iff₀ hC).mpr (by simpa using hd))
    obtain ⟨f,hf,hcut,_,hhi⟩ := ramp (Real.exp_pos (-r))
      (Real.exp_lt_exp.mpr (by linarith)) he1
    rw [Real.log_exp, neg_neg] at hhi
    obtain ⟨_,q,hq,_,hq'⟩ := brackets f hf (show 0 < (d/C-r)/4 by linarith)
    have hlim : C * (∫ y in (0 : ℝ)..1, q.eval y) < d := by
      rw [mul_comm, ← lt_div_iff₀ hC]
      linarith
    obtain ⟨hs,hl⟩ := polynomial_test mom q
    filter_upwards [hl.eventually (gt_mem_nhds hlim), hw, eventually_gt_atTop 0]
      with t ht hwt ht0
    rw [← (hcount t ht0).2]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((hcount t ht0).1.tsum_le_tsum ?_ (hs t ht0)) hwt) ht
    intro i
    have hi := hu t ht0 i
    exact (hcut _ hi).1.trans (mul_le_mul_of_nonneg_left (hq _ hi).2 hi.1)

/-- A single transform asymptotic supplies all moments by dilation.
Positivity also rules out nonsummability, since Lean gives such sums value zero. -/
lemma exponential_count (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i) (hC : 0 < C)
    (L : Tendsto (fun t : ℝ => (2 * Real.log t / t) *
      ∑' i, Real.exp (-(ρ i / t))) atTop (𝓝 C)) :
    Tendsto (fun t : ℝ => (2 * Real.log t / t) *
      ({i | ρ i ≤ t}.ncard : ℝ)) atTop (𝓝 C) := by
  have hs (t : ℝ) (ht : 0 < t) : Summable (fun i => Real.exp (-(ρ i / t))) := by
    obtain ⟨s,hpos,hst⟩ := ((L.eventually (lt_mem_nhds hC)).and
      (eventually_ge_atTop t)).exists
    have hs' : Summable (fun i => Real.exp (-(ρ i / s))) := by
      by_contra h
      simp only [tsum_eq_zero_of_not_summable h, mul_zero, lt_self_iff_false] at hpos
    exact hs'.of_nonneg_of_le (fun i => (Real.exp_pos _).le) (fun i =>
      Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (hρ i) ht hst)))
  let u : ℝ → ι → ℝ := fun t i => Real.exp (-(ρ i / t))
  let w : ℝ → ℝ := fun t => 2 * Real.log t / t
  have hw : ∀ᶠ t in atTop, 0 ≤ w t := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_pos ht).le) (by linarith)
  have hu (t : ℝ) (ht : 0 < t) (i : ι) : u t i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (hρ i) ht.le))⟩
  have hm (n : ℕ) : (∀ t : ℝ, 0 < t → Summable (fun i => u t i ^ (n+1))) ∧
      Tendsto (fun t => w t * ∑' i, u t i ^ (n+1)) atTop (𝓝 (C / (n+1))) := by
    let k : ℝ := (n : ℝ) + 1
    have hk : 0 < k := by unfold k; positivity
    have eq (t : ℝ) (i : ι) : u t i ^ (n+1) = Real.exp (-(ρ i / (t/k))) := by
      unfold u
      rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one, div_div_eq_mul_div]
      unfold k
      congr 1
      ring
    simp only [eq]
    refine ⟨fun t ht => hs _ (div_pos ht hk), ?_⟩
    have hd : Tendsto (fun t : ℝ => t/k) atTop atTop :=
      tendsto_id.atTop_div_const hk
    have hratio : Tendsto (fun t : ℝ => 1 + Real.log k / Real.log (t/k)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := Real.log k)).div_atTop (Real.tendsto_log_atTop.comp hd))
    have htend := ((L.comp hd).div_const k).mul hratio
    rw [mul_one] at htend
    apply htend.congr'
    filter_upwards [hd.eventually (eventually_gt_atTop (1 : ℝ)), eventually_gt_atTop 0] with t ht ht0
    have hlog : Real.log (t/k) ≠ 0 := (Real.log_pos ht).ne'
    have hsum : Real.log t = Real.log (t/k) + Real.log k := by
      rw [Real.log_div ht0.ne' hk.ne', sub_add_cancel]
    simp only [Function.comp_apply, w, hsum]
    field_simp
  apply (recover hC hw hu hm).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  have eq : {i | Real.exp (-1) ≤ u t i} = {i | ρ i ≤ t} := by
    ext i
    simp [u, Real.exp_le_exp, div_le_iff₀ ht]
  rw [eq]

/-- Arithmetic input, independent of the distribution of primes. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∃ (coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial))
      (C : ℝ), 0 < C ∧
      Tendsto (fun n : ℕ => (2 / Real.pi) * traceDensity (coordinates n) 0)
        atTop (𝓝 C)

/-- Compare the Laplace series at inverse scale 1/t with the finite-level
Galois prediction. No sharp counting function enters this input. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∀ coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
    Tendsto (fun t : ℝ => (2 * Real.log t / t) *
      (∑' v : goodPlacesWithTrace E 0, Real.exp (-(Real.sqrt (residueSize v.val) / t))) -
      (2 / Real.pi) * traceDensity (coordinates ⌊t⌋₊) 0) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_wpc_lang_trotter_conjecture_R1.H1 := by
  intro arith analytic E _ hE _
  obtain ⟨φ,c,hc,hφ⟩ := arith E hE
  refine ⟨φ,c,hφ,?_,fun h => (hc.ne' h).elim⟩
  let ρ : goodPlacesWithTrace E 0 → ℝ := fun v => Real.sqrt (residueSize v.val)
  have hL : Tendsto (fun t : ℝ => (2 * Real.log t / t) *
      ∑' v, Real.exp (-(ρ v / t))) atTop (𝓝 c) := by
    have h := (analytic E hE φ).add (hφ.comp tendsto_nat_floor_atTop)
    simpa only [Function.comp_apply, sub_add_cancel, zero_add, ρ] using h
  have h := exponential_count ρ (fun _ => Real.sqrt_nonneg _) hc hL
  apply (h.comp Real.tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_ge_atTop 0] with x hx
  have eq : {v | ρ v ≤ Real.sqrt x}.ncard =
      {v ∈ goodPlacesWithTrace E 0 | (residueSize v : ℝ) ≤ x}.ncard := by
    apply Set.ncard_congr (fun v _ => v.val)
    · exact fun v hv => ⟨v.property, (Real.sqrt_le_sqrt_iff hx).mp hv⟩
    · exact fun _ _ _ _ he => Subtype.ext he
    · exact fun v hv => ⟨⟨v,hv.1⟩, Real.sqrt_le_sqrt hv.2, rfl⟩
  simp only [Function.comp_apply, eq, Real.log_sqrt hx]
  ring


end OMA.R_wpc_lang_trotter_conjecture_R1_H1_R2
