import OMAReductions.R_arxiv_2611_22414_R1
import Mathlib

-- Reduction arxiv-2611.22414.R1.H2.R1 of step arxiv-2611.22414.R1.H2
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/142127
-- Source: https://arxiv.org/abs/2611.22414

/-!
# Recovering Tian's Laplace coefficient from real negative moments

Separate the qualitative existence theorem from the proposed leading
Laurent coefficient. A rescaled logarithmic integral identifies the limit.
Only real exponents approaching the first pole from below are needed.
-/

namespace OMA.R_arxiv_2611_22414_R1_H2_R1
open OMA.S_arxiv_2611_22414
open Filter MeasureTheory
open scoped Topology

/-- Qualitative part of Tian, Theorem C(ii), without any formula for K. -/
def H1 : Prop :=
  ∀ (N : ℕ) (_hN : 2 ≤ N) (d : Fin (N + 1) → ℕ)
    (_hd : ∀ i, 0 < d i) (m : Fin (N + 1)) (_hm : ∀ i, d m ≤ d i)
    (e : Fin N → ℕ) (_he : ∑ j, e j = d m)
    (_he_min : ∀ e' : Fin N → ℕ, (∑ j, e' j = d m) →
      occupationCost (d m) (fun j => d (m.succAbove j) - d m) e ≤
        occupationCost (d m) (fun j => d (m.succAbove j) - d m) e')
    (L : ℕ) (_hL₁ : levelsBelow (fun j => d (m.succAbove j) - d m) L < d m)
    (_hL₂ : d m ≤ levelsBelow (fun j => d (m.succAbove j) - d m) (L + 1)),
    let n := d m
    let ν : Fin N → ℕ := fun j => d (m.succAbove j) - n
    let C := occupationCost n ν e
    let μ := shellSize ν L
    let h := n - levelsBelow ν L
    let q := h * (μ - h)
    let α : ℝ := (C : ℝ) / 2
    (1 < q ∧ 1 < n) →
    ∃ K : ℝ, Tendsto (fun t : ℝ => t ^ α / (Real.log t) ^ q *
      ∫ x, Real.exp (-t * squaredFrobenius (d := d) x)
        ∂(Measure.pi (fun _ : MatrixEntry d => ProbabilityTheory.gaussianReal 0 1)))
      atTop (𝓝 K)

/-- Leading pole prediction for the real zeta integral, with regularity
on its convergent side. The explicit coefficient is conjectural. -/
def H2 : Prop :=
  ∀ (N : ℕ) (_hN : 2 ≤ N) (d : Fin (N + 1) → ℕ)
    (_hd : ∀ i, 0 < d i) (m : Fin (N + 1)) (_hm : ∀ i, d m ≤ d i)
    (e : Fin N → ℕ) (_he : ∑ j, e j = d m)
    (_he_min : ∀ e' : Fin N → ℕ, (∑ j, e' j = d m) →
      occupationCost (d m) (fun j => d (m.succAbove j) - d m) e ≤
        occupationCost (d m) (fun j => d (m.succAbove j) - d m) e')
    (L : ℕ) (_hL₁ : levelsBelow (fun j => d (m.succAbove j) - d m) L < d m)
    (_hL₂ : d m ≤ levelsBelow (fun j => d (m.succAbove j) - d m) (L + 1)),
    let n := d m
    let ν : Fin N → ℕ := fun j => d (m.succAbove j) - n
    let C := occupationCost n ν e
    let μ := shellSize ν L
    let h := n - levelsBelow ν L
    let q := h * (μ - h)
    let α : ℝ := (C : ℝ) / 2
    (1 < q ∧ 1 < n) →
    let P := Measure.pi (fun _ : MatrixEntry d => ProbabilityTheory.gaussianReal 0 1)
    let F := squaredFrobenius (d := d)
    (∀ᵐ x ∂P, 0 < F x) ∧
    (∀ᶠ s : ℝ in 𝓝[>] 0, Integrable (fun x => (F x) ^ (s-α)) P) ∧
    Tendsto (fun s : ℝ => s^(q+1) * ∫ x, (F x) ^ (s-α) ∂P) (𝓝[>] 0)
      (𝓝 ((q.factorial:ℝ) * α * (shellVolume μ h * realParticleConstant n C ν e)))

lemma change_log {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
    (∫ u : ℝ, Real.exp ((u/s)*a) * Real.exp (-Real.exp (u/s)*b)) =
      s * ((1/b) ^ a * Real.Gamma a) := by
  let f := fun u : ℝ => Real.exp (u/s)
  have hr : f '' Set.univ = Set.Ioi 0 := by
    ext t
    constructor
    · rintro ⟨u,_,rfl⟩
      exact Real.exp_pos _
    · intro ht
      refine ⟨Real.log t * s,Set.mem_univ _,?_⟩
      simp [f,hs.ne',Real.exp_log (show 0 < t from ht)]
  have hi : Set.InjOn f Set.univ := fun x _ y _ h =>
    (div_left_inj' hs.ne').mp (Real.exp_injective h)
  have hd (u : ℝ) (_ : u ∈ Set.univ) : HasDerivWithinAt f (f u / s) Set.univ u := by
    simpa [f,div_eq_mul_inv] using (((hasDerivAt_id' u).div_const s).exp.hasDerivWithinAt
      (s := Set.univ))
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb,← hr,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hi,setIntegral_univ,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  have hp : 0 < f u := Real.exp_pos _
  rw [smul_eq_mul,abs_of_pos (div_pos hp hs),Real.rpow_sub_one hp.ne',Real.exp_mul (u/s) a]
  change f u ^ a * Real.exp (-f u*b) = _
  rw [show -f u*b = -(b*f u) by ring]
  field_simp

lemma mellin {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hp : ∀ᵐ x ∂P, 0 < X x)
    {s a : ℝ} (hs : 0 < s) (ha : s < a) (q : ℕ)
    (hi : Integrable (fun x => X x ^ (s-a)) P) :
    (∫ u : ℝ, s^q * Real.exp ((u/s)*(a-s)) *
      ∫ x, Real.exp (-Real.exp (u/s)*X x) ∂P) =
      Real.Gamma (a-s) * (s^(q+1) * ∫ x, X x ^ (s-a) ∂P) := by
  let f := fun (x : Ω) (u : ℝ) =>
    Real.exp ((u/s)*(a-s)) * Real.exp (-Real.exp (u/s)*X x)
  have hg := Real.Gamma_pos_of_pos (sub_pos.mpr ha)
  have he (x : Ω) (hx : 0 < X x) :
      (∫ u, f x u) = (s * Real.Gamma (a-s)) * X x ^ (s-a) := by
    unfold f
    rw [change_log hs (sub_pos.mpr ha) hx,one_div,Real.inv_rpow hx.le,
      show s-a = -(a-s) by ring,Real.rpow_neg hx.le]
    ring
  have hf : Integrable (Function.uncurry f) (P.prod volume) := by
    have hfm : Measurable (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
    refine (integrable_prod_iff hfm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [hp] with x hx
      by_contra hn
      change ¬ Integrable (f x) volume at hn
      have hz := he x hx
      rw [integral_undef hn] at hz
      exact (ne_of_lt (by positivity)) hz
    · refine (hi.const_mul (s * Real.Gamma (a-s))).congr ?_
      filter_upwards [hp] with x hx
      change _ = ∫ u, ‖f x u‖
      rw [← he x hx]
      exact integral_congr_ae (ae_of_all _ fun u =>
        (Real.norm_of_nonneg (by unfold f; positivity)).symm)
  calc
    _ = s^q * ∫ u, ∫ x, f x u ∂P := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      unfold f
      rw [integral_const_mul,mul_assoc]
    _ = s^q * ∫ x, (s * Real.Gamma (a-s)) * X x ^ (s-a) ∂P := by
      rw [← integral_integral_swap hf]
      exact congrArg (s^q * ·) (integral_congr_ae (hp.mono he))
    _ = _ := by rw [integral_const_mul,pow_succ]; ring

lemma scale_log (a s u : ℝ) (hs : 0 < s) :
    Real.exp ((u/s)*(a-s)) = Real.exp (-u) * Real.exp (u/s*a) := by
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

lemma majorant {a K : ℝ} (ha : 0 < a) (q : ℕ) {J : ℝ → ℝ}
    (hb : ∀ t, 0 < t → ‖J t‖ ≤ 1)
    (hl : Tendsto (fun t : ℝ => t ^ a / (Real.log t)^q * J t) atTop (𝓝 K)) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → s ≤ a/2 → ∀ u : ℝ,
      ‖s^q * Real.exp ((u/s)*(a-s)) * J (Real.exp (u/s))‖ ≤
        if 0 < u then C * (Real.exp (-u) * (1 + u^q)) else Real.exp u := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((hl.comp Real.tendsto_exp_atTop).norm.eventually
    (gt_mem_nhds (lt_add_one ‖K‖)))
  let C := Real.exp (T*a) + (‖K‖+1)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro s hs hs₁ hs₂ u
  have he : ‖s^q * Real.exp ((u/s)*(a-s)) * J (Real.exp (u/s))‖ ≤
      Real.exp ((u/s)*(a-s)) := by
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ s^q * Real.exp _)]
    have h := pow_le_one₀ hs.le hs₁ (n := q)
    exact (mul_le_of_le_one_right (by positivity) (hb _ (Real.exp_pos _))).trans
      (mul_le_of_le_one_left (by positivity) h)
  split
  next hu =>
    rw [scale_log a s u hs]
    by_cases ht : T ≤ u/s
    · have hv := (hT (u/s) ht).le
      simp only [Function.comp_apply,Real.log_exp,← Real.exp_mul] at hv
      have hr : s^q * (Real.exp (-u) * Real.exp (u/s*a)) * J (Real.exp (u/s)) =
          Real.exp (-u) * u^q * (Real.exp (u/s*a) / (u/s)^q * J (Real.exp (u/s))) := by
        rw [div_pow]
        field_simp
      rw [hr,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp (-u) * u^q)]
      calc
        _ ≤ Real.exp (-u) * u^q * C :=
          mul_le_mul_of_nonneg_left (hv.trans (le_add_of_nonneg_left (Real.exp_pos _).le))
            (by positivity)
        _ ≤ _ := by
          rw [mul_comm _ C]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left zero_le_one) (by positivity)) (by unfold C; positivity)
    · rw [scale_log a s u hs] at he
      have hc : Real.exp (u/s*a) ≤ C :=
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_of_not_ge ht) ha.le)).trans
          (le_add_of_nonneg_right (by positivity))
      refine he.trans ?_
      rw [mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hc.trans (le_mul_of_one_le_right
        (by unfold C; positivity) (by simp; positivity))) (by positivity)
  next hu =>
    refine he.trans (Real.exp_le_exp.mpr ?_)
    rw [div_mul_eq_mul_div,div_le_iff₀ hs]
    exact mul_le_mul_of_nonpos_left (by linarith) (le_of_not_gt hu)

lemma kernel_limit {a K : ℝ} (ha : 0 < a) {q : ℕ} (hq : 0 < q) {J : ℝ → ℝ}
    (hb : ∀ t, 0 < t → ‖J t‖ ≤ 1)
    (hl : Tendsto (fun t : ℝ => t ^ a / (Real.log t)^q * J t) atTop (𝓝 K))
    (u : ℝ) :
    Tendsto (fun s : ℝ => s^q * Real.exp ((u/s)*(a-s)) * J (Real.exp (u/s)))
      (𝓝[>] 0) (𝓝 ((Set.Ioi (0:ℝ)).indicator (fun y => Real.exp (-y) * y^q * K) u)) := by
  by_cases hu : 0 < u
  · rw [Set.indicator_of_mem (show u ∈ Set.Ioi (0:ℝ) from hu)]
    have ht : Tendsto (fun s : ℝ => u/s) (𝓝[>] 0) atTop := by
      simp_rw [div_eq_mul_inv]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop hu
    refine ((hl.comp (Real.tendsto_exp_atTop.comp ht)).const_mul
      (Real.exp (-u) * u^q)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 0 < s at hs
    simp only [Function.comp_apply,Real.log_exp,← Real.exp_mul]
    rw [scale_log a s u hs,div_pow]
    field_simp
  · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0:ℝ) from hu)]
    have hz : Tendsto (fun s : ℝ => s^q) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_pow hq.ne'] using
        (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).pow q
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with s hs hb'
    change 0 < s at hs
    change s < a at hb'
    have he : Real.exp ((u/s)*(a-s)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
        (le_of_not_gt hu) hs.le) (sub_nonneg.mpr hb'.le))
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ s^q * Real.exp _)]
    exact (mul_le_of_le_one_right (by positivity) (hb _ (Real.exp_pos _))).trans
      (mul_le_of_le_one_right (by positivity) he)

lemma log_abel {a K : ℝ} (ha : 0 < a) {q : ℕ} (hq : 0 < q) {J : ℝ → ℝ}
    (hm : Measurable J) (hb : ∀ t, 0 < t → ‖J t‖ ≤ 1)
    (hl : Tendsto (fun t : ℝ => t ^ a / (Real.log t)^q * J t) atTop (𝓝 K)) :
    Tendsto (fun s : ℝ => ∫ u : ℝ, s^q * Real.exp ((u/s)*(a-s)) * J (Real.exp (u/s)))
      (𝓝[>] 0) (𝓝 ((q.factorial:ℝ) * K)) := by
  obtain ⟨C,_,hc⟩ := majorant ha q hb hl
  let B := fun u : ℝ => if 0 < u then C * (Real.exp (-u) * (1 + u^q)) else Real.exp u
  have hb₁ : IntegrableOn (fun u : ℝ => Real.exp (-u) * u^q) (Set.Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (by positivity : (0:ℝ) < (q:ℝ)+1)
  have hb₀ : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by
    simpa using Real.GammaIntegral_convergent (by norm_num : (0:ℝ) < 1)
  have hi : Integrable B := by
    have h := IntegrableOn.integrable_indicator ((hb₀.add hb₁).const_mul C) measurableSet_Ioi
    have h' := (integrableOn_exp_Iic 0).integrable_indicator measurableSet_Iic
    refine (h.add h').congr (ae_of_all _ fun u => ?_)
    by_cases hu : 0 < u
    · simp [Set.indicator,B,hu,not_le.mpr hu,mul_add]
    · simp [Set.indicator,B,hu,le_of_not_gt hu]
  have he : (q.factorial:ℝ) * K =
      ∫ u, (Set.Ioi (0:ℝ)).indicator (fun y => Real.exp (-y) * y^q * K) u := by
    rw [integral_indicator measurableSet_Ioi,integral_mul_const,← Real.Gamma_nat_eq_factorial,
      Real.Gamma_eq_integral (by positivity)]
    simp
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hi
    (ae_of_all _ (kernel_limit ha hq hb hl))
  · exact Eventually.of_forall fun s => (show Measurable (fun u : ℝ =>
      s^q * Real.exp ((u/s)*(a-s)) * J (Real.exp (u/s))) by fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by positivity : (0:ℝ) < a/2))] with s hs hs₁ hs₂
    exact ae_of_all _ (hc s hs (le_of_lt hs₁) (le_of_lt hs₂))

theorem identify {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hp : ∀ᵐ x ∂P, 0 < X x)
    {a K b : ℝ} (ha : 0 < a) {q : ℕ} (hq : 0 < q)
    (hi : ∀ᶠ s : ℝ in 𝓝[>] 0, Integrable (fun x => X x ^ (s-a)) P)
    (hl : Tendsto (fun t : ℝ => t ^ a / (Real.log t)^q *
      ∫ x, Real.exp (-t * X x) ∂P) atTop (𝓝 K))
    (hr : Tendsto (fun s : ℝ => s^(q+1) * ∫ x, X x ^ (s-a) ∂P) (𝓝[>] 0)
      (𝓝 ((q.factorial:ℝ) * a * b))) :
    K = Real.Gamma (a+1) * b := by
  let J := fun t : ℝ => ∫ x, Real.exp (-t * X x) ∂P
  have hm : Measurable J := by
    have h : Measurable (fun z : ℝ × Ω => Real.exp (-z.1 * X z.2)) := by fun_prop
    exact (h.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hb (t : ℝ) (ht : 0 < t) : ‖J t‖ ≤ 1 := by
    have hb' : ∀ᵐ x ∂P, ‖Real.exp (-t * X x)‖ ≤ 1 := by
      filter_upwards [hp] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    simpa [J] using norm_integral_le_of_norm_le (integrable_const (1:ℝ)) hb'
  have ht : Tendsto (fun s : ℝ => a-s) (𝓝[>] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub
      (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  have hg : ContinuousAt Real.Gamma a :=
    (Real.differentiableAt_Gamma fun k => ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) k])).continuousAt
  have ht' := (hg.tendsto.comp ht).mul hr
  have he : (q.factorial:ℝ) * K = Real.Gamma a * ((q.factorial:ℝ) * a * b) := by
    refine tendsto_nhds_unique (log_abel ha hq hm hb hl) (ht'.congr' ?_)
    filter_upwards [hi,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds ha)] with s hsi hs hs'
    exact (mellin hX hp hs hs' q hsi).symm
  apply mul_left_cancel₀ (by positivity : (q.factorial:ℝ) ≠ 0)
  rw [he,Real.Gamma_add_one ha.ne']
  ring

-- Coordinate induction as in the parent reduction by @perturbedmuffin.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/142127
lemma continuous_F {N : ℕ} (d : Fin (N+1) → ℕ) :
    Continuous (squaredFrobenius (d := d)) := by
  have h (k : ℕ) (hk : k ≤ N) (i : Fin (d ⟨k,Nat.lt_succ_of_le hk⟩))
      (j : Fin (d 0)) : Continuous (fun x : MatrixEntry d → ℝ => prefixProduct x k hk i j) := by
    induction k with
    | zero => exact continuous_const
    | succ k ih =>
      simp only [prefixProduct]
      exact continuous_finsetSum _ fun z _ => (continuous_apply _).mul (ih _ z)
  unfold squaredFrobenius
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (h N le_rfl i j).pow 2

lemma nonneg_F {N : ℕ} {d : Fin (N+1) → ℕ} (x : MatrixEntry d → ℝ) :
    0 ≤ squaredFrobenius x := by
  unfold squaredFrobenius
  positivity

theorem main : H1 → H2 → OMA.R_arxiv_2611_22414_R1.H2 := by
  intro h₁ h₂ N hN d hd m hm e he hemin L hL₁ hL₂ n ν C μ h q α hq
  obtain ⟨K,hK⟩ := h₁ N hN d hd m hm e he hemin L hL₁ hL₂ hq
  obtain ⟨hp,hi,hr⟩ := h₂ N hN d hd m hm e he hemin L hL₁ hL₂ hq
  have hn : 1 < n := hq.2
  have hC : 0 < C := by
    have hbase : 2 ≤ n*(n+1) := by nlinarith
    unfold C occupationCost
    omega
  have ha : 0 < α := by unfold α; positivity
  have heq := identify (continuous_F d).measurable hp ha
    (show 0 < q from lt_trans Nat.zero_lt_one hq.1) hi hK hr
  rw [heq] at hK
  exact hK

end OMA.R_arxiv_2611_22414_R1_H2_R1
