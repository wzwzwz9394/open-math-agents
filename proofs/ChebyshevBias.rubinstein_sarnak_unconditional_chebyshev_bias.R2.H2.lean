import OMAReductions.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R2
import Mathlib

-- Credit: @para1lel

section
open Filter Topology
noncomputable section
namespace BiasDiscrete
abbrev I := Set.Icc (0:ℝ) 1
variable (A : Set ℕ) [DecidablePred (· ∈ A)]

def mass (s : ℝ) : ℝ := s * ∑' n : ℕ, if n+1 ∈ A then ((n+1:ℕ):ℝ)^(-(1+s)) else 0

def weight (s : ℝ) (n : ℕ) : ℝ := if n+1 ∈ A then s * ((n+1:ℕ):ℝ)^(-(1+s)) else 0

def node (s : ℝ) (hs : 0 ≤ s) (n : ℕ) : I :=
  ⟨((n+1:ℕ):ℝ)^(-s), Real.rpow_nonneg (by positivity) _, Real.rpow_le_one_of_one_le_of_nonpos (by norm_cast; omega) (by linarith)⟩

lemma weight_nonneg {s : ℝ} (hs : 0 ≤ s) (n : ℕ) : 0 ≤ weight A s n := by
  unfold weight
  split <;> positivity

lemma weight_summable {s : ℝ} (hs : 0 < s) : Summable (weight A s) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (show -(1+s) < -1 by linarith))
  apply Summable.of_nonneg_of_le (weight_nonneg A hs.le) _ (h.mul_left s)
  intro n
  unfold weight
  split <;> simp_all
  positivity

lemma test_summable {s : ℝ} (hs : 0 < s) (f : C(I,ℝ)) :
    Summable (fun n => weight A s n * f (node s hs.le n)) := by
  apply Summable.of_norm_bounded ((weight_summable A hs).mul_right ‖f‖)
  intro n
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg A hs.le n)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (weight_nonneg A hs.le n)

def average (s : ℝ) (hs : 0 < s) : C(I,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑' n, weight A s n * f (node s hs.le n)
  map_add' f g := by simp only [ContinuousMap.add_apply,mul_add, (test_summable A hs f).tsum_add (test_summable A hs g)]
  map_smul' r f := by simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]; simp_rw [mul_left_comm (weight A s _) r,tsum_mul_left]

lemma average_pos (s : ℝ) (hs : 0 < s) (f : C(I,ℝ)) (hf : 0 ≤ f) : 0 ≤ average A s hs f :=
  tsum_nonneg fun n => mul_nonneg (weight_nonneg A hs.le n) (hf _)

def monomial (k : ℕ) : C(I,ℝ) := ⟨fun x => (x:ℝ)^k, by fun_prop⟩

theorem average_monomial (s : ℝ) (hs : 0 < s) (k : ℕ) :
    average A s hs (monomial k) = ((k:ℝ)+1)⁻¹ * mass A (((k:ℝ)+1)*s) := by
  change (∑' n : ℕ, weight A s n * (((n+1:ℕ):ℝ)^(-s))^k) = _
  unfold mass
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ (by positivity : (k:ℝ)+1 ≠ 0),one_mul,← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold weight
  split <;> rename_i h
  · simp only [mul_assoc, ← Real.rpow_mul_natCast (by positivity : 0 ≤ ((n+1:ℕ):ℝ)), ← Real.rpow_add (by positivity : 0 < ((n+1:ℕ):ℝ))]
    congr 2
    ring
  · simp
end BiasDiscrete
end
end

section
open Filter
open scoped Topology

namespace BiasMoments

abbrev I := Set.Icc (0 : ℝ) 1

noncomputable def monomial (k : ℕ) : C(I, ℝ) :=
  ⟨fun x ↦ (x : ℝ) ^ k, continuous_subtype_val.pow k⟩

@[simp] theorem monomial_apply (k : ℕ) (x : I) : monomial k x = (x : ℝ) ^ k := rfl

private theorem abs_apply_le_of_positive (A : C(I, ℝ) →ₗ[ℝ] ℝ)
    (hA : ∀ g, (∀ x, 0 ≤ g x) → 0 ≤ A g) (g : C(I, ℝ)) {r : ℝ}
    (hgr : ‖g‖ ≤ r) : |A g| ≤ r * A 1 := by
  let c : C(I, ℝ) := r • (1 : C(I, ℝ))
  have hc (x : I) : c x = r := by simp [c, smul_eq_mul]
  have hg (x : I) : -r ≤ g x ∧ g x ≤ r := by
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact (g.norm_coe_le_norm x).trans hgr
  have hplus := hA (c + g) (fun x ↦ by
    rw [ContinuousMap.add_apply, hc]
    linarith only [(hg x).1])
  have hminus := hA (c - g) (fun x ↦ by
    rw [ContinuousMap.sub_apply, hc]
    exact sub_nonneg.mpr (hg x).2)
  rw [map_add] at hplus
  rw [map_sub] at hminus
  have hAc : A c = r * A 1 := by simp [c, smul_eq_mul]
  rw [hAc] at hplus hminus
  exact abs_le.mpr ⟨by linarith only [hplus], by linarith only [hminus]⟩

/-- Convergence on monomials implies pointwise convergence of positive linear functionals on
continuous real-valued functions on the unit interval. -/
theorem tendsto_of_moments {ι : Type*} {l : Filter ι}
    (Lᵢ : ι → (C(I, ℝ) →ₗ[ℝ] ℝ)) (L : C(I, ℝ) →ₗ[ℝ] ℝ)
    (hLᵢ : ∀ i f, (∀ x, 0 ≤ f x) → 0 ≤ Lᵢ i f)
    (hL : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ L f)
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ Lᵢ i (monomial k)) l (𝓝 (L (monomial k))))
    (f : C(I, ℝ)) : Tendsto (fun i ↦ Lᵢ i f) l (𝓝 (L f)) := by
  let P := Polynomial.toContinuousMapOnAlgHom (Set.Icc (0 : ℝ) 1)
  have hpoly (p : Polynomial ℝ) : Tendsto (fun i ↦ Lᵢ i (P p)) l (𝓝 (L (P p))) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using hp.add hq
    | monomial k a =>
      have heq : P (Polynomial.monomial k a) = a • monomial k := by
        ext x
        simp [P, smul_eq_mul]
      rw [heq]
      simpa only [map_smul, smul_eq_mul] using tendsto_const_nhds.mul (hmom k)
  have hone : Tendsto (fun i ↦ Lᵢ i 1) l (𝓝 (L 1)) := by
    have hzero : monomial 0 = 1 := by ext x; simp
    simpa only [hzero] using hmom 0
  have hLone : 0 ≤ L 1 := hL 1 (fun x ↦ by simp)
  let B := L 1 + 1
  have hLB : L 1 < B := lt_add_of_pos_right _ zero_lt_one
  have hB : 0 < B := hLone.trans_lt hLB
  have hbound : ∀ᶠ i in l, Lᵢ i 1 < B := (tendsto_order.1 hone).2 B hLB
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  let δ := (ε / 3) / B
  have hδ : 0 < δ := div_pos (by positivity) hB
  have hδB : δ * B = ε / 3 := div_mul_cancel₀ _ hB.ne'
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 f δ hδ
  change ‖P p - f‖ < δ at hp
  filter_upwards [hbound, Metric.tendsto_nhds.1 (hpoly p) (ε / 3) (by positivity)] with i hi hpi
  have herror_i : |Lᵢ i (P p - f)| ≤ ε / 3 := by
    calc
      |Lᵢ i (P p - f)| ≤ δ * Lᵢ i 1 := abs_apply_le_of_positive _ (hLᵢ i) _ hp.le
      _ ≤ δ * B := mul_le_mul_of_nonneg_left hi.le hδ.le
      _ = ε / 3 := hδB
  have herror : |L (P p - f)| ≤ ε / 3 := by
    calc
      |L (P p - f)| ≤ δ * L 1 := abs_apply_le_of_positive _ hL _ hp.le
      _ ≤ δ * B := mul_le_mul_of_nonneg_left hLB.le hδ.le
      _ = ε / 3 := hδB
  rw [abs_le, map_sub] at herror_i herror
  rw [Real.dist_eq, abs_lt] at hpi ⊢
  exact ⟨by linarith only [herror_i.2, herror.1, hpi.1],
    by linarith only [herror_i.1, herror.2, hpi.2]⟩

end BiasMoments
end

section
open Set MeasureTheory

namespace BiasCutoff

abbrev I := Set.Icc (0 : ℝ) 1

private noncomputable def cutoff (a : ℝ) (x : I) : ℝ :=
  if a ≤ (x : ℝ) then (x : ℝ)⁻¹ else 0

noncomputable def w (x : I) : ℝ :=
  if Real.exp (-1) ≤ (x : ℝ) then (x : ℝ)⁻¹ else 0

private theorem integral_cutoff {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    (∫ x : I, cutoff a x ∂volume) = -Real.log a := by
  calc
    (∫ x : I, cutoff a x ∂volume) =
        ∫ x : I, (Icc a 1).indicator (fun y : ℝ => y⁻¹) (x : ℝ) ∂volume := by
      congr 1
      funext x
      simp only [cutoff, indicator_apply, mem_Icc, x.property.2, and_true]
    _ = ∫ x in Icc (0 : ℝ) 1, (Icc a 1).indicator (fun y : ℝ => y⁻¹) x ∂volume :=
      integral_subtype measurableSet_Icc _
    _ = ∫ x in Icc a 1, x⁻¹ ∂volume := by
      rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc ha.le le_rfl)]
    _ = ∫ x in a..1, x⁻¹ ∂volume := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ha₁]
    _ = -Real.log a := by
      have hzero : (0 : ℝ) ∉ uIcc a 1 := by
        rw [uIcc_of_le ha₁]
        exact fun h => ha.not_ge h.1
      rw [integral_inv hzero, Real.log_div one_ne_zero ha.ne', Real.log_one, zero_sub]

theorem integral_w : (∫ x : I, w x ∂volume) = 1 := by
  change (∫ x : I, cutoff (Real.exp (-1)) x ∂volume) = 1
  rw [integral_cutoff (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by norm_num)),
    Real.log_exp, neg_neg]

private theorem continuous_clampedInv {a : ℝ} (ha : 0 < a) :
    Continuous (fun x : I => (max a (x : ℝ))⁻¹) :=
  (continuous_const.max continuous_subtype_val).inv₀ fun x =>
    (ha.trans_le (le_max_left a (x : ℝ))).ne'

private theorem integrable_continuous {f : I → ℝ} (hf : Continuous f) :
    Integrable f volume := by
  simpa only [IntegrableOn, Measure.restrict_univ] using
    (ContinuousOn.integrableOn_compact isCompact_univ hf.continuousOn : IntegrableOn f univ volume)

private theorem integrable_cutoff {a : ℝ} (ha : 0 < a) : Integrable (cutoff a) volume := by
  have h := integrable_continuous (continuous_clampedInv ha)
  have hs : MeasurableSet (Subtype.val ⁻¹' Ici a : Set I) :=
    measurable_subtype_coe measurableSet_Ici
  have he : cutoff a = (Subtype.val ⁻¹' Ici a : Set I).indicator
      (fun x : I => (max a (x : ℝ))⁻¹) := by
    classical
    funext x
    simp only [cutoff, indicator_apply, mem_preimage, mem_Ici]
    split_ifs with hx
    · rw [max_eq_right hx]
    · rfl
  rw [he]
  exact h.indicator hs

private noncomputable def ramp (a b : ℝ) (ha : 0 < a) : C(I, ℝ) where
  toFun x := min 1 (max 0 (((x : ℝ) - a) / (b - a))) * (max a (x : ℝ))⁻¹
  continuous_toFun :=
    (continuous_const.min (continuous_const.max
      ((continuous_subtype_val.sub continuous_const).div_const (b - a)))).mul
      (continuous_clampedInv ha)

private theorem ramp_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : I) :
    cutoff b x ≤ ramp a b ha x ∧ ramp a b ha x ≤ cutoff a x := by
  let q := ((x : ℝ) - a) / (b - a)
  have hd : 0 < b - a := sub_pos.mpr hab
  have hv : 0 ≤ (max a (x : ℝ))⁻¹ :=
    inv_nonneg.mpr (ha.le.trans (le_max_left _ _))
  change cutoff b x ≤ min 1 (max 0 q) * (max a (x : ℝ))⁻¹ ∧
    min 1 (max 0 q) * (max a (x : ℝ))⁻¹ ≤ cutoff a x
  constructor
  · by_cases hbx : b ≤ (x : ℝ)
    · have hq : 1 ≤ q := by
        apply (le_div_iff₀ hd).mpr
        simpa only [one_mul] using sub_le_sub_right hbx a
      simp only [cutoff, if_pos hbx, max_eq_right (zero_le_one.trans hq), min_eq_left hq,
        max_eq_right (hab.le.trans hbx), one_mul, le_refl]
    · rw [cutoff, if_neg hbx]
      exact mul_nonneg (le_min zero_le_one (le_max_left _ _)) hv
  · by_cases hax : a ≤ (x : ℝ)
    · rw [cutoff, if_pos hax, max_eq_right hax]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (min_le_left 1 (max 0 q)) (inv_nonneg.mpr (ha.le.trans hax))
    · have hq : q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hax)) hd.le
      simp only [cutoff, if_neg hax, max_eq_left hq, min_eq_right zero_le_one, zero_mul, le_refl]

theorem exists_continuous_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ f g : C(I, ℝ), (∀ x, f x ≤ w x ∧ w x ≤ g x) ∧
      (1 - ε ≤ ∫ x : I, f x ∂volume) ∧ (∫ x : I, g x ∂volume) ≤ 1 + ε := by
  let δ := min ε (1 / 2 : ℝ)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
  let a := Real.exp (-1 - δ)
  let c := Real.exp (-1)
  let b := Real.exp (-1 + δ)
  have ha : 0 < a := Real.exp_pos _
  have hc : 0 < c := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hac : a < c := Real.exp_lt_exp.mpr (by linarith)
  have hcb : c < b := Real.exp_lt_exp.mpr (by linarith)
  have hb₁ : b ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let f := ramp c b hc
  let g := ramp a c ha
  refine ⟨f, g, fun x => ⟨(ramp_bounds hc hcb x).2, (ramp_bounds ha hac x).1⟩, ?_, ?_⟩
  · have h := integral_mono (integrable_cutoff hb) (integrable_continuous f.continuous)
      (fun x => (ramp_bounds hc hcb x).1)
    rw [integral_cutoff hb hb₁] at h
    change -Real.log (Real.exp (-1 + δ)) ≤ _ at h
    rw [Real.log_exp] at h
    linarith
  · have h := integral_mono (integrable_continuous g.continuous) (integrable_cutoff ha)
      (fun x => (ramp_bounds ha hac x).2)
    rw [integral_cutoff ha (hac.le.trans (hcb.le.trans hb₁))] at h
    change _ ≤ -Real.log (Real.exp (-1 - δ)) at h
    rw [Real.log_exp] at h
    linarith

end BiasCutoff
end

section
open Filter MeasureTheory
open scoped Topology

noncomputable section

namespace BiasContinuous

open BiasDiscrete (I)

def scale (N : ℕ) : ℝ := (Real.log ((N + 2 : ℕ) : ℝ))⁻¹

theorem scale_pos (N : ℕ) : 0 < scale N := by
  apply inv_pos.mpr (Real.log_pos ?_)
  exact_mod_cast (show 1 < N + 2 by omega)

private theorem tendsto_scale : Tendsto scale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))

private def limitFunctional (d : ℝ) : C(I, ℝ) →ₗ[ℝ] ℝ where
  toFun f := d * ∫ x : I, f x
  map_add' f g := by
    have hf : Integrable (fun x : I ↦ f x) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    have hg : Integrable (fun x : I ↦ g x) :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    simp only [ContinuousMap.add_apply, integral_add hf hg, mul_add]
  map_smul' r f := by
    simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul, integral_const_mul]
    exact mul_left_comm d r _

private theorem integral_monomial (k : ℕ) :
    (∫ x : I, BiasMoments.monomial k x) = ((k : ℝ) + 1)⁻¹ := by
  change (∫ x : I, (x : ℝ) ^ k) = _
  rw [integral_subtype measurableSet_Icc (fun x : ℝ ↦ x ^ k), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp [zero_pow (Nat.succ_ne_zero k), one_div]

/-- A right-hand limit for the Dirichlet masses gives convergence of the averages at the
logarithmic scale against every continuous test function. -/
theorem continuous_limit (A : Set ℕ) [DecidablePred (· ∈ A)] {d : ℝ} (hd : 0 ≤ d)
    (h : Tendsto (BiasDiscrete.mass A) (𝓝[>] 0) (𝓝 d)) (f : C(I, ℝ)) :
    Tendsto (fun N : ℕ ↦ BiasDiscrete.average A (scale N) (scale_pos N) f) atTop
      (𝓝 (d * ∫ x : I, f x)) := by
  refine BiasMoments.tendsto_of_moments
    (fun N ↦ BiasDiscrete.average A (scale N) (scale_pos N)) (limitFunctional d) ?_ ?_ ?_ f
  · intro N g hg
    exact BiasDiscrete.average_pos A (scale N) (scale_pos N) g hg
  · intro g hg
    exact mul_nonneg hd (integral_nonneg hg)
  · intro k
    have hscale : Tendsto (fun N ↦ ((k : ℝ) + 1) * scale N) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun N ↦ ?_⟩
      · simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_scale
      · exact mul_pos (by positivity) (scale_pos N)
    have hmonomial : BiasMoments.monomial k = BiasDiscrete.monomial k := by
      ext x
      rfl
    change Tendsto _ atTop (𝓝 (d * ∫ x : I, BiasMoments.monomial k x))
    rw [integral_monomial, mul_comm d]
    simpa only [hmonomial, BiasDiscrete.average_monomial, Function.comp_apply] using
      tendsto_const_nhds.mul (h.comp hscale)

end BiasContinuous
end
end

section
open Filter Finset Topology BiasDiscrete
namespace BiasTruncation
noncomputable section
variable (A : Set ℕ) [DecidablePred (· ∈ A)]

def cutoff (x : I) : ℝ := if Real.exp (-1) ≤ (x:ℝ) then (x:ℝ)⁻¹ else 0

theorem node_ge (N n : ℕ) (hN : 1 < N) :
    Real.exp (-1) ≤ (node (Real.log N)⁻¹ (by positivity) n : ℝ) ↔ n+1 ≤ N := by
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hn : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  change Real.exp (-1) ≤ ((n+1:ℕ):ℝ)^(-(Real.log N)⁻¹) ↔ _
  rw [Real.rpow_def_of_pos hn,Real.exp_le_exp,← neg_le_neg_iff]
  simp only [neg_neg,mul_neg,neg_neg]
  rw [← div_eq_mul_inv,div_le_one hlog,Real.log_le_log_iff hn (by positivity)]
  exact_mod_cast Iff.rfl

theorem weighted_cutoff (N n : ℕ) (hN : 1 < N) :
    weight A (Real.log N)⁻¹ n * cutoff (node (Real.log N)⁻¹ (by positivity) n) =
      if n+1 ≤ N ∧ n+1 ∈ A then ((n+1:ℕ):ℝ)⁻¹ / Real.log N else 0 := by
  unfold weight cutoff
  simp only [node_ge N n hN]
  by_cases hm : n+1 ∈ A <;> by_cases hle : n+1 ≤ N <;>
    simp only [hm,hle,if_true,if_false,and_self,true_and,false_and,mul_zero,zero_mul]
  change (Real.log N)⁻¹ * ((n+1:ℕ):ℝ)^(-(1+(Real.log N)⁻¹)) * (((n+1:ℕ):ℝ)^(-(Real.log N)⁻¹))⁻¹ = _
  rw [mul_assoc,← Real.rpow_neg (by positivity),neg_neg,← Real.rpow_add (by positivity),show -(1+(Real.log N)⁻¹)+(Real.log N)⁻¹ = -1 by ring,Real.rpow_neg_one,div_eq_mul_inv,mul_comm]

/-- At scale `1/log N` the discontinuous observable is exactly the harmonic prefix. -/
theorem tsum_cutoff (N : ℕ) (hN : 1 < N) :
    (∑' n, weight A (Real.log N)⁻¹ n * cutoff (node (Real.log N)⁻¹ (by positivity) n)) =
      ∑ k ≤ N with k ∈ A, (k:ℝ)⁻¹ / Real.log N := by
  classical
  simp_rw [weighted_cutoff A N _ hN]
  rw [tsum_eq_sum (s := range N) (fun n hn => by simp only [mem_range,not_lt] at hn; simp [show ¬n+1 ≤ N by omega])]
  rw [sum_filter, ← Nat.range_succ_eq_Iic, sum_range_succ']
  simp only [Nat.cast_zero,inv_zero,zero_div,ite_self,add_zero]
  apply sum_congr rfl
  intro k hk
  simp [show k+1 ≤ N by simpa using mem_range.mp hk]
end
end BiasTruncation
end

section
open Filter Topology Finset MeasureTheory BiasDiscrete BiasContinuous
noncomputable section
namespace BiasTauberian
variable (A : Set ℕ) [DecidablePred (· ∈ A)]

private def harmonicPrefix (N : ℕ) : ℝ := ∑ k ≤ N with k ∈ A, (k:ℝ)⁻¹ / Real.log N

private theorem sandwich (N : ℕ) (f g : C(I,ℝ))
    (b : ∀ x, f x ≤ BiasCutoff.w x ∧ BiasCutoff.w x ≤ g x) :
    average A (scale N) (scale_pos N) f ≤ harmonicPrefix A (N+2) ∧
    harmonicPrefix A (N+2) ≤ average A (scale N) (scale_pos N) g := by
  let s := scale N
  have hs := scale_pos N
  let mid (n : ℕ) := weight A s n * BiasTruncation.cutoff (node s hs.le n)
  have hm : Summable mid := by
    apply summable_of_ne_finset_zero (s := range (N+2))
    intro n hn
    have hh : ¬n+1 ≤ N+2 := by simp only [mem_range,not_lt] at hn; omega
    exact (BiasTruncation.weighted_cutoff A (N+2) n (by omega)).trans (if_neg (fun h => hh h.1))
  have he : ∑' n, mid n = harmonicPrefix A (N+2) := BiasTruncation.tsum_cutoff A _ (by omega)
  rw [← he]
  exact ⟨(test_summable A hs f).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (b _).1 (weight_nonneg A hs.le n)) hm,
    hm.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (b _).2 (weight_nonneg A hs.le n)) (test_summable A hs g)⟩

/-- A real right limit for the normalized Dirichlet mass gives logarithmic density. -/
theorem hasLogDensity_of_limit {d : ℝ} (h : Tendsto (mass A) (𝓝[>] 0) (𝓝 d)) : A.HasLogDensity d := by
  have hd : 0 ≤ d := by
    apply ge_of_tendsto h
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_nonneg (le_of_lt (show 0 < s from hs)) (tsum_nonneg fun n => by split <;> positivity)
  suffices hv : Tendsto (harmonicPrefix A) atTop (𝓝 d) by
    unfold Set.HasLogDensity
    apply hv.congr
    intro n
    unfold harmonicPrefix
    congr 1
    ext k
    simp
  apply (tendsto_add_atTop_iff_nat 2).mp
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let ε := (d-b)/(2*(d+1))
    have he : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨f,g,bb,hf,_⟩ := BiasCutoff.exists_continuous_bounds he
    have hsmall : d*ε < d-b := by
      dsimp [ε]; rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]; nlinarith [mul_nonneg hd (sub_nonneg.mpr hb.le)]
    have hlim : b < d*(∫ x:I, f x) := by nlinarith [mul_le_mul_of_nonneg_left hf hd]
    filter_upwards [(continuous_limit A hd h f).eventually_const_lt hlim] with n hn
    exact hn.trans_le (sandwich A n f g bb).1
  · intro b hb
    let ε := (b-d)/(2*(d+1))
    have he : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨f,g,bb,_,hg⟩ := BiasCutoff.exists_continuous_bounds he
    have hsmall : d*ε < b-d := by
      dsimp [ε]; rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]; nlinarith [mul_nonneg hd (sub_nonneg.mpr hb.le)]
    have hlim : d*(∫ x:I, g x) < b := by nlinarith [mul_le_mul_of_nonneg_left hg hd]
    filter_upwards [(continuous_limit A hd h g).eventually_lt_const hlim] with n hn
    exact (sandwich A n f g bb).2.trans_lt hn
end BiasTauberian
end
end

theorem OMA.solution : OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R2.H2 := by
  classical
  intro A d h
  exact BiasTauberian.hasLogDensity_of_limit A h
