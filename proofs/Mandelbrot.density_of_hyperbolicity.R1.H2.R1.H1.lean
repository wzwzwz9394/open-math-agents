import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_R1_H2_R1
import Mathlib

/-
# Density of Superattracting Parameters in the Boundary of the Mandelbrot Set

Self-contained zero-Montel proof of `OMA.R_Mandelbrot_density_of_hyperbolicity_R1_H2_R1.H1`.
-/

open Mandelbrot Set Metric Topology Filter Complex
open scoped Classical

namespace MandelbrotCenters

/- ### Section 1: Quadratic iteration, escape bounds, and closedness of `mandelbrotSet` -/

def p (c z : ℂ) : ℂ := z ^ 2 + c
def iter (c : ℂ) (n : ℕ) (z : ℂ) : ℂ := (p c)^[n] z
def P (n : ℕ) (c : ℂ) : ℂ := iter c n 0

lemma iter_zero (c z : ℂ) : iter c 0 z = z := rfl
lemma iter_succ (c : ℂ) (n : ℕ) (z : ℂ) : iter c (n + 1) z = (iter c n z) ^ 2 + c :=
  Function.iterate_succ_apply' (p c) n z
lemma iter_succ' (c : ℂ) (n : ℕ) (z : ℂ) : iter c (n + 1) z = iter c n (z ^ 2 + c) :=
  Function.iterate_succ_apply (p c) n z
lemma iter_add (c : ℂ) (m n : ℕ) (z : ℂ) : iter c (m + n) z = iter c m (iter c n z) :=
  Function.iterate_add_apply (p c) m n z
lemma iter_mul (c : ℂ) (q m : ℕ) (z : ℂ) : (iter c m)^[q] z = iter c (q * m) z := by
  induction q with
  | zero => simp [iter_zero]
  | succ q ih =>
    rw [Function.iterate_succ_apply', ih, ← iter_add, Nat.succ_mul, add_comm]

lemma P_zero (c : ℂ) : P 0 c = 0 := rfl
lemma P_one (c : ℂ) : P 1 c = c := by rw [P, iter_succ, iter_zero]; ring
lemma P_succ (n : ℕ) (c : ℂ) : P (n + 1) c = (P n c) ^ 2 + c := iter_succ c n 0

lemma differentiable_P (n : ℕ) : Differentiable ℂ (P n) := by
  induction n with
  | zero => exact differentiable_const 0
  | succ n ih =>
    have h : P (n + 1) = fun c => (P n c) ^ 2 + c := funext (P_succ n)
    rw [h]
    exact (ih.pow 2).add differentiable_id

lemma continuous_P (n : ℕ) : Continuous (P n) := (differentiable_P n).continuous

lemma continuous_iter_right (c : ℂ) (n : ℕ) : Continuous (fun z => iter c n z) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    have h : (fun z => iter c (n + 1) z) = fun z => (iter c n z) ^ 2 + c := funext (iter_succ c n)
    rw [h]
    exact (ih.pow 2).add continuous_const

lemma tendsto_cobounded_iff_norm {α : Type*} {l : Filter α} {f : α → ℂ} :
    Tendsto f l (Bornology.cobounded ℂ) ↔ Tendsto (fun x => ‖f x‖) l atTop := by
  rw [Metric.cobounded_eq_cocompact]
  constructor
  · intro h; exact tendsto_norm_cocompact_atTop.comp h
  · intro h
    rw [tendsto_iff_forall_eventually_mem]
    intro s hs
    rw [mem_cocompact] at hs
    obtain ⟨K, hK, hKs⟩ := hs
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    filter_upwards [h.eventually (eventually_gt_atTop R)] with x hx
    apply hKs
    intro hxK
    have := hR hxK
    rw [mem_closedBall_zero_iff] at this
    linarith

lemma norm_p_ge {c z : ℂ} (h2 : ‖c‖ ≤ ‖z‖) : ‖z‖ * (‖z‖ - 1) ≤ ‖z ^ 2 + c‖ := by
  have htri : ‖z ^ 2‖ ≤ ‖z ^ 2 + c‖ + ‖c‖ := by
    calc ‖z ^ 2‖ = ‖(z ^ 2 + c) + (-c)‖ := by ring_nf
      _ ≤ ‖z ^ 2 + c‖ + ‖-c‖ := norm_add_le _ _
      _ = ‖z ^ 2 + c‖ + ‖c‖ := by rw [norm_neg]
  rw [norm_pow] at htri
  nlinarith

lemma escape_growth {c z : ℂ} (h1 : 2 < ‖z‖) (h2 : ‖c‖ ≤ ‖z‖) (k : ℕ) :
    ‖z‖ * (‖z‖ - 1) ^ k ≤ ‖iter c k z‖ := by
  induction k with
  | zero => simp [iter_zero]
  | succ k ih =>
    rw [iter_succ]
    have hgt1 : 1 < ‖z‖ - 1 := by linarith
    have hpow : 1 ≤ (‖z‖ - 1) ^ k := one_le_pow₀ hgt1.le
    have hle : ‖z‖ ≤ ‖iter c k z‖ := by
      calc ‖z‖ = ‖z‖ * 1 := (mul_one _).symm
        _ ≤ ‖z‖ * (‖z‖ - 1) ^ k := mul_le_mul_of_nonneg_left hpow (norm_nonneg z)
        _ ≤ ‖iter c k z‖ := ih
    have hstep := norm_p_ge (h2.trans hle)
    calc ‖z‖ * (‖z‖ - 1) ^ (k + 1)
        = (‖z‖ * (‖z‖ - 1) ^ k) * (‖z‖ - 1) := by ring
      _ ≤ ‖iter c k z‖ * (‖iter c k z‖ - 1) :=
          mul_le_mul ih (by linarith) (by linarith) (norm_nonneg _)
      _ ≤ ‖(iter c k z) ^ 2 + c‖ := hstep

lemma tendsto_cobounded_of_escape {c z : ℂ} (h1 : 2 < ‖z‖) (h2 : ‖c‖ ≤ ‖z‖) :
    Tendsto (fun k => iter c k z) atTop (Bornology.cobounded ℂ) := by
  rw [tendsto_cobounded_iff_norm]
  have hgt : 1 < ‖z‖ - 1 := by linarith
  have hlim : Tendsto (fun k : ℕ => ‖z‖ * (‖z‖ - 1) ^ k) atTop atTop :=
    Tendsto.const_mul_atTop (by linarith) (tendsto_pow_atTop_atTop_of_one_lt hgt)
  exact tendsto_atTop_mono (escape_growth h1 h2) hlim

lemma mem_compl_mandelbrotSet_iff_tendsto (c : ℂ) :
    c ∈ mandelbrotSetᶜ ↔ Tendsto (fun k => P k c) atTop (Bornology.cobounded ℂ) := by
  rw [Set.mem_compl_iff, Mandelbrot.mandelbrotSet, Mandelbrot.multibrotSet, Set.mem_ofPred_eq, not_not]
  rfl

lemma mem_compl_mandelbrotSet_iff (c : ℂ) :
    c ∈ mandelbrotSetᶜ ↔ ∃ n, 2 < ‖P n c‖ := by
  rw [mem_compl_mandelbrotSet_iff_tendsto]
  constructor
  · intro h
    rw [tendsto_cobounded_iff_norm] at h
    exact (h.eventually (eventually_gt_atTop (2 : ℝ))).exists
  · rintro ⟨n, hn⟩
    by_cases hc : ‖c‖ ≤ 2
    · have htail := tendsto_cobounded_of_escape hn (hc.trans hn.le)
      have hshift : (fun k => P (k + n) c) = (fun k => iter c k (P n c)) := by
        funext k; exact iter_add c k n 0
      rw [← tendsto_add_atTop_iff_nat n, hshift]
      exact htail
    · push Not at hc
      have htail := tendsto_cobounded_of_escape (c := c) (z := P 1 c)
        (by simpa [P_one] using hc) (by simp [P_one])
      have hshift : (fun k => P (k + 1) c) = (fun k => iter c k (P 1 c)) := by
        funext k; exact iter_add c k 1 0
      rw [← tendsto_add_atTop_iff_nat 1, hshift]
      exact htail

lemma norm_P_le_two_of_mem {c : ℂ} (hc : c ∈ mandelbrotSet) (n : ℕ) : ‖P n c‖ ≤ 2 := by
  by_contra hgt; push Not at hgt
  exact (mem_compl_mandelbrotSet_iff c).2 ⟨n, hgt⟩ hc

lemma isClosed_mandelbrotSet : IsClosed mandelbrotSet := by
  have hopen : IsOpen (mandelbrotSetᶜ) := by
    have heq : mandelbrotSetᶜ = ⋃ n : ℕ, {c : ℂ | 2 < ‖P n c‖} := by
      ext c; rw [mem_compl_mandelbrotSet_iff, Set.mem_iUnion]; rfl
    rw [heq]
    exact isOpen_iUnion fun n => isOpen_lt continuous_const (continuous_P n).norm
  simpa using hopen.isClosed_compl

lemma norm_iter_le (c z : ℂ) (k : ℕ) :
    ‖iter c k z‖ ≤ (2 * max 2 (max ‖c‖ ‖z‖)) ^ (2 ^ k) / 2 := by
  set B : ℝ := 2 * max 2 (max ‖c‖ ‖z‖)
  have hB4 : 4 ≤ B := by
    have : (2 : ℝ) ≤ max 2 (max ‖c‖ ‖z‖) := le_max_left _ _; linarith
  have hcB : ‖c‖ ≤ B / 2 := by
    have : ‖c‖ ≤ max 2 (max ‖c‖ ‖z‖) := (le_max_left _ _).trans (le_max_right _ _); linarith
  have hzB : ‖z‖ ≤ B / 2 := by
    have : ‖z‖ ≤ max 2 (max ‖c‖ ‖z‖) := (le_max_right _ _).trans (le_max_right _ _); linarith
  induction k with
  | zero => simpa [iter_zero] using hzB
  | succ k ih =>
    rw [iter_succ]
    have hpow_ge : B ≤ B ^ (2 ^ k) :=
      calc B = B ^ 1 := (pow_one B).symm
        _ ≤ B ^ (2 ^ k) := pow_le_pow_right₀ (by linarith) Nat.one_le_two_pow
    have hsq : (B ^ (2 ^ k)) ^ 2 = B ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]
    have htri : ‖(iter c k z) ^ 2 + c‖ ≤ ‖iter c k z‖ ^ 2 + ‖c‖ :=
      (norm_add_le ((iter c k z) ^ 2) c).trans_eq (by rw [norm_pow])
    have h1 : ‖iter c k z‖ ^ 2 ≤ (B ^ (2 ^ k) / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ih 2
    have h2 : B / 2 ≤ B ^ (2 ^ (k + 1)) / 4 := by rw [← hsq]; nlinarith
    calc ‖(iter c k z) ^ 2 + c‖
        ≤ ‖iter c k z‖ ^ 2 + ‖c‖ := htri
      _ ≤ (B ^ (2 ^ k) / 2) ^ 2 + B / 2 := add_le_add h1 hcB
      _ = B ^ (2 ^ (k + 1)) / 4 + B / 2 := by rw [div_pow, hsq]; norm_num
      _ ≤ B ^ (2 ^ (k + 1)) / 4 + B ^ (2 ^ (k + 1)) / 4 := add_le_add le_rfl h2
      _ = B ^ (2 ^ (k + 1)) / 2 := by ring

lemma escape_double_exp {c z : ℂ} (h4 : 4 < ‖z‖) (hc : ‖c‖ ≤ ‖z‖) (m : ℕ) :
    ((1 / 2 : ℝ) * ‖z‖) ^ (2 ^ m) ≤ (1 / 2 : ℝ) * ‖iter c m z‖ := by
  induction m with
  | zero => simp [iter_zero]
  | succ m ih =>
    have hle_z : ‖z‖ ≤ ‖iter c m z‖ := by
      have hgt : 1 < ‖z‖ - 1 := by linarith
      have hpow : 1 ≤ (‖z‖ - 1) ^ m := one_le_pow₀ hgt.le
      calc ‖z‖ = ‖z‖ * 1 := (mul_one _).symm
        _ ≤ ‖z‖ * (‖z‖ - 1) ^ m := mul_le_mul_of_nonneg_left hpow (norm_nonneg z)
        _ ≤ ‖iter c m z‖ := escape_growth (by linarith) hc m
    have hstep : (1 / 2 : ℝ) * ‖iter c m z‖ ^ 2 ≤ ‖iter c (m + 1) z‖ := by
      rw [iter_succ]
      have h1 := norm_p_ge (c := c) (z := iter c m z) (hc.trans hle_z)
      nlinarith
    rw [pow_succ, pow_mul]
    calc (((1 / 2 : ℝ) * ‖z‖) ^ (2 ^ m)) ^ 2
        ≤ ((1 / 2 : ℝ) * ‖iter c m z‖) ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
      _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖iter c m z‖ ^ 2) := by ring
      _ ≤ (1 / 2 : ℝ) * ‖iter c (m + 1) z‖ := mul_le_mul_of_nonneg_left hstep (by norm_num)

/- ### Section 2: Disk logarithm `L_disk` -/

noncomputable def L_disk (g : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ζ * (deriv g ((t : ℂ) * ζ) / g ((t : ℂ) * ζ))

lemma L_disk_zero (g : ℂ → ℂ) : L_disk g 0 = 0 := by simp [L_disk]

lemma hasDerivAt_L_disk {ρ : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 ρ)) (hgnz : ∀ ζ ∈ ball 0 ρ, g ζ ≠ 0)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ ball 0 ρ) :
    HasDerivAt (L_disk g) (deriv g ζ₀ / g ζ₀) ζ₀ := by
  let h : ℂ → ℂ := fun w => deriv g w / g w
  have hg_an : AnalyticOnNhd ℂ g (ball 0 ρ) := hg.analyticOnNhd isOpen_ball
  have hh_an : AnalyticOnNhd ℂ h (ball 0 ρ) := fun w hw => (hg_an.deriv w hw).div (hg_an w hw) (hgnz w hw)
  have hh_diff : DifferentiableOn ℂ h (ball 0 ρ) := hh_an.differentiableOn
  have hdh_cont : ContinuousOn (deriv h) (ball 0 ρ) := hh_an.deriv.continuousOn
  have hζ₀_lt : ‖ζ₀‖ < ρ := by simpa [mem_ball_zero_iff] using hζ₀
  set δ : ℝ := (ρ - ‖ζ₀‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hcb_ball : closedBall ζ₀ δ ⊆ ball 0 ρ := by
    intro w hw
    rw [mem_ball_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hw
    have htri : ‖w‖ ≤ ‖w - ζ₀‖ + ‖ζ₀‖ := by simpa using norm_add_le (w - ζ₀) ζ₀
    dsimp [δ] at hw; linarith
  have hscale_mem : ∀ ζ ∈ closedBall ζ₀ δ, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * ζ ∈ ball 0 ρ := by
    intro ζ hζ t ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hζ_lt : ‖ζ‖ < ρ := by simpa [mem_ball_zero_iff] using hcb_ball hζ
    calc t * ‖ζ‖ ≤ 1 * ‖ζ‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg ζ)
      _ = ‖ζ‖ := one_mul _
      _ < ρ := hζ_lt
  let F : ℂ → ℝ → ℂ := fun ζ t => ζ * h ((t : ℂ) * ζ)
  let F' : ℂ → ℝ → ℂ := fun ζ t => h ((t : ℂ) * ζ) + ζ * (deriv h ((t : ℂ) * ζ) * (t : ℂ))
  have hF'_cont : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2) (closedBall ζ₀ δ ×ˢ Icc (0 : ℝ) 1) := by
    have hmul : Continuous (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) :=
      (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst
    have hmaps : MapsTo (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1)
        (closedBall ζ₀ δ ×ˢ Icc (0 : ℝ) 1) (ball 0 ρ) := fun p hp => hscale_mem p.1 hp.1 p.2 hp.2
    have h1 := hh_diff.continuousOn.comp hmul.continuousOn hmaps
    have h2 := hdh_cont.comp hmul.continuousOn hmaps
    exact h1.add (continuous_fst.continuousOn.mul (h2.mul (Complex.continuous_ofReal.comp continuous_snd).continuousOn))
  have hK : IsCompact (closedBall ζ₀ δ ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall ζ₀ δ).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'_cont
  have hderiv_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
    (F := F) (F' := F') (bound := fun _ => M) (s := ball ζ₀ δ) (x₀ := ζ₀)
    (isOpen_ball.mem_nhds (mem_ball_self hδ))
    (by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with ζ hζ
      rw [uIoc_of_le zero_le_one]
      have hmaps : MapsTo (fun t : ℝ => (t : ℂ) * ζ) (Ioc 0 1) (ball 0 ρ) :=
        fun t ht => hscale_mem ζ (ball_subset_closedBall hζ) t (Ioc_subset_Icc_self ht)
      have hc : ContinuousOn (F ζ) (Ioc 0 1) :=
        continuousOn_const.mul (hh_diff.continuousOn.comp
          (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps)
      exact hc.aestronglyMeasurable measurableSet_Ioc)
    (by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      have hmaps : MapsTo (fun t : ℝ => (t : ℂ) * ζ₀) (Icc 0 1) (ball 0 ρ) :=
        fun t ht => hscale_mem ζ₀ (mem_closedBall_self hδ.le) t ht
      exact continuousOn_const.mul (hh_diff.continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps))
    (by
      have hcF' : ContinuousOn (fun t : ℝ => F' ζ₀ t) (Icc 0 1) :=
        hF'_cont.comp (f := fun t : ℝ => (ζ₀, t)) (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht => ⟨mem_closedBall_self hδ.le, ht⟩)
      rw [uIoc_of_le zero_le_one]
      exact (hcF'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (Eventually.of_forall fun t ht ζ hζ => by
      rw [uIoc_of_le zero_le_one] at ht
      exact hM (ζ, t) ⟨ball_subset_closedBall hζ, Ioc_subset_Icc_self ht⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t ht ζ hζ => by
      rw [uIoc_of_le zero_le_one] at ht
      have hmem : (t : ℂ) * ζ ∈ ball 0 ρ := hscale_mem ζ (ball_subset_closedBall hζ) t (Ioc_subset_Icc_self ht)
      have hdh : HasDerivAt h (deriv h ((t : ℂ) * ζ)) ((t : ℂ) * ζ) :=
        (hh_diff.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun w : ℂ => (t : ℂ) * w) ((t : ℂ) * 1) ζ :=
        (hasDerivAt_id ζ).const_mul (t : ℂ)
      have hcomp : HasDerivAt (fun w : ℂ => h ((t : ℂ) * w)) (deriv h ((t : ℂ) * ζ) * (t : ℂ)) ζ :=
        (hdh.comp ζ hlin).congr_deriv (by ring)
      exact ((hasDerivAt_id ζ).mul hcomp).congr_deriv (by dsimp [F']; ring))
  have hFTC : (∫ t in (0 : ℝ)..1, F' ζ₀ t) = h ζ₀ := by
    have hderiv_t : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => (s : ℂ) * h ((s : ℂ) * ζ₀)) (F' ζ₀ t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hmem : (t : ℂ) * ζ₀ ∈ ball 0 ρ := hscale_mem ζ₀ (mem_closedBall_self hδ.le) t ht
      have hdh : HasDerivAt h (deriv h ((t : ℂ) * ζ₀)) ((t : ℂ) * ζ₀) :=
        (hh_diff.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hofR : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      have hcomp : HasDerivAt (fun s : ℝ => h ((s : ℂ) * ζ₀)) (deriv h ((t : ℂ) * ζ₀) * ζ₀) t := by
        have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * ζ₀) (1 * ζ₀) t := hofR.mul_const ζ₀
        have h3 := (hdh.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h2
        refine h3.congr_deriv ?_
        simp [mul_comm]
      exact (hofR.mul hcomp).congr_deriv (by simp only [F']; ring)
    have hintF' : IntervalIntegrable (F' ζ₀) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact hF'_cont.comp (f := fun t : ℝ => (ζ₀, t)) (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨mem_closedBall_self hδ.le, ht⟩)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hintF']
    simp
  have hL_eq : L_disk g = fun ζ => ∫ t in (0 : ℝ)..1, F ζ t := rfl
  rw [hL_eq]
  exact hderiv_int.2.congr_deriv hFTC

lemma exp_L_disk {ρ : ℝ} {g : ℂ → ℂ} (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (ball 0 ρ)) (hg0 : g 0 = 1)
    (hgnz : ∀ ζ ∈ ball 0 ρ, g ζ ≠ 0) {ζ : ℂ} (hζ : ζ ∈ ball 0 ρ) :
    Complex.exp (L_disk g ζ) = g ζ := by
  let u : ℂ → ℂ := fun w => g w * Complex.exp (-L_disk g w)
  have hu_deriv : ∀ w ∈ ball 0 ρ, HasDerivAt u 0 w := by
    intro w hw
    have hdg : HasDerivAt g (deriv g w) w := (hg.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hdL : HasDerivAt (L_disk g) (deriv g w / g w) w := hasDerivAt_L_disk hg hgnz hw
    have hdexp : HasDerivAt (fun z => Complex.exp (-L_disk g z))
        (Complex.exp (-L_disk g w) * (-(deriv g w / g w))) w :=
      (Complex.hasDerivAt_exp (-L_disk g w)).comp w hdL.neg
    refine (hdg.mul hdexp).congr_deriv ?_
    have hne : g w ≠ 0 := hgnz w hw
    field_simp [hne]; ring
  have hu_const : u ζ = u 0 :=
    (convex_ball (0 : ℂ) ρ).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hu_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_ball hw, (hu_deriv w hw).hasFDerivAt.fderiv]
        ext; simp)
      hζ (mem_ball_self hρ)
  have hu0 : u 0 = 1 := by simp [u, hg0, L_disk_zero]
  rw [hu0] at hu_const
  calc Complex.exp (L_disk g ζ) = 1 * Complex.exp (L_disk g ζ) := (one_mul _).symm
    _ = u ζ * Complex.exp (L_disk g ζ) := by rw [hu_const]
    _ = g ζ * (Complex.exp (-L_disk g ζ) * Complex.exp (L_disk g ζ)) := by dsimp [u]; ring
    _ = g ζ := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/- ### Section 3: Diagonal Arzelà–Ascoli on `closedBall x r` -/

lemma exists_uniform_subseq {x : ℂ} {r B : ℝ} (hr : 0 < r)
    {L : NNReal} {f : ℕ → ℂ → ℂ}
    (hbd : ∀ n, ∀ c ∈ closedBall x r, ‖f n c‖ ≤ B)
    (hlip : ∀ n, LipschitzOnWith L (f n) (closedBall x r)) :
    ∃ (σ : ℕ → ℕ) (fLim : ℂ → ℂ), StrictMono σ ∧ (∀ k, 1 ≤ σ k) ∧
      TendstoUniformlyOn (fun k => f (σ k)) fLim atTop (closedBall x r) := by
  let K : Set ℂ := closedBall x r
  have hK_comp : IsCompact K := isCompact_closedBall x r
  have hK_ne : Nonempty K := ⟨⟨x, mem_closedBall_self hr.le⟩⟩
  obtain ⟨q', hq'_dense⟩ := TopologicalSpace.exists_dense_seq K
  let q : ℕ → ℂ := fun j => (q' j).1
  have hq_mem : ∀ j, q j ∈ K := fun j => (q' j).2
  -- Recursive nested extraction so f (τ (m+1) k) (q m) converges
  let step : (m : ℕ) → (acc : { τ : ℕ → ℕ // StrictMono τ ∧ ∀ k, 1 ≤ τ k }) →
      { τ' : ℕ → ℕ // StrictMono τ' ∧ (∀ k, 1 ≤ τ' k) ∧
        (∃ a, Tendsto (fun k => f (τ' k) (q m)) atTop (𝓝 a)) ∧
        (∃ φ : ℕ → ℕ, StrictMono φ ∧ τ' = fun k => acc.1 (φ k)) } := by
    intro m ⟨τ, hτ_mono, hτ_ge1⟩
    have hmem : ∀ k, f (τ k) (q m) ∈ closedBall (0 : ℂ) B := fun k => by
      rw [mem_closedBall_zero_iff]; exact hbd (τ k) (q m) (hq_mem m)
    have hex := (isCompact_closedBall (0 : ℂ) B).tendsto_subseq hmem
    let φ : ℕ → ℕ := Classical.choose (Classical.choose_spec hex).2
    have hφ_spec := Classical.choose_spec (Classical.choose_spec hex).2
    refine ⟨fun k => τ (φ k), hτ_mono.comp hφ_spec.1, fun k => hτ_ge1 (φ k),
      ⟨Classical.choose hex, hφ_spec.2⟩, ⟨φ, hφ_spec.1, rfl⟩⟩
  let seq : ℕ → { τ : ℕ → ℕ // StrictMono τ ∧ ∀ k, 1 ≤ τ k } :=
    Nat.rec ⟨fun k => k + 1, fun _ _ h => Nat.add_lt_add_right h 1, fun k => Nat.succ_pos k⟩
      (fun m acc => let s := step m acc; ⟨s.1, s.2.1, s.2.2.1⟩)
  let τ : ℕ → ℕ → ℕ := fun m => (seq m).1
  have hτ_mono : ∀ m, StrictMono (τ m) := fun m => (seq m).2.1
  have hτ_ge1 : ∀ m k, 1 ≤ τ m k := fun m => (seq m).2.2
  have hτ_step : ∀ m, ∃ φ : ℕ → ℕ, StrictMono φ ∧ τ (m + 1) = fun k => τ m (φ k) :=
    fun m => (step m (seq m)).2.2.2.2
  have hτ_conv : ∀ m, ∃ a, Tendsto (fun k => f (τ (m + 1) k) (q m)) atTop (𝓝 a) :=
    fun m => (step m (seq m)).2.2.2.1
  have hτ_sub : ∀ m n, m ≤ n → ∃ φ : ℕ → ℕ, StrictMono φ ∧ τ n = fun k => τ m (φ k) := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step n hmn ih =>
      obtain ⟨φ₁, hφ₁, h1⟩ := ih
      obtain ⟨φ₂, hφ₂, h2⟩ := hτ_step n
      exact ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, by rw [h2, h1]; rfl⟩
  let σ : ℕ → ℕ := fun k => τ k k
  have hσ_mono : StrictMono σ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    obtain ⟨φ, hφ, heq⟩ := hτ_step k
    dsimp [σ]
    rw [heq]
    have hlt : k < φ (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self k) (hφ.id_le (k + 1))
    exact hτ_mono k hlt
  have hσ_ge1 : ∀ k, 1 ≤ σ k := fun k => hτ_ge1 k k
  have hσ_conv_q : ∀ j, CauchySeq (fun k => f (σ k) (q j)) := by
    intro j
    obtain ⟨a, ha⟩ := hτ_conv j
    have hlim : Tendsto (fun k => f (σ (k + (j + 1))) (q j)) atTop (𝓝 a) := by
      have hidx : ∀ k, ∃ m, k + (j + 1) ≤ m ∧ σ (k + (j + 1)) = τ (j + 1) m := by
        intro k
        obtain ⟨φ, hφ, heq⟩ := hτ_sub (j + 1) (k + (j + 1)) (Nat.le_add_left _ _)
        refine ⟨φ (k + (j + 1)), hφ.id_le _, ?_⟩
        dsimp [σ]; rw [heq]
      choose idx hidx_ge hidx_eq using hidx
      have hidx_top : Tendsto idx atTop atTop :=
        tendsto_atTop_mono hidx_ge (tendsto_add_atTop_nat (j + 1))
      have := ha.comp hidx_top
      simpa only [Function.comp_def, ← hidx_eq] using this
    exact ((tendsto_add_atTop_iff_nat (j + 1)).mp hlim).cauchySeq
  -- Uniform Cauchy on K via finite δ-net from dense sequence q
  have hucauchy : ∀ ε > 0, ∃ N : ℕ, ∀ k₁ ≥ N, ∀ k₂ ≥ N, ∀ c ∈ K,
      dist (f (σ k₁) c) (f (σ k₂) c) < ε := by
    intro ε hε
    set δ : ℝ := ε / (3 * ((L : ℝ) + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hcov : K ⊆ ⋃ j : ℕ, ball (q j) δ := by
      intro c hc
      have hmem : (⟨c, hc⟩ : K) ∈ closure (range q') := hq'_dense ⟨c, hc⟩
      obtain ⟨y, ⟨j, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hmem δ hδ
      rw [Subtype.dist_eq] at hy
      exact mem_iUnion.mpr ⟨j, by simpa [mem_ball, q] using hy⟩
    obtain ⟨F, hF⟩ := hK_comp.elim_finite_subcover (fun j : ℕ => ball (q j) δ)
      (fun _ => isOpen_ball) hcov
    have hN_each : ∀ j : ℕ, ∃ N : ℕ, ∀ k₁ ≥ N, ∀ k₂ ≥ N,
        dist (f (σ k₁) (q j)) (f (σ k₂) (q j)) < ε / 3 := fun j =>
      Metric.cauchySeq_iff.mp (hσ_conv_q j) (ε / 3) (by linarith)
    choose Nj hNj using hN_each
    refine ⟨F.sup Nj, fun k₁ hk₁ k₂ hk₂ c hc => ?_⟩
    have hcF := hF hc
    simp only [mem_iUnion, exists_prop] at hcF
    obtain ⟨j, hjF, hcj⟩ := hcF
    have hkj1 : Nj j ≤ k₁ := (Finset.le_sup hjF).trans hk₁
    have hkj2 : Nj j ≤ k₂ := (Finset.le_sup hjF).trans hk₂
    have hd1 : dist (f (σ k₁) c) (f (σ k₁) (q j)) ≤ (L : ℝ) * dist c (q j) :=
      (hlip (σ k₁)).dist_le_mul c hc (q j) (hq_mem j)
    have hd2 : dist (f (σ k₂) (q j)) (f (σ k₂) c) ≤ (L : ℝ) * dist (q j) c :=
      (hlip (σ k₂)).dist_le_mul (q j) (hq_mem j) c hc
    have hdm : dist (f (σ k₁) (q j)) (f (σ k₂) (q j)) < ε / 3 := hNj j k₁ hkj1 k₂ hkj2
    have hLδ : (L : ℝ) * dist c (q j) ≤ ε / 3 := by
      have hlt : dist c (q j) < δ := hcj
      calc (L : ℝ) * dist c (q j) ≤ (L : ℝ) * δ := mul_le_mul_of_nonneg_left hlt.le L.coe_nonneg
        _ ≤ ((L : ℝ) + 1) * δ := by nlinarith [hδ]
        _ = ε / 3 := by dsimp [δ]; field_simp
    have htri := dist_triangle4 (f (σ k₁) c) (f (σ k₁) (q j)) (f (σ k₂) (q j)) (f (σ k₂) c)
    rw [dist_comm (q j) c] at hd2
    linarith
  let fLim : ℂ → ℂ := fun c => limUnder atTop (fun k => f (σ k) c)
  have hpt : ∀ c ∈ K, Tendsto (fun k => f (σ k) c) atTop (𝓝 (fLim c)) := by
    intro c hc
    have hcauchy : CauchySeq (fun k => f (σ k) c) :=
      Metric.cauchySeq_iff.mpr fun ε hε =>
        (hucauchy ε hε).imp fun N hN k₁ hk₁ k₂ hk₂ => hN k₁ hk₁ k₂ hk₂ c hc
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
    have heq : fLim c = a := ha.limUnder_eq
    rwa [heq]
  refine ⟨σ, fLim, hσ_mono, hσ_ge1, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hucauchy (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with k hk c hc
  have hle : dist (fLim c) (f (σ k) c) ≤ ε / 2 := by
    have hlim : Tendsto (fun m => dist (f (σ m) c) (f (σ k) c)) atTop (𝓝 (dist (fLim c) (f (σ k) c))) :=
      (hpt c hc).dist tendsto_const_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (hN m hm k hk c hc).le
  linarith

/- ### Section 4: Local open mapping for non-constant holomorphic `f` on `ball x ρ` -/

lemma exists_norm_lt_one_of_holomorphic {x : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball x ρ)) (hx : ‖f x‖ ≤ 1)
    (hgt : ∃ c₂ ∈ ball x ρ, 1 < ‖f c₂‖) :
    ∃ c₀ ∈ ball x ρ, ‖f c₀‖ < 1 := by
  by_cases hlt : ‖f x‖ < 1
  · exact ⟨x, mem_ball_self hρ, hlt⟩
  · have hfx_eq : ‖f x‖ = 1 := le_antisymm hx (not_lt.mp hlt)
    have hfx_ne : f x ≠ 0 := by intro h0; rw [h0, norm_zero] at hfx_eq; norm_num at hfx_eq
    have hf_an : AnalyticOnNhd ℂ (fun c => f c - f x) (ball x ρ) :=
      (hf.sub (differentiableOn_const (f x))).analyticOnNhd isOpen_ball
    have hnot_const : ¬ ∀ᶠ c in 𝓝 x, f c - f x = 0 := by
      intro hev
      have heq0 : EqOn (fun c => f c - f x) 0 (ball x ρ) :=
        hf_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
          (convex_ball x ρ).isPreconnected (mem_ball_self hρ) hev
      obtain ⟨c₂, hc₂, hc₂_gt⟩ := hgt
      have hfc2 : f c₂ = f x := sub_eq_zero.mp (heq0 hc₂)
      rw [hfc2, hfx_eq] at hc₂_gt
      linarith
    obtain ⟨k, g, hg_an, hg_ne, hfeq⟩ :=
      ((hf_an x (mem_ball_self hρ)).exists_eventuallyEq_pow_smul_nonzero_iff).2 hnot_const
    have hfeq' : ∀ᶠ c in 𝓝 x, f c - f x = (c - x) ^ k * g c := by simpa [smul_eq_mul] using hfeq
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk : k = 0 := by omega
      subst hk
      have h0 := hfeq'.self_of_nhds
      simp at h0
      exact hg_ne h0.symm
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let h : ℂ → ℂ := fun c =>
      Complex.exp (Complex.log (g x) / (k : ℂ)) * Complex.exp (Complex.log (g c / g x) / (k : ℂ))
    have hgx_slit : g x / g x ∈ Complex.slitPlane := by
      rw [div_self hg_ne]; simp [Complex.mem_slitPlane_iff]
    have hgc_slit : ∀ᶠ c in 𝓝 x, g c / g x ∈ Complex.slitPlane :=
      ((hg_an.continuousAt.tendsto.div_const (g x)).eventually (Complex.isOpen_slitPlane.mem_nhds hgx_slit))
    have hh_pow_ev : ∀ᶠ c in 𝓝 x, (h c) ^ k = g c := by
      filter_upwards [hgc_slit] with c hslit
      have hgz_ne : g c / g x ≠ 0 := Complex.slitPlane_ne_zero hslit
      dsimp [h]
      rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have h1 : (k : ℂ) * (Complex.log (g x) / (k : ℂ)) = Complex.log (g x) := by field_simp [hkC]
      have h2 : (k : ℂ) * (Complex.log (g c / g x) / (k : ℂ)) = Complex.log (g c / g x) := by field_simp [hkC]
      rw [h1, h2, Complex.exp_log hg_ne, Complex.exp_log hgz_ne, mul_div_cancel₀ _ hg_ne]
    have hlog_slit_an : AnalyticAt ℂ Complex.log (g x / g x) :=
      (DifferentiableOn.analyticOnNhd
        (fun z hz => (Complex.differentiableAt_log hz).differentiableWithinAt)
        Complex.isOpen_slitPlane) (g x / g x) hgx_slit
    have hh_an : AnalyticAt ℂ h x := by
      have h1 : AnalyticAt ℂ (fun c => g c / g x) x := hg_an.div analyticAt_const hg_ne
      have hlog_an : AnalyticAt ℂ (fun c => Complex.log (g c / g x)) x :=
        hlog_slit_an.comp (f := fun c => g c / g x) h1
      exact analyticAt_const.mul ((hlog_an.div analyticAt_const hkC).cexp)
    let u : ℂ → ℂ := fun c => (c - x) * h c
    have hh_x : h x ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have hu_sderiv : HasStrictDerivAt u (h x) x := by
      have h1 : HasStrictDerivAt (fun c : ℂ => c - x) 1 x := (hasStrictDerivAt_id x).sub_const x
      have h2 : HasStrictDerivAt h (deriv h x) x := hh_an.hasStrictDerivAt
      exact (h1.mul h2).congr_deriv (by ring)
    let e := (hu_sderiv.hasStrictFDerivAt_equiv hh_x).toOpenPartialHomeomorph u
    have he_src : x ∈ e.source := (hu_sderiv.hasStrictFDerivAt_equiv hh_x).mem_toOpenPartialHomeomorph_source
    have he_tgt : 0 ∈ e.target := by
      have := (hu_sderiv.hasStrictFDerivAt_equiv hh_x).image_mem_toOpenPartialHomeomorph_target
      simpa [u] using this
    have hgood_ev : ∀ᶠ c in 𝓝 x, c ∈ ball x ρ ∧ f c - f x = (u c) ^ k := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ), hfeq', hh_pow_ev] with c hc hfe hhp
      exact ⟨hc, by rw [hfe, ← hhp, ← mul_pow]⟩
    obtain ⟨V, hV_sub, hV_open, hxV⟩ := _root_.eventually_nhds_iff.mp hgood_ev
    have hpre_open : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hV_open
    have h0_pre : (0 : ℂ) ∈ e.target ∩ e.symm ⁻¹' V := by
      refine ⟨he_tgt, ?_⟩
      have : e.symm 0 = x := by
        have := e.left_inv he_src; simpa [e, u] using this
      rw [mem_preimage, this]; exact hxV
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_pre
    set δ : ℝ := min (1 / 2) (η ^ k / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos (pow_pos hη_pos k))
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hδ_lt_ηk : δ < η ^ k := lt_of_le_of_lt (min_le_right _ _) (half_lt_self (pow_pos hη_pos k))
    let w : ℂ := ((1 - δ : ℝ) : ℂ) * f x
    have hw_sub : w - f x = ((-δ : ℝ) : ℂ) * f x := by
      dsimp [w]; push_cast; ring
    have hw_sub_ne : w - f x ≠ 0 := by
      rw [hw_sub]; exact mul_ne_zero (by simp [hδ_pos.ne']) hfx_ne
    have hw_sub_norm : ‖w - f x‖ = δ := by
      rw [hw_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos, hfx_eq, mul_one]
    let ζ : ℂ := Complex.exp (Complex.log (w - f x) / (k : ℂ))
    have hζ_pow : ζ ^ k = w - f x := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have : (k : ℂ) * (Complex.log (w - f x) / (k : ℂ)) = Complex.log (w - f x) := by field_simp [hkC]
      rw [this, Complex.exp_log hw_sub_ne]
    have hζ_ball : ζ ∈ ball (0 : ℂ) η := by
      rw [mem_ball_zero_iff]
      have hpow : ‖ζ‖ ^ k < η ^ k := by rw [← norm_pow, hζ_pow, hw_sub_norm]; exact hδ_lt_ηk
      by_contra hge; push Not at hge
      have := pow_le_pow_left₀ hη_pos.le hge k
      linarith
    have hζ_tgt : ζ ∈ e.target := (hη_ball hζ_ball).1
    have hc0_V : e.symm ζ ∈ V := (hη_ball hζ_ball).2
    refine ⟨e.symm ζ, (hV_sub _ hc0_V).1, ?_⟩
    have hfc0 : f (e.symm ζ) = w := by
      have h1 := (hV_sub _ hc0_V).2
      have h2 : u (e.symm ζ) = ζ := e.right_inv hζ_tgt
      rw [h2, hζ_pow] at h1
      linear_combination h1
    rw [hfc0]
    dsimp [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hfx_eq, mul_one]
    linarith

/- ### Section 5: Contraction contradiction for superexponential returns to `0` -/

lemma superexp_decay {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ => (6 : ℝ) ^ n * r ^ (2 ^ n)) atTop (𝓝 0) := by
  have h1r : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (12 : ℝ) ≤ (r⁻¹) ^ N := by
    have hlim := tendsto_pow_atTop_atTop_of_one_lt h1r
    exact (hlim.eventually (eventually_ge_atTop (12 : ℝ))).exists
  have hN1 : (r : ℝ) ^ N ≤ 1 / 12 := by
    rw [inv_pow] at hN
    have hrN : 0 < r ^ N := pow_pos hr0 N
    have := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 12) hrN).mp hN
    linarith
  have hsq_le : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h4 : 4 ≤ n
      · have ih' := ih h4
        have hstep : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
        calc (n + 1) ^ 2 ≤ 2 * n ^ 2 := hstep
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih'
          _ = 2 ^ (n + 1) := by rw [pow_succ, mul_comm]
      · have : n = 3 := by omega
        subst this; norm_num
  have hhalf : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hhalf
  filter_upwards [eventually_ge_atTop (max N 4)] with n hn
  have hnN : N ≤ n := (le_max_left N 4).trans hn
  have hn4 : 4 ≤ n := (le_max_right N 4).trans hn
  have hmul_le : n * N ≤ 2 ^ n := by
    calc n * N ≤ n * n := Nat.mul_le_mul_left n hnN
      _ = n ^ 2 := (sq n).symm
      _ ≤ 2 ^ n := hsq_le n hn4
  have hr_pow : r ^ (2 ^ n) ≤ (1 / 12 : ℝ) ^ n := by
    calc r ^ (2 ^ n) ≤ r ^ (n * N) := pow_le_pow_of_le_one hr0.le hr1.le hmul_le
      _ = (r ^ N) ^ n := by rw [mul_comm, pow_mul]
      _ ≤ (1 / 12 : ℝ) ^ n := pow_le_pow_left₀ (pow_nonneg hr0.le N) hN1 n
  calc (6 : ℝ) ^ n * r ^ (2 ^ n)
      ≤ (6 : ℝ) ^ n * (1 / 12 : ℝ) ^ n := mul_le_mul_of_nonneg_left hr_pow (by positivity)
    _ = (6 * (1 / 12 : ℝ)) ^ n := (mul_pow 6 (1 / 12) n).symm
    _ = (1 / 2 : ℝ) ^ n := by norm_num

lemma iter_contraction_of_small_return {c₀ : ℂ} (hc₀ : c₀ ∈ mandelbrotSet)
    {m : ℕ} (hm : 1 ≤ m) (hPm_ne : P m c₀ ≠ 0)
    (hPm_small : ‖P m c₀‖ < 1 / (16 * (6 : ℝ) ^ m)) :
    ∃ η > 0, ∀ᶠ n : ℕ in atTop, η ≤ ‖P n c₀‖ := by
  set δ : ℝ := 1 / (4 * (6 : ℝ) ^ m)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have h6m : (1 : ℝ) ≤ 6 ^ m := one_le_pow₀ (by norm_num)
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- Induction on j ≤ m for Lipschitz bound and ‖iter c₀ j z‖ ≤ 3
  have hind : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      ∀ z₁ ∈ closedBall (0 : ℂ) δ, ∀ z₂ ∈ closedBall (0 : ℂ) δ,
        ‖iter c₀ j z₁ - iter c₀ j z₂‖ ≤ (2 * δ) * (6 : ℝ) ^ (j - 1) * ‖z₁ - z₂‖ ∧
        ‖iter c₀ j z₁‖ ≤ 3 := by
    intro j hj1 hjm
    induction j with
    | zero => omega
    | succ j ih =>
      intro z₁ hz₁ z₂ hz₂
      rw [mem_closedBall_zero_iff] at hz₁ hz₂
      cases j with
      | zero =>
        simp only [Nat.add_sub_cancel, pow_zero, mul_one, iter_succ, iter_zero]
        have hdiff : ‖(z₁ ^ 2 + c₀) - (z₂ ^ 2 + c₀)‖ ≤ 2 * δ * ‖z₁ - z₂‖ := by
          rw [show (z₁ ^ 2 + c₀) - (z₂ ^ 2 + c₀) = (z₁ + z₂) * (z₁ - z₂) by ring, norm_mul]
          have hsum : ‖z₁ + z₂‖ ≤ 2 * δ := (norm_add_le z₁ z₂).trans (by linarith)
          exact mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
        refine ⟨hdiff, ?_⟩
        have hc0_le : ‖c₀‖ ≤ 2 := by simpa [P_one] using norm_P_le_two_of_mem hc₀ 1
        have htri : ‖z₁ ^ 2 + c₀‖ ≤ ‖z₁‖ ^ 2 + ‖c₀‖ :=
          (norm_add_le (z₁ ^ 2) c₀).trans_eq (by rw [norm_pow])
        nlinarith [norm_nonneg z₁]
      | succ j' =>
        have hj'1 : 1 ≤ j' + 1 := Nat.succ_pos j'
        have hj'm : j' + 1 ≤ m := Nat.le_of_succ_le hjm
        have hprev1 := ih hj'1 hj'm z₁ (mem_closedBall_zero_iff.mpr hz₁) z₂ (mem_closedBall_zero_iff.mpr hz₂)
        have hprev2 := ih hj'1 hj'm z₂ (mem_closedBall_zero_iff.mpr hz₂) z₁ (mem_closedBall_zero_iff.mpr hz₁)
        have hstep_diff : ‖iter c₀ (j' + 2) z₁ - iter c₀ (j' + 2) z₂‖ ≤
            (2 * δ) * (6 : ℝ) ^ (j' + 1) * ‖z₁ - z₂‖ := by
          rw [iter_succ c₀ (j' + 1) z₁, iter_succ c₀ (j' + 1) z₂,
            show ((iter c₀ (j' + 1) z₁) ^ 2 + c₀) - ((iter c₀ (j' + 1) z₂) ^ 2 + c₀) =
              (iter c₀ (j' + 1) z₁ + iter c₀ (j' + 1) z₂) * (iter c₀ (j' + 1) z₁ - iter c₀ (j' + 1) z₂) by ring,
            norm_mul]
          have hsum : ‖iter c₀ (j' + 1) z₁ + iter c₀ (j' + 1) z₂‖ ≤ 6 :=
            (norm_add_le _ _).trans (by linarith [hprev1.2, hprev2.2])
          have h1 := hprev1.1
          simp only [Nat.add_sub_cancel] at h1
          calc ‖iter c₀ (j' + 1) z₁ + iter c₀ (j' + 1) z₂‖ * ‖iter c₀ (j' + 1) z₁ - iter c₀ (j' + 1) z₂‖
              ≤ 6 * ((2 * δ) * (6 : ℝ) ^ j' * ‖z₁ - z₂‖) :=
                mul_le_mul hsum h1 (norm_nonneg _) (by norm_num)
            _ = (2 * δ) * (6 : ℝ) ^ (j' + 1) * ‖z₁ - z₂‖ := by rw [pow_succ]; ring
        refine ⟨by simpa using hstep_diff, ?_⟩
        -- Bound ‖iter c₀ (j'+2) z₁‖ ≤ ‖iter - P‖ + ‖P‖ ≤ 1 + 2 = 3
        have hprev0 := ih hj'1 hj'm z₁ (mem_closedBall_zero_iff.mpr hz₁) 0 (mem_closedBall_self hδ_pos.le)
        have hP_le : ‖P (j' + 2) c₀‖ ≤ 2 := norm_P_le_two_of_mem hc₀ (j' + 2)
        have hstep0 : ‖iter c₀ (j' + 2) z₁ - P (j' + 2) c₀‖ ≤ 1 := by
          rw [P]
          have hsum0 : ‖iter c₀ (j' + 1) z₁ + P (j' + 1) c₀‖ ≤ 6 :=
            (norm_add_le _ _).trans (by linarith [hprev1.2, norm_P_le_two_of_mem hc₀ (j' + 1)])
          have hd0 : ‖iter c₀ (j' + 2) z₁ - iter c₀ (j' + 2) 0‖ ≤ (2 * δ) * (6 : ℝ) ^ (j' + 1) * ‖z₁ - 0‖ := by
            rw [iter_succ c₀ (j' + 1) z₁, iter_succ c₀ (j' + 1) 0,
              show ((iter c₀ (j' + 1) z₁) ^ 2 + c₀) - ((iter c₀ (j' + 1) 0) ^ 2 + c₀) =
                (iter c₀ (j' + 1) z₁ + iter c₀ (j' + 1) 0) * (iter c₀ (j' + 1) z₁ - iter c₀ (j' + 1) 0) by ring,
              norm_mul]
            have h1 := hprev0.1
            simp only [Nat.add_sub_cancel] at h1
            calc ‖iter c₀ (j' + 1) z₁ + iter c₀ (j' + 1) 0‖ * ‖iter c₀ (j' + 1) z₁ - iter c₀ (j' + 1) 0‖
                ≤ 6 * ((2 * δ) * (6 : ℝ) ^ j' * ‖z₁ - 0‖) :=
                  mul_le_mul hsum0 h1 (norm_nonneg _) (by norm_num)
              _ = (2 * δ) * (6 : ℝ) ^ (j' + 1) * ‖z₁ - 0‖ := by rw [pow_succ]; ring
          have hpow_le : (6 : ℝ) ^ (j' + 1) ≤ (6 : ℝ) ^ m :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_of_succ_le hjm)
          have h2δ6 : (2 * δ) * (6 : ℝ) ^ (j' + 1) ≤ 1 / 2 := by
            calc (2 * δ) * (6 : ℝ) ^ (j' + 1) ≤ (2 * δ) * (6 : ℝ) ^ m :=
                  mul_le_mul_of_nonneg_left hpow_le (by positivity)
              _ = 1 / 2 := by dsimp [δ]; field_simp; ring
          rw [sub_zero] at hd0
          calc ‖iter c₀ (j' + 2) z₁ - iter c₀ (j' + 2) 0‖
              ≤ (2 * δ) * (6 : ℝ) ^ (j' + 1) * ‖z₁‖ := hd0
            _ ≤ (1 / 2) * δ := mul_le_mul h2δ6 hz₁ (norm_nonneg _) (by norm_num)
            _ ≤ 1 := by linarith
        have htri : ‖iter c₀ (j' + 2) z₁‖ ≤ ‖iter c₀ (j' + 2) z₁ - P (j' + 2) c₀‖ + ‖P (j' + 2) c₀‖ := by
          simpa using norm_add_le (iter c₀ (j' + 2) z₁ - P (j' + 2) c₀) (P (j' + 2) c₀)
        linarith
  have h2δ6m : (2 * δ) * (6 : ℝ) ^ (m - 1) ≤ 1 / 2 := by
    have hpow_le : (6 : ℝ) ^ (m - 1) ≤ (6 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (Nat.sub_le m 1)
    calc (2 * δ) * (6 : ℝ) ^ (m - 1) ≤ (2 * δ) * (6 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = 1 / 2 := by dsimp [δ]; field_simp; ring
  have hmaps : MapsTo (iter c₀ m) (closedBall (0 : ℂ) δ) (closedBall (0 : ℂ) δ) := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    have hdiff := (hind m hm le_rfl z hz 0 (mem_closedBall_self hδ_pos.le)).1
    rw [sub_zero] at hdiff
    have htri : ‖iter c₀ m z‖ ≤ ‖iter c₀ m z - P m c₀‖ + ‖P m c₀‖ := by
      simpa using norm_add_le (iter c₀ m z - P m c₀) (P m c₀)
    have hz_le : ‖z‖ ≤ δ := by simpa [mem_closedBall_zero_iff] using hz
    have h1 : ‖iter c₀ m z - P m c₀‖ ≤ (1 / 2) * δ := by
      calc ‖iter c₀ m z - P m c₀‖ ≤ (2 * δ) * (6 : ℝ) ^ (m - 1) * ‖z‖ := hdiff
        _ ≤ (1 / 2) * δ := mul_le_mul h2δ6m hz_le (norm_nonneg z) (by norm_num)
    have h2 : ‖P m c₀‖ < δ / 4 := by
      calc ‖P m c₀‖ < 1 / (16 * (6 : ℝ) ^ m) := hPm_small
        _ = δ / 4 := by dsimp [δ]; ring
    linarith
  let S := closedBall (0 : ℂ) δ
  let fS : S → S := fun z => ⟨iter c₀ m z.1, hmaps z.2⟩
  have hcontr : ContractingWith (1 / 2 : NNReal) fS := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    change dist (iter c₀ m x.1) (iter c₀ m y.1) ≤ ((1 / 2 : NNReal) : ℝ) * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := (hind m hm le_rfl x.1 x.2 y.1 y.2).1
    have hcoe : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [hcoe]
    exact h1.trans (mul_le_mul_of_nonneg_right h2δ6m (norm_nonneg _))
  have : CompleteSpace S := isClosed_closedBall.isComplete.completeSpace_coe
  have : Nonempty S := ⟨⟨0, mem_closedBall_self hδ_pos.le⟩⟩
  let z₀ : ℂ := (hcontr.fixedPoint fS).1
  have hz₀_fix : iter c₀ m z₀ = z₀ := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
  have hlim0 : Tendsto (fun q : ℕ => P (q * m) c₀) atTop (𝓝 z₀) := by
    have h1 := hcontr.tendsto_iterate_fixedPoint (⟨0, mem_closedBall_self hδ_pos.le⟩ : S)
    have h2 : Tendsto (fun q : ℕ => (fS^[q] ⟨0, mem_closedBall_self hδ_pos.le⟩).1) atTop (𝓝 z₀) :=
      continuous_subtype_val.continuousAt.tendsto.comp h1
    have heq : ∀ q : ℕ, (fS^[q] ⟨0, mem_closedBall_self hδ_pos.le⟩).1 = P (q * m) c₀ := by
      intro q
      induction q with
      | zero => simp [P, iter_zero]
      | succ q ih =>
        rw [Function.iterate_succ_apply']
        change iter c₀ m (fS^[q] ⟨0, mem_closedBall_self hδ_pos.le⟩).1 = P ((q + 1) * m) c₀
        rw [ih, P, ← iter_add, Nat.succ_mul, add_comm]
        rfl
    simpa only [heq] using h2
  have hlim_j : ∀ j : ℕ, Tendsto (fun q : ℕ => P (q * m + j) c₀) atTop (𝓝 (iter c₀ j z₀)) := by
    intro j
    have heq : (fun q : ℕ => P (q * m + j) c₀) = fun q => iter c₀ j (P (q * m) c₀) := by
      funext q; rw [P, P, ← iter_add, add_comm]
    rw [heq]
    exact (continuous_iter_right c₀ j).continuousAt.tendsto.comp hlim0
  have hne_j : ∀ j : ℕ, iter c₀ j z₀ ≠ 0 := by
    intro j h0
    have hcomm : iter c₀ m (iter c₀ j z₀) = iter c₀ j (iter c₀ m z₀) := by
      rw [← iter_add, ← iter_add, add_comm]
    rw [hz₀_fix, h0] at hcomm
    exact hPm_ne hcomm
  have hm_ne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
  set η : ℝ := (Finset.range m).inf' hm_ne (fun j => ‖iter c₀ j z₀‖)
  have hη_pos : 0 < η := by
    dsimp [η]; rw [Finset.lt_inf'_iff]; intro j _; exact norm_pos_iff.mpr (hne_j j)
  have hQ_each : ∀ j ∈ Finset.range m, ∃ Q : ℕ, ∀ q ≥ Q, η / 2 ≤ ‖P (q * m + j) c₀‖ := by
    intro j hj
    have hge : η ≤ ‖iter c₀ j z₀‖ := Finset.inf'_le (f := fun j => ‖iter c₀ j z₀‖) hj
    have hclose := (Metric.tendsto_nhds.mp (hlim_j j)) (η / 2) (half_pos hη_pos)
    obtain ⟨Q, hQ⟩ := eventually_atTop.mp hclose
    refine ⟨Q, fun q hq => ?_⟩
    have hd := hQ q hq
    rw [dist_eq_norm] at hd
    have htri := norm_sub_norm_le (iter c₀ j z₀) (P (q * m + j) c₀)
    rw [norm_sub_rev] at htri
    linarith
  let Qj : ℕ → ℕ := fun j => if hj : j ∈ Finset.range m then Classical.choose (hQ_each j hj) else 0
  refine ⟨η / 2, half_pos hη_pos, ?_⟩
  rw [eventually_atTop]
  refine ⟨((Finset.range m).sup Qj) * m, fun n hn => ?_⟩
  have hj_lt : n % m < m := Nat.mod_lt n hm
  have hj_mem : n % m ∈ Finset.range m := Finset.mem_range.mpr hj_lt
  have hq_ge : Qj (n % m) ≤ n / m := by
    have h1 : (Finset.range m).sup Qj ≤ n / m :=
      (Nat.le_div_iff_mul_le hm).mpr hn
    exact (Finset.le_sup hj_mem).trans h1
  have hdiv : (n / m) * m + n % m = n := by rw [mul_comm]; exact Nat.div_add_mod n m
  rw [← hdiv]
  have hspec := Classical.choose_spec (hQ_each (n % m) hj_mem)
  dsimp [Qj] at hq_ge
  rw [dif_pos hj_mem] at hq_ge
  exact hspec (n / m) hq_ge

end MandelbrotCenters

open MandelbrotCenters Mandelbrot Set Metric Topology Filter Complex

theorem OMA.solution : OMA.R_Mandelbrot_density_of_hyperbolicity_R1_H2_R1.H1 := by
  intro x hx t ht
  by_contra hno
  push Not at hno
  have hP_ne : ∀ n : ℕ, 1 ≤ n → ∀ c ∈ ball x t, P n c ≠ 0 := by
    intro n hn c hc h0
    have hlt : dist c x < t := mem_ball.mp hc
    have hge := hno c n hn h0
    linarith
  let g : ℕ → ℂ → ℂ := fun n ζ => P n (x + ζ) / P n x
  let f : ℕ → ℂ → ℂ := fun n c =>
    Complex.exp ((Complex.log (P n x) + L_disk (g n) (c - x)) / ((2 ^ n : ℕ) : ℂ))
  have hg_diff : ∀ n, DifferentiableOn ℂ (g n) (ball 0 t) := fun n =>
    ((differentiable_P n).comp (differentiable_const x |>.add differentiable_id)).div_const (P n x)
      |>.differentiableOn
  have hg_0 : ∀ n, 1 ≤ n → g n 0 = 1 := fun n hn => by
    simp [g, div_self (hP_ne n hn x (mem_ball_self ht))]
  have hg_nz : ∀ n, 1 ≤ n → ∀ ζ ∈ ball 0 t, g n ζ ≠ 0 := by
    intro n hn ζ hζ
    have hmem : x + ζ ∈ ball x t := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact mem_ball_zero_iff.mp hζ
    exact div_ne_zero (hP_ne n hn (x + ζ) hmem) (hP_ne n hn x (mem_ball_self ht))
  have hf_pow : ∀ n, 1 ≤ n → ∀ c ∈ ball x t, (f n c) ^ (2 ^ n) = P n c := by
    intro n hn c hc
    have hζ : c - x ∈ ball 0 t := by
      rw [mem_ball_zero_iff]; exact (dist_eq_norm c x) ▸ mem_ball.mp hc
    dsimp [f]
    rw [← Complex.exp_nat_mul]
    have h2ne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hmul : ((2 ^ n : ℕ) : ℂ) * ((Complex.log (P n x) + L_disk (g n) (c - x)) / ((2 ^ n : ℕ) : ℂ)) =
        Complex.log (P n x) + L_disk (g n) (c - x) := by field_simp [h2ne]
    rw [hmul, Complex.exp_add, Complex.exp_log (hP_ne n hn x (mem_ball_self ht)),
      exp_L_disk ht (hg_diff n) (hg_0 n hn) (hg_nz n hn) hζ]
    dsimp [g]
    rw [add_sub_cancel, mul_div_cancel₀ _ (hP_ne n hn x (mem_ball_self ht))]
  have hf_diff : ∀ n, 1 ≤ n → DifferentiableOn ℂ (f n) (ball x t) := by
    intro n hn c hc
    have hζ : c - x ∈ ball 0 t := by
      rw [mem_ball_zero_iff]; exact (dist_eq_norm c x) ▸ mem_ball.mp hc
    have hdL : HasDerivAt (L_disk (g n)) (deriv (g n) (c - x) / g n (c - x)) (c - x) :=
      hasDerivAt_L_disk (hg_diff n) (hg_nz n hn) hζ
    have hdcomp : DifferentiableAt ℂ (fun w : ℂ => L_disk (g n) (w - x)) c :=
      hdL.differentiableAt.comp c ((differentiableAt_id).sub (differentiableAt_const x))
    have hd1 : DifferentiableAt ℂ (fun w : ℂ => (Complex.log (P n x) + L_disk (g n) (w - x)) / ((2 ^ n : ℕ) : ℂ)) c :=
      ((differentiableAt_const _).add hdcomp).div_const _
    exact hd1.cexp.differentiableWithinAt
  set B : ℝ := 2 * max 2 (‖x‖ + t)
  have hB4 : 4 ≤ B := by
    have : (2 : ℝ) ≤ max 2 (‖x‖ + t) := le_max_left _ _; linarith
  have hB_nonneg : 0 ≤ B := by linarith
  have hf_bd : ∀ n, 1 ≤ n → ∀ c ∈ ball x t, ‖f n c‖ ≤ B := by
    intro n hn c hc
    have hc_le : ‖c‖ ≤ ‖x‖ + t := by
      have h1 : ‖c - x‖ < t := (dist_eq_norm c x) ▸ mem_ball.mp hc
      have htri : ‖c‖ ≤ ‖c - x‖ + ‖x‖ := by simpa using norm_add_le (c - x) x
      linarith
    have hmax_le : 2 * max 2 (max ‖c‖ ‖(0 : ℂ)‖) ≤ B := by
      rw [norm_zero, max_eq_left (norm_nonneg c)]
      exact mul_le_mul_of_nonneg_left (max_le_max_left 2 hc_le) (by norm_num)
    have hP_le : ‖P n c‖ ≤ B ^ (2 ^ n) := by
      have h1 : ‖P n c‖ ≤ (2 * max 2 (max ‖c‖ ‖(0 : ℂ)‖)) ^ (2 ^ n) / 2 := norm_iter_le c 0 n
      have h2 : (2 * max 2 (max ‖c‖ ‖(0 : ℂ)‖)) ^ (2 ^ n) ≤ B ^ (2 ^ n) :=
        pow_le_pow_left₀ (by positivity) hmax_le (2 ^ n)
      have h3 : (0 : ℝ) ≤ B ^ (2 ^ n) := by positivity
      linarith
    have hpow : ‖f n c‖ ^ (2 ^ n) ≤ B ^ (2 ^ n) := by
      rw [← norm_pow, hf_pow n hn c hc]; exact hP_le
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt hB_nonneg (by positivity : 2 ^ n ≠ 0)
    linarith
  set L : NNReal := ⟨4 * B / t, by positivity⟩
  have hf_lip : ∀ n, 1 ≤ n → LipschitzOnWith L (f n) (closedBall x (t / 2)) := by
    intro n hn
    have hsub : closedBall x (t / 2) ⊆ ball x t := closedBall_subset_ball (half_lt_self ht)
    refine (convex_closedBall x (t / 2)).lipschitzOnWith_of_nnnorm_deriv_le
      (fun c hc => (hf_diff n hn).differentiableAt (isOpen_ball.mem_nhds (hsub hc)))
      (fun c hc => ?_)
    have hsub_c : closedBall c (t / 4) ⊆ ball x t := by
      intro w hw
      rw [mem_ball, dist_eq_norm]
      rw [mem_closedBall, dist_eq_norm] at hw hc
      have htri : ‖w - x‖ ≤ ‖w - c‖ + ‖c - x‖ := by simpa using norm_add_le (w - c) (c - x)
      linarith
    have hdiff_c : DiffContOnCl ℂ (f n) (ball c (t / 4)) := by
      refine ⟨(hf_diff n hn).mono (ball_subset_closedBall.trans hsub_c), ?_⟩
      rw [closure_ball c (by positivity)]
      exact ((hf_diff n hn).mono hsub_c).continuousOn
    have hsphere_le : ∀ w ∈ sphere c (t / 4), ‖f n w‖ ≤ B := fun w hw =>
      hf_bd n hn w (hsub_c (sphere_subset_closedBall hw))
    have hderiv_le : ‖deriv (f n) c‖ ≤ B / (t / 4) :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hdiff_c hsphere_le
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    have hcoe : (L : ℝ) = 4 * B / t := rfl
    rw [hcoe]
    have heq : B / (t / 4) = 4 * B / t := by ring
    linarith
  have hsub_half : closedBall x (t / 2) ⊆ ball x t := closedBall_subset_ball (half_lt_self ht)
  obtain ⟨σ₀, fLim, hσ₀_mono, _, hUnif⟩ := exists_uniform_subseq (half_pos ht)
    (f := fun n => f (n + 1)) (L := L)
    (fun n c hc => hf_bd (n + 1) (Nat.succ_pos n) c (hsub_half hc))
    (fun n => hf_lip (n + 1) (Nat.succ_pos n))
  let σ : ℕ → ℕ := fun k => σ₀ k + 1
  have hσ_mono : StrictMono σ := fun a b hab => Nat.add_lt_add_right (hσ₀_mono hab) 1
  have hσ_ge1 : ∀ k, 1 ≤ σ k := fun k => Nat.succ_pos (σ₀ k)
  have hσ_ge : ∀ k, k ≤ σ k := fun k => hσ_mono.id_le k
  have hfLim_diff : DifferentiableOn ℂ fLim (ball x (t / 2)) := by
    refine (hUnif.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn ?_ isOpen_ball
    exact Eventually.of_forall fun k =>
      (hf_diff (σ k) (hσ_ge1 k)).mono (ball_subset_ball (half_lt_self ht).le)
  have hpt : ∀ c ∈ ball x (t / 2), Tendsto (fun k => f (σ k) c) atTop (𝓝 (fLim c)) :=
    fun c hc => hUnif.tendsto_at (ball_subset_closedBall hc)
  have hx_mem : x ∈ mandelbrotSet := by
    have := hx.1; rwa [isClosed_mandelbrotSet.closure_eq] at this
  have hx_le : ‖fLim x‖ ≤ 1 := by
    by_contra hgt; push Not at hgt
    set r : ℝ := (1 + ‖fLim x‖) / 2
    have hr1 : 1 < r := by dsimp [r]; linarith
    have hr_lt : r < ‖fLim x‖ := by dsimp [r]; linarith
    have hnorm_lim : Tendsto (fun k => ‖f (σ k) x‖) atTop (𝓝 ‖fLim x‖) :=
      (hpt x (mem_ball_self (half_pos ht))).norm
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hnorm_lim.eventually (Ioi_mem_nhds hr_lt))
    have hpow_lim : Tendsto (fun k : ℕ => r ^ (2 ^ (σ k))) atTop atTop := by
      have h1 := tendsto_pow_atTop_atTop_of_one_lt hr1
      have h2 : Tendsto (fun k : ℕ => 2 ^ (σ k)) atTop atTop :=
        tendsto_atTop_mono (fun k => (hσ_ge k).trans Nat.lt_two_pow_self.le) tendsto_id
      exact h1.comp h2
    obtain ⟨k, hkK, hk_gt⟩ := ((eventually_ge_atTop K).and (hpow_lim.eventually (eventually_gt_atTop (2 : ℝ)))).exists
    have hle1 : r ^ (2 ^ (σ k)) ≤ ‖f (σ k) x‖ ^ (2 ^ (σ k)) :=
      pow_le_pow_left₀ (by linarith) (hK k hkK).le (2 ^ (σ k))
    have hle2 : ‖f (σ k) x‖ ^ (2 ^ (σ k)) ≤ 2 := by
      rw [← norm_pow, hf_pow (σ k) (hσ_ge1 k) x (mem_ball_self ht)]
      exact norm_P_le_two_of_mem hx_mem (σ k)
    linarith
  have hcompl_gt : ∀ c ∈ ball x (t / 2), c ∈ mandelbrotSetᶜ → 1 < ‖fLim c‖ := by
    intro c hc_ball hc_compl
    have htend : Tendsto (fun n => ‖P n c‖) atTop atTop :=
      tendsto_cobounded_iff_norm.mp ((mem_compl_mandelbrotSet_iff_tendsto c).mp hc_compl)
    obtain ⟨N, hN⟩ := (htend.eventually (eventually_gt_atTop (max 4 ‖c‖))).exists
    have h4 : 4 < ‖P N c‖ := lt_of_le_of_lt (le_max_left 4 ‖c‖) hN
    have hc_le : ‖c‖ ≤ ‖P N c‖ := (le_max_right 4 ‖c‖).trans hN.le
    have hlow : ∀ k, N ≤ σ k → (1 / 2 : ℝ) * ‖P N c‖ ≤ ‖f (σ k) c‖ ^ (2 ^ N) := by
      intro k hkN
      have hshift : P (σ k) c = iter c (σ k - N) (P N c) := by
        rw [P, P, ← iter_add, Nat.sub_add_cancel hkN]
      have hesc := escape_double_exp h4 hc_le (σ k - N)
      rw [← hshift] at hesc
      have hPeq : ‖P (σ k) c‖ = (‖f (σ k) c‖ ^ (2 ^ N)) ^ (2 ^ (σ k - N)) := by
        rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hkN, ← norm_pow,
          hf_pow (σ k) (hσ_ge1 k) c (ball_subset_ball (half_lt_self ht).le hc_ball)]
      have hpow_le : ((1 / 2 : ℝ) * ‖P N c‖) ^ (2 ^ (σ k - N)) ≤ (‖f (σ k) c‖ ^ (2 ^ N)) ^ (2 ^ (σ k - N)) := by
        rw [← hPeq]
        have hPnn : 0 ≤ ‖P (σ k) c‖ := norm_nonneg _
        linarith
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by positivity : 2 ^ (σ k - N) ≠ 0)
      linarith
    have hlim_pow : Tendsto (fun k => ‖f (σ k) c‖ ^ (2 ^ N)) atTop (𝓝 (‖fLim c‖ ^ (2 ^ N))) :=
      (hpt c hc_ball).norm.pow (2 ^ N)
    have hge2 : (1 / 2 : ℝ) * ‖P N c‖ ≤ ‖fLim c‖ ^ (2 ^ N) := by
      refine ge_of_tendsto hlim_pow ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      exact hlow k (hk.trans (hσ_ge k))
    by_contra hle1; push Not at hle1
    have hpow1 : ‖fLim c‖ ^ (2 ^ N) ≤ 1 := pow_le_one₀ (norm_nonneg _) hle1
    linarith
  have hex_c2 : ∃ c₂ ∈ ball x (t / 2), c₂ ∈ mandelbrotSetᶜ := by
    by_contra hnone
    push Not at hnone
    have hsub_M : ball x (t / 2) ⊆ mandelbrotSet := fun c hc => by
      have := hnone c hc
      rwa [Set.mem_compl_iff, not_not] at this
    exact hx.2 (mem_interior.mpr ⟨ball x (t / 2), hsub_M, isOpen_ball, mem_ball_self (half_pos ht)⟩)
  obtain ⟨c₂, hc₂_ball, hc₂_compl⟩ := hex_c2
  have hc₂_gt : 1 < ‖fLim c₂‖ := hcompl_gt c₂ hc₂_ball hc₂_compl
  obtain ⟨c₀, hc₀_ball, hc₀_lt⟩ :=
    exists_norm_lt_one_of_holomorphic (half_pos ht) hfLim_diff hx_le ⟨c₂, hc₂_ball, hc₂_gt⟩
  have hc₀_mem : c₀ ∈ mandelbrotSet := by
    by_contra hcompl
    have := hcompl_gt c₀ hc₀_ball hcompl
    linarith
  set r : ℝ := (‖fLim c₀‖ + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg (fLim c₀)]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hnorm_c0 : Tendsto (fun k => ‖f (σ k) c₀‖) atTop (𝓝 ‖fLim c₀‖) :=
    (hpt c₀ hc₀_ball).norm
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hnorm_c0.eventually (Iio_mem_nhds (by dsimp [r]; linarith : ‖fLim c₀‖ < r)))
  have hP_small_all : ∀ k ≥ K₀, ‖P (σ k) c₀‖ < r ^ (2 ^ (σ k)) := by
    intro k hk
    have hfk : ‖f (σ k) c₀‖ < r := hK₀ k hk
    rw [← hf_pow (σ k) (hσ_ge1 k) c₀ (ball_subset_ball (half_lt_self ht).le hc₀_ball), norm_pow]
    exact pow_lt_pow_left₀ hfk (norm_nonneg _) (by positivity)
  have hdec := superexp_decay hr0 hr1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hdec.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)))
  let k₀ : ℕ := max K₀ N₀
  let m : ℕ := σ k₀
  have hm_ge1 : 1 ≤ m := hσ_ge1 k₀
  have hm_geN0 : N₀ ≤ m := (le_max_right K₀ N₀).trans (hσ_ge k₀)
  have hPm_ne : P m c₀ ≠ 0 := hP_ne m hm_ge1 c₀ (ball_subset_ball (half_lt_self ht).le hc₀_ball)
  have hPm_small : ‖P m c₀‖ < 1 / (16 * (6 : ℝ) ^ m) := by
    have h1 : ‖P m c₀‖ < r ^ (2 ^ m) := hP_small_all k₀ (le_max_left K₀ N₀)
    have h2 : (6 : ℝ) ^ m * r ^ (2 ^ m) < 1 / 16 := hN₀ m hm_geN0
    have hpos : (0 : ℝ) < (6 : ℝ) ^ m := by positivity
    have h3 : r ^ (2 ^ m) < 1 / (16 * (6 : ℝ) ^ m) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * (6 : ℝ) ^ m)]
      linarith
    exact h1.trans h3
  obtain ⟨η, hη_pos, hη_ev⟩ := iter_contraction_of_small_return hc₀_mem hm_ge1 hPm_ne hPm_small
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hη_ev
  have hr_lim : Tendsto (fun k : ℕ => r ^ (2 ^ (σ k))) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
    have h2 : Tendsto (fun k : ℕ => 2 ^ (σ k)) atTop atTop :=
      tendsto_atTop_mono (fun k => (hσ_ge k).trans Nat.lt_two_pow_self.le) tendsto_id
    exact h1.comp h2
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hr_lim.eventually (Iio_mem_nhds hη_pos))
  let k : ℕ := max (max K₀ N₁) K₁
  have hkK0 : K₀ ≤ k := (le_max_left K₀ N₁).trans (le_max_left _ K₁)
  have hkN1 : N₁ ≤ σ k := ((le_max_right K₀ N₁).trans (le_max_left _ K₁)).trans (hσ_ge k)
  have hkK1 : K₁ ≤ k := le_max_right _ K₁
  have hlow := hN₁ (σ k) hkN1
  have hup := (hP_small_all k hkK0).trans (hK₁ k hkK1)
  linarith
