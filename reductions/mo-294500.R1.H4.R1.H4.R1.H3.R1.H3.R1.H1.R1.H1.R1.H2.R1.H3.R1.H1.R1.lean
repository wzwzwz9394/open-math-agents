import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

private noncomputable def graphPt {d : ℕ} (φ : Space d → ℝ) (u : Space d) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))

private noncomputable def extOp {d : ℕ} (φ : Space d → ℝ) (U : Set (Space d))
    (g : Space d → ℂ) (x : Space (d + 1)) : ℂ :=
  ∫ u in U, (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u

private noncomputable def quadratic {d : ℕ} (u : Space d) : ℝ := (1 / 2 : ℝ) * ‖u‖ ^ 2
private noncomputable def capRadius (ν : ℝ) : ℝ := min (1 / 8) (ν / 16)

private noncomputable def identityHessian (d : ℕ) :
    Space d →L[ℝ] Space d →L[ℝ] ℝ := innerSL ℝ

private lemma quadratic_hasFDerivAt {d : ℕ} (u : Space d) :
    HasFDerivAt quadratic (innerSL ℝ u) u := by
  have h := (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (1 / 2 : ℝ)
  rw [two_smul, smul_add, ← add_smul] at h
  norm_num at h
  exact h

private lemma quadratic_contDiff {d : ℕ} : ContDiff ℝ ∞ (@quadratic d) :=
  contDiff_const.mul (contDiff_id.norm_sq ℝ)

private lemma quadratic_third_and_higher {d j : ℕ} (hj : 3 ≤ j) (u : Space d) :
    iteratedFDeriv ℝ j quadratic u = 0 := by
  have hfirst : fderiv ℝ (@quadratic d) = ⇑(innerSL ℝ (E := Space d)) :=
    funext fun v => (quadratic_hasFDerivAt v).fderiv
  have hsecond : fderiv ℝ (fderiv ℝ (@quadratic d)) =
      fun _ => innerSL ℝ (E := Space d) := by
    rw [hfirst]
    exact funext fun v => (innerSL ℝ (E := Space d)).fderiv
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 + 1 + 1 := ⟨j - 3, by omega⟩
  have hnorm : ‖iteratedFDeriv ℝ (k + 1 + 1 + 1) quadratic u‖ = 0 := by
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, hsecond,
      iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
  exact norm_eq_zero.mp hnorm

private lemma phase_first {d : ℕ} {E : Space d → ℝ}
    (hE : ContDiffOn ℝ ∞ E (ball 0 1)) {u : Space d} (hu : u ∈ ball 0 1) :
    fderiv ℝ (quadratic + E) u = innerSL ℝ u + fderiv ℝ E u := by
  have hEd := ((contDiffOn_infty.mp hE 1).differentiableOn (by simp)).differentiableAt
    (isOpen_ball.mem_nhds hu)
  exact ((quadratic_hasFDerivAt u).add hEd.hasFDerivAt).fderiv

private lemma phase_second {d : ℕ} {E : Space d → ℝ}
    (hE : ContDiffOn ℝ ∞ E (ball 0 1))
    (h₂ : ∀ u ∈ ball (0 : Space d) 1, ‖iteratedFDeriv ℝ 2 E u‖ ≤ (1 : ℝ) / 100)
    {u : Space d} (hu : u ∈ ball 0 1) :
    ‖fderiv ℝ (fderiv ℝ (quadratic + E)) u - identityHessian d‖ ≤ (1 : ℝ) / 100 := by
  have hcd : ContDiffOn ℝ 1 (fderiv ℝ E) (ball 0 1) :=
    (contDiffOn_infty.mp hE 2).fderiv_of_isOpen isOpen_ball (by norm_num)
  have hEd := (hcd.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hu)
  have heq : fderiv ℝ (quadratic + E) =ᶠ[𝓝 u] ⇑(identityHessian d) + fderiv ℝ E := by
    filter_upwards [isOpen_ball.mem_nhds hu] with v hv
    exact phase_first hE hv
  have hId : HasFDerivAt (identityHessian d) (identityHessian d) u :=
    (identityHessian d).hasFDerivAt
  rw [heq.fderiv_eq, (hId.add hEd.hasFDerivAt).fderiv, add_sub_cancel_left]
  have hb := h₂ u hu
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at hb
  exact hb

private lemma phase_higher {d j : ℕ} {E : Space d → ℝ}
    (hE : ContDiffOn ℝ ∞ E (ball 0 1)) (hj : 3 ≤ j)
    {u : Space d} (hu : u ∈ ball 0 1) :
    iteratedFDeriv ℝ j (quadratic + E) u = iteratedFDeriv ℝ j E u := by
  have hEd : ContDiffAt ℝ j E u :=
    (contDiffOn_infty.mp hE j).contDiffAt (isOpen_ball.mem_nhds hu)
  have hQd : ContDiffAt ℝ j quadratic u := (contDiff_infty.mp quadratic_contDiff j).contDiffAt
  rw [iteratedFDeriv_add_apply hQd hEd, quadratic_third_and_higher hj, zero_add]

private lemma phase_lipschitz {d : ℕ} {E : Space d → ℝ}
    (hE : ContDiffOn ℝ ∞ E (ball 0 1))
    (h₂ : ∀ u ∈ ball (0 : Space d) 1, ‖iteratedFDeriv ℝ 2 E u‖ ≤ (1 : ℝ) / 100)
    {u v : Space d} (hu : u ∈ ball 0 1) (hv : v ∈ ball 0 1) :
    ‖fderiv ℝ (quadratic + E) u - fderiv ℝ (quadratic + E) v‖ ≤
      (101 / 100 : ℝ) * ‖u - v‖ := by
  have hcd : ContDiffOn ℝ 1 (fderiv ℝ (quadratic + E)) (ball 0 1) :=
    (contDiffOn_infty.mp (quadratic_contDiff.contDiffOn.add hE) 2).fderiv_of_isOpen
      isOpen_ball (by norm_num)
  refine (convex_ball (0 : Space d) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hcd.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hx))
    (fun x hx => ?_) hv hu
  let D := fderiv ℝ (fderiv ℝ (quadratic + E)) x
  have h : ‖D - identityHessian d‖ ≤ (1 : ℝ) / 100 := phase_second hE h₂ hx
  have ht := norm_sub_norm_le D (identityHessian d)
  have hn : ‖identityHessian d‖ ≤ 1 := norm_innerSL_le ℝ
  change ‖D‖ ≤ _
  linarith

private lemma cap_in_unit {d : ℕ} {ν : ℝ} {c : Space d} (hc : c ∈ ball 0 (1 / 2)) :
    ball c (capRadius ν) ⊆ ball 0 1 := by
  intro u hu
  rw [mem_ball] at hu hc ⊢
  have hr : capRadius ν ≤ 1 / 8 := min_le_left _ _
  linarith [dist_triangle u c 0]

private lemma localized_gap {d : ℕ} {E : Space d → ℝ} {ν : ℝ}
    (hE : ContDiffOn ℝ ∞ E (ball 0 1))
    (h₂ : ∀ u ∈ ball (0 : Space d) 1, ‖iteratedFDeriv ℝ 2 E u‖ ≤ (1 : ℝ) / 100)
    {c₁ c₂ : Space d} (hc₁ : c₁ ∈ ball 0 (1 / 2)) (hc₂ : c₂ ∈ ball 0 (1 / 2))
    (hgap : ν ≤ ‖fderiv ℝ (quadratic + E) c₁ - fderiv ℝ (quadratic + E) c₂‖) :
    let D := fderiv ℝ (quadratic + E)
    let Δ := ‖D c₁ - D c₂‖
    Δ ≤ 2 ∧ ∀ u ∈ ball c₁ (capRadius ν), ∀ v ∈ ball c₂ (capRadius ν),
      Δ / 2 ≤ ‖D u - D v‖ ∧ ‖D u - D v‖ ≤ 2 * Δ := by
  have hca := ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hc₁
  have hcb := ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hc₂
  dsimp
  constructor
  · have h := phase_lipschitz hE h₂ hca hcb
    rw [mem_ball, dist_zero_right] at hc₁ hc₂
    have ht := norm_sub_le c₁ c₂
    linarith
  · intro u hu v hv
    let D := fderiv ℝ (quadratic + E)
    let Δ := ‖D c₁ - D c₂‖
    change Δ / 2 ≤ ‖D u - D v‖ ∧ ‖D u - D v‖ ≤ 2 * Δ
    have h₁ := phase_lipschitz hE h₂ (cap_in_unit hc₁ hu) hca
    have h₂' := phase_lipschitz hE h₂ hcb (cap_in_unit hc₂ hv)
    have hrad : capRadius ν ≤ ν / 16 := min_le_right _ _
    rw [mem_ball, dist_eq_norm] at hu hv
    rw [norm_sub_rev c₂ v] at h₂'
    have herr : ‖(D u - D v) - (D c₁ - D c₂)‖ ≤ Δ / 2 := by
      rw [show (D u - D v) - (D c₁ - D c₂) = (D u - D c₁) + (D c₂ - D v) by abel]
      have hsum := norm_add_le (D u - D c₁) (D c₂ - D v)
      change ν ≤ Δ at hgap
      change ‖D u - D c₁‖ ≤ _ at h₁
      change ‖D c₂ - D v‖ ≤ _ at h₂'
      linarith [norm_nonneg (D c₁ - D c₂)]
    have hlo := norm_sub_norm_le (D c₁ - D c₂) (D u - D v)
    rw [norm_sub_rev (D c₁ - D c₂) (D u - D v)] at hlo
    have hhi := norm_sub_norm_le (D u - D v) (D c₁ - D c₂)
    change Δ - ‖D u - D v‖ ≤ _ at hlo
    change ‖D u - D v‖ - Δ ≤ _ at hhi
    constructor <;> linarith [norm_nonneg (D c₁ - D c₂)]

private lemma recenter {d : ℕ} {U : Set (Space d)} {a : ℝ}
    (hne : U.Nonempty) (hcap : ∃ c : Space d, U ⊆ ball c (a / 8)) :
    ∃ c ∈ U, U ⊆ closedBall c (a / 4) := by
  obtain ⟨w, hw⟩ := hcap
  obtain ⟨c, hc⟩ := hne
  refine ⟨c, hc, fun u hu => ?_⟩
  have h₁ := mem_ball.mp (hw hu)
  have h₂ := mem_ball.mp (hw hc)
  rw [mem_closedBall]
  linarith [dist_triangle_right u c w]

private lemma extOp_indicator {d : ℕ} {φ : Space d → ℝ} {U : Set (Space d)}
    (hU : MeasurableSet U) (g : Space d → ℂ) (x : Space (d + 1)) :
    extOp φ univ (U.indicator g) x = extOp φ U g x := by
  unfold extOp
  rw [Measure.restrict_univ, ← integral_indicator hU]
  congr 1
  funext u
  by_cases hu : u ∈ U <;> simp [hu]

private lemma bounded_scale_constants {A : ℕ → ℝ} {M θ : ℝ}
    (hA : 0 ≤ A 0) (hM : 0 ≤ M) (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hstep : ∀ k, A (k + 1) ≤ (1 + M * θ ^ k) * A k + M * θ ^ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, A k ≤ C := by
  let T := M / (1 - θ)
  have hT : 0 ≤ T := div_nonneg hM (by linarith)
  refine ⟨(A 0 + T) * Real.exp T + 1, by positivity, fun k => ?_⟩
  have herr (i : ℕ) (_ : 0 ≤ i) : 0 ≤ M * θ ^ i := by positivity
  have hk := discrete_gronwall hA (fun i _ => hstep i) herr herr (Nat.zero_le k)
  have hsum : ∑ i ∈ Finset.Ico 0 k, M * θ ^ i ≤ T := by
    rw [Nat.Ico_zero_eq_range, ← Finset.mul_sum]
    apply (le_div_iff₀ (by linarith : 0 < 1 - θ)).mpr
    rw [mul_assoc, geom_sum_mul_neg]
    exact mul_le_of_le_one_right hM (sub_le_self _ (by positivity))
  have hnonneg : 0 ≤ A 0 + ∑ i ∈ Finset.Ico 0 k, M * θ ^ i :=
    add_nonneg hA (Finset.sum_nonneg fun i _ => herr i (Nat.zero_le i))
  calc
    A k ≤ _ := hk
    _ ≤ (A 0 + T) * Real.exp T := by gcongr
    _ ≤ _ := le_add_of_nonneg_right zero_le_one

private lemma global_from_dyadic {d : ℕ} {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hpTop : p ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} {B : ℝ≥0∞}
    (h : ∀ k : ℕ, eLpNorm f p (volume.restrict (ball 0 ((2 : ℝ) ^ k))) ≤ B) :
    eLpNorm f p volume ≤ B := by
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k => ball 0 ((2 : ℝ) ^ k)
  have hS : Monotone S := by
    intro i j hij
    exact ball_subset_ball (pow_le_pow_right₀ (by norm_num) hij)
  have hcover : ⋃ k, S k = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖x‖ : ℝ) (by norm_num : 1 < (2 : ℝ))
    exact mem_iUnion.mpr ⟨k, mem_ball_zero_iff.mpr hk⟩
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp₀ hpTop
  have hpow (k : ℕ) :
      (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂volume.restrict (S k)) ≤ B ^ p.toReal := by
    have hk := ENNReal.rpow_le_rpow (h k) hp.le
    rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hpTop, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at hk
  have htotal : (∫⁻ x, ‖f x‖ₑ ^ p.toReal) ≤ B ^ p.toReal := by
    rw [← Measure.restrict_univ (μ := volume), ← hcover,
      setLIntegral_iUnion_of_directed _ hS.directed_le]
    exact iSup_le hpow
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hpTop, one_div]
  calc
    _ ≤ (B ^ p.toReal) ^ p.toReal⁻¹ := ENNReal.rpow_le_rpow htotal (by positivity)
    _ = B := by rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]

/-- Strict bilinear restriction for two frequency balls, with the geometric
hypotheses separated from the estimate. The balls on which the phase is
controlled have radius a, and the frequency supports have radius a / 4.
The gradient gap is comparable to the gap at the centers throughout the two
balls. This is the elliptic setting of Candy, Theorem 1.8, arXiv:1707.08944.
For the estimate there take both exponents equal to s. The frequency margin
can be taken to be a / 4. The curvature bound makes the Hessian size comparable
to one, and the gradient gap is between fixed multiples of ν and one.
The analytic input is the scale recurrence used in the proof of that theorem.
The local bounds here only need balls of radius 2^k. The scale constants of
Propositions 4.2 and 4.3 can start at a fixed larger radius and control these
balls. For s on the strict side of the threshold, β = (d + 1) / 2 -
(d + 3) / (2 * s) is positive. Choosing the localization parameter to decay
with exponent β / (2 * C) in Proposition 4.3 makes both errors summable. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ν : ℝ, 0 < ν →
    ∀ s : ℝ, ((d : ℝ) + 3) / ((d : ℝ) + 1) < s → s < 2 →
      ∃ (A : ℕ → ℝ) (M θ : ℝ), 0 ≤ A 0 ∧ 0 ≤ M ∧ 0 ≤ θ ∧ θ < 1 ∧
        (∀ k, A (k + 1) ≤ (1 + M * θ ^ k) * A k + M * θ ^ k) ∧
        ∀ (k : ℕ) (φ : Space d → ℝ) (c₁ c₂ : Space d),
          let a := capRadius ν
          let Ω := ball c₁ a ∪ ball c₂ a
          let D := fderiv ℝ φ
          let Δ := ‖D c₁ - D c₂‖
          ContDiffOn ℝ (5 * d : ℕ) φ Ω →
          (∀ u ∈ Ω, ‖D u‖ ≤ 2) →
          (∀ u ∈ Ω, ‖fderiv ℝ D u - identityHessian d‖ ≤ (1 : ℝ) / 100) →
          (∀ j : ℕ, 3 ≤ j → j ≤ 5 * d → ∀ u ∈ Ω,
            ‖iteratedFDeriv ℝ j φ u‖ ≤ (1 : ℝ) / 100) →
          ν ≤ Δ → Δ ≤ 2 →
          (∀ u ∈ ball c₁ a, ∀ v ∈ ball c₂ a,
            Δ / 2 ≤ ‖D u - D v‖ ∧ ‖D u - D v‖ ≤ 2 * Δ) →
          ∀ g₁ g₂ : Space d → ℂ,
            MemLp g₁ 2 volume → MemLp g₂ 2 volume →
            Function.support g₁ ⊆ closedBall c₁ (a / 4) →
            Function.support g₂ ⊆ closedBall c₂ (a / 4) →
            eLpNorm (fun x => extOp φ univ g₁ x * extOp φ univ g₂ x)
                (ENNReal.ofReal s) (volume.restrict (ball 0 ((2 : ℝ) ^ k))) ≤
              ENNReal.ofReal (A k) * (eLpNorm g₁ 2 volume * eLpNorm g₂ 2 volume)

def H2 : Prop :=
  ∀ d : ℕ, ∃ B : ℝ, 0 < B ∧
    ∀ (φ : Space d → ℝ), ContinuousOn φ (ball (0 : Space d) 1) →
      ∀ U : Set (Space d), MeasurableSet U → U ⊆ ball (0 : Space d) (1 / 2) →
        ∀ g : Space d → ℂ, Measurable g →
          (∀ u ∈ ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) →
          MemLp (U.indicator g) 2 volume ∧
            eLpNorm (U.indicator g) 2 volume ≤ ENNReal.ofReal B ∧
            Continuous (extOp φ U g)

theorem main : H1 → H2 → OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  classical
  intro hrest hinput d hd ν hν
  let a := capRadius ν
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  obtain ⟨B, hB, hinput⟩ := hinput d
  refine ⟨5 * d, a / 8, by positivity, ?_⟩
  intro s hs hs₂
  obtain ⟨A, M, θ, hA, hM, hθ, hθ₁, hstep, hrest⟩ := hrest d hd ν hν s hs hs₂
  obtain ⟨C, hC, hAC⟩ := bounded_scale_constants hA hM hθ hθ₁ hstep
  have hsp : 0 < s := lt_trans (by positivity) hs
  refine ⟨C * (B * B), by positivity, ?_⟩
  intro E hE hderiv U₁ U₂ hm₁ hs₁ hm₂ hs₂' hcap₁ hcap₂ hsep g₁ g₂ hgm₁ hgm₂ hg₁ hg₂
  let φ : Space d → ℝ := quadratic + E
  change AEStronglyMeasurable (fun x => extOp φ U₁ g₁ x * extOp φ U₂ g₂ x) volume ∧
    eLpNorm (fun x => extOp φ U₁ g₁ x * extOp φ U₂ g₂ x)
      (ENNReal.ofReal s) volume ≤ ENNReal.ofReal (C * (B * B))
  have hφ : ContDiffOn ℝ ∞ φ (ball 0 1) := quadratic_contDiff.contDiffOn.add hE
  obtain ⟨hLp₁, hnorm₁, hcont₁⟩ := hinput φ hφ.continuousOn U₁ hm₁ hs₁ g₁ hgm₁ hg₁
  obtain ⟨hLp₂, hnorm₂, hcont₂⟩ := hinput φ hφ.continuousOn U₂ hm₂ hs₂' g₂ hgm₂ hg₂
  refine ⟨(hcont₁.mul hcont₂).aestronglyMeasurable, ?_⟩
  rcases U₁.eq_empty_or_nonempty with h₁ | h₁
  · simp [h₁, extOp]
  rcases U₂.eq_empty_or_nonempty with h₂ | h₂
  · simp [h₂, extOp]
  obtain ⟨c₁, hc₁, hc₁U⟩ := recenter h₁ hcap₁
  obtain ⟨c₂, hc₂, hc₂U⟩ := recenter h₂ hcap₂
  let Ω := ball c₁ a ∪ ball c₂ a
  have hΩ : Ω ⊆ ball 0 1 := union_subset (cap_in_unit (hs₁ hc₁)) (cap_in_unit (hs₂' hc₂))
  have hd₂ : ∀ u ∈ ball (0 : Space d) 1,
      ‖iteratedFDeriv ℝ 2 E u‖ ≤ (1 : ℝ) / 100 :=
    hderiv 2 (by omega)
  have hgap : ν ≤ ‖fderiv ℝ φ c₁ - fderiv ℝ φ c₂‖ := hsep c₁ hc₁ c₂ hc₂
  obtain ⟨hmax, hsep'⟩ := localized_gap hE hd₂ (hs₁ hc₁) (hs₂' hc₂) hgap
  have hphase : ContDiffOn ℝ (5 * d : ℕ) φ Ω := (contDiffOn_infty.mp hφ _).mono hΩ
  have hgrad (u : Space d) (hu : u ∈ Ω) : ‖fderiv ℝ φ u‖ ≤ 2 := by
    have hu₁ := hΩ hu
    have hn : ‖u‖ < 1 := mem_ball_zero_iff.mp hu₁
    have hE₁ := hderiv 1 (by omega) u hu₁
    rw [norm_iteratedFDeriv_one] at hE₁
    change ‖fderiv ℝ (quadratic + E) u‖ ≤ 2
    rw [phase_first hE hu₁]
    have hbound := norm_add_le (innerSL ℝ u) (fderiv ℝ E u)
    rw [innerSL_apply_norm] at hbound
    linarith
  have hcurv (u : Space d) (hu : u ∈ Ω) :
      ‖fderiv ℝ (fderiv ℝ φ) u - identityHessian d‖ ≤ (1 : ℝ) / 100 :=
    phase_second hE hd₂ (hΩ hu)
  have hhigh (j : ℕ) (hj : 3 ≤ j) (hjd : j ≤ 5 * d) (u : Space d) (hu : u ∈ Ω) :
      ‖iteratedFDeriv ℝ j φ u‖ ≤ (1 : ℝ) / 100 := by
    change ‖iteratedFDeriv ℝ j (quadratic + E) u‖ ≤ _
    rw [phase_higher hE hj (hΩ hu)]
    exact hderiv j hjd u (hΩ hu)
  have hsupp₁ : Function.support (U₁.indicator g₁) ⊆ closedBall c₁ (a / 4) :=
    fun _ hu => hc₁U (support_indicator_subset hu)
  have hsupp₂ : Function.support (U₂.indicator g₂) ⊆ closedBall c₂ (a / 4) :=
    fun _ hu => hc₂U (support_indicator_subset hu)
  refine global_from_dyadic (ENNReal.ofReal_pos.mpr hsp).ne' ENNReal.ofReal_ne_top ?_
  intro k
  have h := hrest k φ c₁ c₂ hphase hgrad hcurv hhigh hgap hmax hsep'
    (U₁.indicator g₁) (U₂.indicator g₂) hLp₁ hLp₂ hsupp₁ hsupp₂
  simp_rw [extOp_indicator hm₁, extOp_indicator hm₂] at h
  have hAk : ENNReal.ofReal (A k) ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hAC k)
  calc
    _ ≤ _ := h
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal B * ENNReal.ofReal B) := by gcongr
    _ = ENNReal.ofReal (C * (B * B)) := by
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul hB.le]

end OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
