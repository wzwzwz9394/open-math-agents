import OMAReductions.R_mo_500979_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

namespace OMA.R_mo_500979_R1_H4_R1_H1_R1_H1_R1_H1_R1

noncomputable section
private abbrev Paths := Fin 3 → NNReal → ℝ
private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Ambient := Space × ℝ

private def sample (f : Paths) (q : ℚ) : Space :=
  WithLp.toLp 2 (fun i ↦ f i (Real.toNNReal (q : ℝ)))

private def trace (f : Paths) : Set Space := closure (range (sample f))

private def gap (f : Paths) (x : Space) : ℝ := Metric.infDist x (trace f)

private def liftPoint (f : Paths) (x : Space) : Ambient := (x, (gap f x)⁻¹)

private def tableControl (B L : ℕ → ℕ) (n : ℕ) {s : Finset Ambient} (f : s → Ambient) : Prop :=
  ∀ r ≤ n,
    (∀ x : s, ‖x.val‖ ≤ (r : ℝ) + 1 → ‖f x‖ ≤ B r) ∧
    (∀ x y : s, ‖x.val‖ ≤ (r : ℝ) + 1 → ‖y.val‖ ≤ (r : ℝ) + 1 →
      dist (f x) (f y) ≤ (L r : ℝ) * dist x.val y.val)

private def tableTrials (B L : ℕ → ℕ) (n : ℕ) : Set (Paths × Paths) :=
  {p | ∃ (s t : Finset Ambient) (e : s ≃ t),
    (∀ x : s, gap p.1 x.val.1 * x.val.2 = 1) ∧
    (∀ y : t, gap p.2 y.val.1 * y.val.2 = 1) ∧
    tableControl B L n (fun x ↦ (e x).val) ∧ tableControl B L n (fun y ↦ (e.symm y).val) ∧
    ∀ i ≤ n,
      (0 < gap p.1 (denseSeq Space i) → liftPoint p.1 (denseSeq Space i) ∈ s) ∧
      (0 < gap p.2 (denseSeq Space i) → liftPoint p.2 (denseSeq Space i) ∈ t)}

private def domain (f : Paths) : Set Space := (trace f)ᶜ

private def DomainMatch (p : Paths × Paths) : Prop :=
  ∃ e : domain p.1 ≃ domain p.2, LocallyLipschitz e ∧ LocallyLipschitz e.symm

private def prefixCut {X : Type*} (E : Set X) (b : X → ℕ → ℕ) (n : ℕ) (v : ℕ → ℕ) : Set X :=
  {x ∈ E | ∀ r < n, b x r ≤ v r}

private theorem tableControl_mono {b v : ℕ → ℕ} {n : ℕ} {s : Finset Ambient} {f : s → Ambient}
    (h : ∀ r ≤ n, b r ≤ v r) (hf : tableControl b b n f) : tableControl v v n f := by
  intro r hr
  have hrv : (b r : ℝ) ≤ v r := by exact_mod_cast h r hr
  refine ⟨fun x hx ↦ ((hf r hr).1 x hx).trans hrv, fun x y hx hy ↦ ?_⟩
  exact ((hf r hr).2 x y hx hy).trans (mul_le_mul_of_nonneg_right hrv dist_nonneg)

private theorem tableTrials_mono {b v : ℕ → ℕ} {n : ℕ}
    (h : ∀ r ≤ n, b r ≤ v r) : tableTrials b b n ⊆ tableTrials v v n := by
  rintro p ⟨s, t, e, hs, ht, hst, hts, hsites⟩
  exact ⟨s, t, e, hs, ht, tableControl_mono h hst, tableControl_mono h hts, hsites⟩

-- The Brownian complements have locally Lipschitz inverse maps on a set of positive outer measure.
def H1 : Prop :=
  ∀ ν : Measure (NNReal → ℝ), IsProjectiveLimit ν BrownianReal.projectiveFamily →
    let μ := Measure.pi (fun _ : Fin 3 ↦ ν)
    (μ.prod μ) {p | DomainMatch p} ≠ 0

-- A locally Lipschitz equivalence supplies finite tables with pointwise control bounds.
def H2 : Prop :=
  ∀ p : Paths × Paths, DomainMatch p → ∃ b : ℕ → ℕ, ∀ n, p ∈ tableTrials b b n

-- Every finite prefix of the bounds can be made uniform while retaining positive outer measure.
def H3 : Prop :=
  ∀ (m : Measure (Paths × Paths)) [IsFiniteMeasure m] (E : Set (Paths × Paths)),
    m E ≠ 0 → ∀ b : (Paths × Paths) → ℕ → ℕ,
      ∃ (v : ℕ → ℕ) (δ : ℝ≥0∞), δ ≠ 0 ∧ ∀ n, δ ≤ m (prefixCut E b (n + 1) v)

theorem main : H1 → H2 → H3 → OMA.R_mo_500979_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃ ν hν
  classical
  let μ := Measure.pi (fun _ : Fin 3 ↦ ν)
  let : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let E := {p | DomainMatch p}
  have hE : (μ.prod μ) E ≠ 0 := h₁ ν hν
  let b (p : Paths × Paths) : ℕ → ℕ :=
    if hp : DomainMatch p then (h₂ p hp).choose else fun _ ↦ 0
  have hb (p : Paths × Paths) (hp : p ∈ E) (n : ℕ) : p ∈ tableTrials (b p) (b p) n := by
    change DomainMatch p at hp
    simpa only [b, dif_pos hp] using (h₂ p hp).choose_spec n
  obtain ⟨v, δ, hδ, hv⟩ := h₃ (μ.prod μ) E hE b
  change ∃ (B L : ℕ → ℕ) (δ : ℝ≥0∞), δ ≠ 0 ∧ ∀ n, δ ≤ (μ.prod μ) (tableTrials B L n)
  refine ⟨v, v, δ, hδ, fun n ↦ (hv n).trans (measure_mono ?_)⟩
  rintro p ⟨hp, hbound⟩
  exact tableTrials_mono (fun r hr ↦ hbound r (Nat.lt_succ_of_le hr)) (hb p hp n)

end

end OMA.R_mo_500979_R1_H4_R1_H1_R1_H1_R1_H1_R1
