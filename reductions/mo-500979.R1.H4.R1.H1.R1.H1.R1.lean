import OMAReductions.R_mo_500979_R1_H4_R1_H1_R1
import Mathlib

/-! Reduce the Brownian test to finite matchings of lifted points. -/

-- Credit: @bigdegenenergy

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

namespace OMA.R_mo_500979_R1_H4_R1_H1_R1_H1_R1

noncomputable section
private abbrev Paths := Fin 3 → NNReal → ℝ
private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Ambient := Space × ℝ
private abbrev Candidate := C(Ambient, Ambient) × C(Ambient, Ambient)

private def sample (f : Paths) (q : ℚ) : Space :=
  WithLp.toLp 2 (fun i ↦ f i (Real.toNNReal (q : ℝ)))

private def trace (f : Paths) : Set Space := closure (range (sample f))

private def gap (f : Paths) (x : Space) : ℝ := Metric.infDist x (trace f)

private def liftPoint (f : Paths) (x : Space) : Ambient := (x, (gap f x)⁻¹)

private def loss (f g : Paths) (u v : C(Ambient, Ambient)) (x : Space) : ℝ :=
  if 0 < gap f x then
    let y := u (liftPoint f x)
    |gap g y.1 * y.2 - 1| + dist (v y) (liftPoint f x)
  else 0

private def error (p : Paths × Paths) (w : Candidate) (i : ℕ) : ℝ :=
  loss p.1 p.2 w.1 w.2 (denseSeq Space i) +
    loss p.2 p.1 w.2 w.1 (denseSeq Space i)

private def trials (a : ℕ → Candidate) (n : ℕ) : Set (Paths × Paths) :=
  {p | ∃ k : ℕ, ∀ i ≤ n, error p (a k) i ≤ 1 / ((n : ℝ) + 1)}

private def tol (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private def stageControlled (B : ℕ → ℕ) (D : ℕ → ℕ → ℕ) (n : ℕ)
    (f : C(Ambient, Ambient)) : Prop :=
  (∀ r ≤ n, ∀ x : Ambient, ‖x‖ ≤ r → ‖f x‖ ≤ B r) ∧
  ∀ r ≤ n, ∀ m ≤ n, ∀ x y : Ambient,
    ‖x‖ ≤ r → ‖y‖ ≤ r → dist x y ≤ tol (D r m) → dist (f x) (f y) ≤ tol m

private def poolTrials (a : Finset Candidate) (n : ℕ) : Set (Paths × Paths) :=
  {p | ∃ w ∈ a, ∀ i ≤ n, error p w i ≤ tol n}

private def stageFamily (B : ℕ → ℕ) (D : ℕ → ℕ → ℕ) (n : ℕ) : Set Candidate :=
  {w | stageControlled B D n w.1 ∧ stageControlled B D n w.2}

private def strictTrials (K : Set Candidate) (n : ℕ) : Set (Paths × Paths) :=
  {p | ∃ w ∈ K, ∀ i ≤ n, error p w i < tol n}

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

-- At each stage the finite lifted point sets have a matching with the prescribed local bounds.
def H1 : Prop :=
  ∀ ν : Measure (NNReal → ℝ), IsProjectiveLimit ν BrownianReal.projectiveFamily →
    let μ := Measure.pi (fun _ : Fin 3 ↦ ν)
    ∃ (B L : ℕ → ℕ) (δ : ℝ≥0∞), δ ≠ 0 ∧
      ∀ n, δ ≤ (μ.prod μ) (tableTrials B L n)

-- The growing control requirements make the union of the finite families relatively compact.
def H2 : Prop :=
  ∀ (B : ℕ → ℕ) (D : ℕ → ℕ → ℕ) (a : ℕ → Finset Candidate),
    (∀ n, ∀ w ∈ a n, stageControlled B D n w.1 ∧ stageControlled B D n w.2) →
    IsCompact (closure (⋃ n, (a n : Set Candidate)))

-- Finitely many maps suffice to retain any strict lower bound on a trial set's mass.
def H3 : Prop :=
  ∀ (m : Measure (Paths × Paths)) (K : Set Candidate) (n : ℕ) (ε : ℝ≥0∞),
    ε < m (strictTrials K n) →
    ∃ a : Finset Candidate, (a : Set Candidate) ⊆ K ∧ ε < m (poolTrials a n)

-- A finite table extends to an ambient map with bounds independent of the table and stage.
def H4 : Prop :=
  ∀ (B L : ℕ → ℕ), ∃ (B' : ℕ → ℕ) (D : ℕ → ℕ → ℕ),
    ∀ (n : ℕ) (s : Finset Ambient) (f : s → Ambient), tableControl B L n f →
      ∃ g : C(Ambient, Ambient), stageControlled B' D n g ∧ ∀ x : s, g x.val = f x

private theorem tableLoss {s t : Finset Ambient} (e : s ≃ t)
    {f g : Paths} {x : Space} {u v : C(Ambient, Ambient)}
    (ht : ∀ y : t, gap g y.val.1 * y.val.2 = 1)
    (hu : ∀ z : s, u z.val = (e z).val) (hv : ∀ z : t, v z.val = (e.symm z).val)
    (hx : 0 < gap f x → liftPoint f x ∈ s) : loss f g u v x = 0 := by
  by_cases hp : 0 < gap f x
  · let z : s := ⟨liftPoint f x, hx hp⟩
    have hz : z.val = liftPoint f x := rfl
    simp only [loss, if_pos hp]
    rw [← hz, hu z, hv (e z), e.symm_apply_apply, ht (e z)]
    simp
  · simp [loss, hp]

private theorem tableSubset {B L B' : ℕ → ℕ} {D : ℕ → ℕ → ℕ}
    (he : ∀ (n : ℕ) (s : Finset Ambient) (f : s → Ambient), tableControl B L n f →
      ∃ g : C(Ambient, Ambient), stageControlled B' D n g ∧ ∀ x : s, g x.val = f x)
    (n : ℕ) : tableTrials B L n ⊆ strictTrials (stageFamily B' D n) n := by
  rintro p ⟨s, t, e, hs, ht, hf, hg, hsites⟩
  obtain ⟨u, hu, hue⟩ := he n s _ hf
  obtain ⟨v, hv, hve⟩ := he n t _ hg
  refine ⟨(u, v), ⟨hu, hv⟩, fun i hi ↦ ?_⟩
  have hfg := tableLoss e ht hue hve (hsites i hi).1
  have hgf := tableLoss e.symm hs hve hue (hsites i hi).2
  change loss p.1 p.2 u v (denseSeq Space i) + loss p.2 p.1 v u (denseSeq Space i) < tol n
  rw [hfg, hgf, add_zero]
  unfold tol
  positivity

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_500979_R1_H4_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃ h₄ ν hν
  let μ := Measure.pi (fun _ : Fin 3 ↦ ν)
  let : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  obtain ⟨B₀, L, δ, hδ, htable⟩ := h₁ ν hν
  obtain ⟨B, D, he⟩ := h₄ B₀ L
  have hmass n := (htable n).trans (measure_mono (tableSubset he n))
  have hδtop : δ ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top _ _) (hmass 0)
  have hhalf : δ / 2 < δ := ENNReal.half_lt_self hδ hδtop
  have hpos : 0 < δ / 2 := ENNReal.div_pos hδ (by norm_num)
  have hpools n := h₃ (μ.prod μ) (stageFamily B D n) n (δ / 2) (hhalf.trans_le (hmass n))
  choose a hcontrol hm using hpools
  let K : Set Candidate := ⋃ n, (a n : Set Candidate)
  have hcount : K.Countable := countable_iUnion fun n ↦ (a n).finite_toSet.countable
  obtain ⟨_, w, hw, _⟩ := nonempty_of_measure_ne_zero ((hpos.trans (hm 0)).ne')
  have hne : K.Nonempty := ⟨w, mem_iUnion.mpr ⟨0, hw⟩⟩
  obtain ⟨s, hs⟩ := hcount.exists_eq_range hne
  have hc : IsCompact (closure (range s)) := by
    rw [← hs]
    exact h₂ B D a (fun n _ hw ↦ hcontrol n hw)
  refine ⟨s, δ / 2, hc, hpos.ne', fun n ↦ (hm n).le.trans (measure_mono ?_)⟩
  rintro p ⟨v, hv, hvtest⟩
  have hmem : v ∈ K := mem_iUnion.mpr ⟨n, hv⟩
  rw [hs] at hmem
  obtain ⟨k, rfl⟩ := hmem
  exact ⟨k, hvtest⟩

end

end OMA.R_mo_500979_R1_H4_R1_H1_R1_H1_R1
