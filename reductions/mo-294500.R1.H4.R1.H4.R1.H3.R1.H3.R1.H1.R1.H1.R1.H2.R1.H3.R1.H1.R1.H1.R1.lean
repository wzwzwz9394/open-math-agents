import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

private noncomputable def capRadius (ν : ℝ) : ℝ := min (1 / 8) (ν / 16)

private noncomputable def frequencyRadius (ν b : ℝ) (k : ℕ) : ℝ :=
  capRadius ν / 4 + b * (Real.sqrt (1 / 2)) ^ k

private def cube (m k : ℕ) : Set (Space m) :=
  {x | ∀ i : Fin m, ‖x i‖ ≤ (2 : ℝ) ^ k}

private noncomputable def extOp {d : ℕ} (φ : Space d → ℝ) (g : Space d → ℂ)
    (x : Space (d + 1)) : ℂ :=
  ∫ u in univ, (Real.fourierChar (-⟪x, WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))⟫) : ℂ) * g u

private def Admissible {d : ℕ} (ν : ℝ) (φ : Space d → ℝ) (c₁ c₂ : Space d) : Prop :=
  let a := capRadius ν
  let Ω := ball c₁ a ∪ ball c₂ a
  let D := fderiv ℝ φ
  let Δ := ‖D c₁ - D c₂‖
  ContDiffOn ℝ (5 * d : ℕ) φ Ω ∧
    (∀ u ∈ Ω, ‖D u‖ ≤ 2) ∧
    (∀ u ∈ Ω, ‖fderiv ℝ D u - (show Space d →L[ℝ] Space d →L[ℝ] ℝ from innerSL ℝ)‖ ≤ (1 : ℝ) / 100) ∧
    (∀ j : ℕ, 3 ≤ j → j ≤ 5 * d → ∀ u ∈ Ω, ‖iteratedFDeriv ℝ j φ u‖ ≤ (1 : ℝ) / 100) ∧
    ν ≤ Δ ∧ Δ ≤ 2 ∧
    (∀ u ∈ ball c₁ a, ∀ v ∈ ball c₂ a,
      Δ / 2 ≤ ‖D u - D v‖ ∧ ‖D u - D v‖ ≤ 2 * Δ)

private def CubeBound (d : ℕ) (ν s b : ℝ) (k : ℕ) (B : ℝ) : Prop :=
  ∀ (φ : Space d → ℝ) (c₁ c₂ : Space d), Admissible ν φ c₁ c₂ →
    ∀ g₁ g₂ : Space d → ℂ,
      MemLp g₁ 2 volume → MemLp g₂ 2 volume →
      Function.support g₁ ⊆ closedBall c₁ (frequencyRadius ν b k) →
      Function.support g₂ ⊆ closedBall c₂ (frequencyRadius ν b k) →
      eLpNorm (fun x => extOp φ g₁ x * extOp φ g₂ x)
        (ENNReal.ofReal s) (volume.restrict (cube (d + 1) k)) ≤
        ENNReal.ofReal B * (eLpNorm g₁ 2 volume * eLpNorm g₂ 2 volume)

/-- A finite starting bound. Its size can depend on the starting scale. -/
def H1 : Prop :=
  ∀ (d : ℕ) (ν s b : ℝ) (k : ℕ), ∃ B : ℝ, 0 ≤ B ∧ CubeBound d ν s b k B

lemma compact_cube (m k : ℕ) : IsCompact (cube m k) := by
  let h := PiLp.homeomorph 2 (fun _ : Fin m => ℝ)
  let box : Set (Fin m → ℝ) := univ.pi (fun _ => Icc (-(2 : ℝ)^k) ((2 : ℝ)^k))
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have heq : cube m k = h.symm '' box := by
    ext x
    rw [Homeomorph.image_symm]
    change (∀ i : Fin m, ‖x i‖ ≤ (2 : ℝ)^k) ↔ h x ∈ box
    rw [show h x ∈ box ↔ ∀ i, h x i ∈ Icc (-(2 : ℝ)^k) ((2 : ℝ)^k) from mem_univ_pi]
    change (∀ i : Fin m, ‖x i‖ ≤ (2 : ℝ)^k) ↔
      ∀ i : Fin m, x i ∈ Icc (-(2 : ℝ)^k) ((2 : ℝ)^k)
    simp only [Real.norm_eq_abs, abs_le, mem_Icc]
  rw [heq]
  exact hbox.image h.symm.continuous

private lemma ext_bound {d : ℕ} (φ : Space d → ℝ) {g : Space d → ℂ}
    (hg : Integrable g volume) (x : Space (d + 1)) : ‖extOp φ g x‖ₑ ≤ eLpNorm g 1 volume := by
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_norm, ← ofReal_integral_norm_eq_lintegral_enorm hg]
  apply ENNReal.ofReal_le_ofReal
  unfold extOp
  rw [Measure.restrict_univ]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, Circle.norm_coe, one_mul]

private lemma l1_bound {d : ℕ} {g : Space d → ℂ} {c : Space d} {r : ℝ}
    (hg : MemLp g 2 volume) (hs : Function.support g ⊆ closedBall c r) :
    eLpNorm g 1 volume ≤ eLpNorm g 2 volume * volume (closedBall (0 : Space d) r) ^ (1 / 2 : ℝ) := by
  have hg' := hg.aestronglyMeasurable.mono_measure (Measure.restrict_le_self (s := closedBall c r))
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (by norm_num) hg'
  rw [eLpNorm_restrict_eq_of_support_subset hs, eLpNorm_restrict_eq_of_support_subset hs,
    Measure.restrict_apply_univ, Measure.addHaar_closedBall_center] at hh
  norm_num at hh ⊢
  exact hh

theorem finite_cube_bounds : H1 := by
  intro d ν s b k
  let μ : Measure (Space (d + 1)) := volume.restrict (cube (d + 1) k)
  let D : ℝ≥0∞ := volume (closedBall (0 : Space d) (frequencyRadius ν b k)) ^ (1 / 2 : ℝ)
  let E : ℝ≥0∞ := μ Set.univ ^ (ENNReal.ofReal s).toReal⁻¹
  have hD : D < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne
  have hμ : μ Set.univ < ⊤ := by
    rw [show μ = volume.restrict (cube (d + 1) k) from rfl, Measure.restrict_apply_univ]
    exact (compact_cube (d + 1) k).measure_lt_top
  have hE : E < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hμ.ne
  have hDE : D * D * E < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hD hD) hE
  refine ⟨(D * D * E).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro φ c₁ c₂ _ g₁ g₂ hg₁ hg₂ hs₁ hs₂
  have hg1 : eLpNorm g₁ 1 volume ≤ eLpNorm g₁ 2 volume * D := l1_bound hg₁ hs₁
  have hg2 : eLpNorm g₂ 1 volume ≤ eLpNorm g₂ 2 volume * D := l1_bound hg₂ hs₂
  have hi₁ : Integrable g₁ volume :=
    memLp_one_iff_integrable.mp ⟨hg₁.aestronglyMeasurable, hg1.trans_lt (ENNReal.mul_lt_top hg₁.2 hD)⟩
  have hi₂ : Integrable g₂ volume :=
    memLp_one_iff_integrable.mp ⟨hg₂.aestronglyMeasurable, hg2.trans_lt (ENNReal.mul_lt_top hg₂.2 hD)⟩
  have hpoint (x : Space (d + 1)) :
      ‖extOp φ g₁ x * extOp φ g₂ x‖ₑ ≤
        (eLpNorm g₁ 2 volume * D) * (eLpNorm g₂ 2 volume * D) := by
    rw [enorm_mul]
    exact mul_le_mul' ((ext_bound φ hi₁ x).trans hg1) ((ext_bound φ hi₂ x).trans hg2)
  have hn := eLpNorm_le_of_ae_enorm_bound (p := ENNReal.ofReal s) (μ := μ)
    (Filter.Eventually.of_forall hpoint)
  change _ ≤ ENNReal.ofReal ((D * D * E).toReal) * _
  rw [ENNReal.ofReal_toReal hDE.ne]
  exact hn.trans_eq (by change (_ * _) * E = _; ac_rfl)
private lemma ball_subset_cube (m k j : ℕ) (hkj : k ≤ j) :
    ball (0 : Space m) ((2 : ℝ)^k) ⊆ cube m j := by
  intro x hx i
  exact (PiLp.norm_apply_le x i).trans
    ((mem_ball_zero_iff.mp hx).le.trans (pow_le_pow_right₀ (by norm_num) hkj))

private lemma radius_le_frequencyRadius {ν b : ℝ} (hb : 0 < b) (k : ℕ) :
    capRadius ν / 4 ≤ frequencyRadius ν b k := by
  exact le_add_of_nonneg_right (mul_nonneg hb.le (by positivity))

private noncomputable def constants (B M θ : ℝ) : ℕ → ℝ
  | 0 => B
  | k + 1 => (1 + M * θ ^ k) * constants B M θ k + M * θ ^ k

/-- The induction step on cubes. The support margin shrinks at rate
two to the power minus k over two, so estimates on smaller cubes may
use wave packets with wider Fourier supports. The strict exponent
range allows geometrically decaying errors in the scale step. The
constant b permits the frequency enlargement to depend on the
curvature and transversality bounds. The starting scale may be
large enough that the enlarged supports are inside the phase domains.
See Candy, Proposition 4.3 and Definition 4.1, arXiv:1707.08944. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ν : ℝ, 0 < ν →
    ∀ s : ℝ, ((d : ℝ) + 3) / ((d : ℝ) + 1) < s → s < 2 →
      ∃ (k₀ : ℕ) (b M θ : ℝ), 0 < b ∧ 0 ≤ M ∧ 0 ≤ θ ∧ θ < 1 ∧
        ∀ (k : ℕ) (B : ℝ), 0 ≤ B → CubeBound d ν s b (k₀ + k) B →
          CubeBound d ν s b (k₀ + (k + 1)) ((1 + M * θ ^ k) * B + M * θ ^ k)

theorem main : H1 → H2 → OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro hbase hstep d hd ν hν s hs hs₂
  obtain ⟨k₀, b, M, θ, hb, hM, hθ, hθ₁, hstep⟩ := hstep d hd ν hν s hs hs₂
  obtain ⟨B, hB, hbase⟩ := hbase d ν s b k₀
  let A := constants B M θ
  have hA : ∀ k : ℕ, 0 ≤ A k ∧ CubeBound d ν s b (k₀ + k) (A k) := by
    intro k
    induction k with
    | zero => exact ⟨hB, hbase⟩
    | succ k ih =>
      have herr : 0 ≤ M * θ ^ k := mul_nonneg hM (pow_nonneg hθ k)
      exact ⟨add_nonneg (mul_nonneg (by linarith) ih.1) herr, hstep k _ ih.1 ih.2⟩
  refine ⟨A, M, θ, hB, hM, hθ, hθ₁, fun _ => le_rfl, ?_⟩
  intro k φ c₁ c₂
  dsimp only
  intro hφ hgrad hcurv hhi hgap hgapMax hsep g₁ g₂ hg₁ hg₂ hs₁ hs₂
  have hbound := (hA k).2 φ c₁ c₂ ⟨hφ, hgrad, hcurv, hhi, hgap, hgapMax, hsep⟩
    g₁ g₂ hg₁ hg₂
    (hs₁.trans (closedBall_subset_closedBall (radius_le_frequencyRadius hb _)))
    (hs₂.trans (closedBall_subset_closedBall (radius_le_frequencyRadius hb _)))
  exact (eLpNorm_mono_measure (fun x => extOp φ g₁ x * extOp φ g₂ x)
    (Measure.restrict_mono (ball_subset_cube (d + 1) k (k₀ + k) (by omega)) le_rfl)).trans hbound

end OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
