import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @bigdegenenergy

/-!
Critical-exponent split of the sticky Kakeya theorem for Katz-Tao convex families of tubes
(Wang-Zahl, arXiv:2502.17655 Section 5, arXiv:2401.12337, arXiv:2210.09581)

A tube is a pair (base point, direction). The convex condition at every scale and the almost full cardinality
give a large subfamily with a tree of dyadic cells: cells at scale `2 ^ (-j)` hold at least
`δ ^ ζ (2 ^ (-j) / δ) ^ 2` tubes (theorem `tree`). All estimates are then stated for the class `C` of
tree-like Katz-Tao convex families. `Q ε b` is the averaged volume estimate with loss `δ ^ ε` for the families of
the class that satisfy the extra condition `b`.

- `H1`: trilinear (transversal) Kakeya for any finite family of unit tubes. Known theorem (Bennett-Carbery-Tao, Guth).
- `H2`: the extremal case: plany, broad, constant multiplicity, exponent in `(0, 1/2]`, all larger exponents known.
  This is the open core.
- `H3`: the narrow step at the scale `δ ^ σ`, by anisotropic rescaling of one cell.
- `H4`: the Wolff hairbrush range, exponents above `1/2`, for Katz-Tao convex families.
- `main`: the set of good exponents is open at its infimum: the transversal part is small by `H1`, the rest is plany
  and either narrow (`H3`) or broad (`H2`). `H4` starts the iteration. `tree` gives the sticky statement.
-/

namespace OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open MeasureTheory Metric Module
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1 (mem_tube sum_volume_le)
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1 (log_absorb)

/-- Trilinear (transversal) Kakeya estimate with an arbitrarily small power loss, for any finite family
of unit tubes: the square root of the number of transversal triples has the expected integral. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : (EuclideanSpace ℝ (Fin 3))) (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))), ‖u‖ = 1 →
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ Metric.closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 3) →
      ∫⁻ x : (EuclideanSpace ℝ (Fin 3)), ENNReal.ofReal (Real.sqrt
        ({p : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) × ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) × ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) |
          (p.1 ∈ V ∧ x ∈ Metric.thickening δ (affineSegment ℝ p.1.1 (p.1.1 + p.1.2))) ∧
          (p.2.1 ∈ V ∧ x ∈ Metric.thickening δ (affineSegment ℝ p.2.1.1 (p.2.1.1 + p.2.1.2))) ∧
          (p.2.2 ∈ V ∧ x ∈ Metric.thickening δ (affineSegment ℝ p.2.2.1 (p.2.2.1 + p.2.2.2))) ∧
          δ ^ κ ≤ |(p.1.2 1 * p.2.1.2 2 - p.1.2 2 * p.2.1.2 1) * p.2.2.2 0
            + (p.1.2 2 * p.2.1.2 0 - p.1.2 0 * p.2.1.2 2) * p.2.2.2 1
            + (p.1.2 0 * p.2.1.2 1 - p.1.2 1 * p.2.1.2 0) * p.2.2.2 2|}.ncard : ℝ)) ≤
        ENNReal.ofReal (δ ^ (-ε) * Real.sqrt ((δ ^ 2 * (V.card : ℝ)) ^ 3))

/-- Extremal broad plany sticky case (the open core). `C` is the class of tree-like Katz-Tao convex families,
`Q ε b` the averaged estimate with loss `δ ^ ε` for the families of the class that satisfy `b`. If `Q` holds
for the class above the exponent `ε`, then a smaller exponent holds for the families that are plany, broad
with a small loss `δ ^ (-(σ * θ))`, and of constant multiplicity up to a factor `2`. -/
def H2 : Prop :=
  let X := ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))
  let U (δ : ℝ) (t : X) : Set (EuclideanSpace ℝ (Fin 3)) := thickening δ (affineSegment ℝ t.1 (t.1 + t.2))
  let C : ℝ → ℝ → Finset X → Prop := fun ζ δ V =>
   ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → X → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
   (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
   (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
   ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ U δ t, x - p ∈ K}.ncard : ℝ)
   * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
   (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
   (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
   ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)
  let Q : ℝ → (ℝ → Finset X → (X → Set (EuclideanSpace ℝ (Fin 3))) → Prop) → Prop := fun ε b =>
   ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
   ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset X) (Y : X → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
   (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ U δ v) →
   ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
   b δ V Y → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ ε' : ℝ, ε < ε' → Q ε' fun _ _ _ => True) →
  ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < ε ∧ ∀ κ : ℝ, 0 < κ → ∀ θ : ℝ, 0 < θ →
   Q ε₁ fun δ V Y => ((∃ n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ κ)) ∧ (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
   ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤
   δ ^ (-(σ * θ)) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) ∧ (∃ μ : ℝ, 0 < μ ∧ ∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧
   ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ))

/-- Narrow step at the scale `δ ^ σ`, by rescaling: if the estimate holds with loss `δ ^ ε`, and the
directions through each point have diameter at most `2 δ ^ σ`, then every loss exponent above
`(1 - σ) ε` is possible. -/
def H3 : Prop :=
  let X := ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))
  let U (δ : ℝ) (t : X) : Set (EuclideanSpace ℝ (Fin 3)) := thickening δ (affineSegment ℝ t.1 (t.1 + t.2))
  let C : ℝ → ℝ → Finset X → Prop := fun ζ δ V =>
    ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → X → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ U δ t, x - p ∈ K}.ncard : ℝ)
          * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)
  let Q : ℝ → (ℝ → Finset X → (X → Set (EuclideanSpace ℝ (Fin 3))) → Prop) → Prop := fun ε b =>
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset X) (Y : X → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ U δ v) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      b δ V Y → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)
  ∀ ε : ℝ, 0 < ε → (Q ε fun _ _ _ => True) → ∀ σ : ℝ, 0 < σ → σ < 1 →
  ∀ ε₁ : ℝ, (1 - σ) * ε < ε₁ →
    Q ε₁ fun δ V Y => ∀ x : (EuclideanSpace ℝ (Fin 3)), ∀ v ∈ V, ∀ w ∈ V, x ∈ Y v → x ∈ Y w → ‖v.2 - w.2‖ ≤ 2 * δ ^ σ

/-- Wolff hairbrush range for Katz-Tao convex families: every exponent above `1/2`. -/
def H4 : Prop :=
  let P (ε : ℝ) : Prop :=
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : (EuclideanSpace ℝ (Fin 3))) (T : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), ‖u‖ = 1 →
      (∀ t ∈ T, ‖t.2‖ = 1 ∧ t.2 ∈ closedBall u (1 / 10 : ℝ) ∧ t.1 ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2) →
      (∀ t ∈ T, MeasurableSet (Y t) ∧ Y t ⊆ thickening δ (affineSegment ℝ t.1 (t.1 + t.2))) →
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ T ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) * δ ^ 2)
          ≤ ENNReal.ofReal (δ ^ (-η)) * volume K) →
      ENNReal.ofReal (δ ^ η * (T.card : ℝ) * δ ^ 2) ≤ ∑ t ∈ T, volume (Y t) →
      ENNReal.ofReal (δ ^ ε * (T.card : ℝ) * δ ^ 2) ≤ volume (⋃ t ∈ T, Y t)
  ∀ ε : ℝ, 1 / 2 < ε → P ε

theorem exists_normal (v w : (EuclideanSpace ℝ (Fin 3))) :
    ∃ n : (EuclideanSpace ℝ (Fin 3)), ‖n‖ = 1 ∧ inner ℝ n v = 0 ∧ inner ℝ n w = 0 := by
  classical
  have hf : finrank ℝ (Submodule.span ℝ ({v, w} : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 2 := by
    have h := finrank_span_finset_le_card (R := ℝ) ({v, w} : Finset (EuclideanSpace ℝ (Fin 3)))
    rw [Finset.coe_insert, Finset.coe_singleton] at h
    exact h.trans Finset.card_le_two
  have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v, w} : Set (EuclideanSpace ℝ (Fin 3))))
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hne : (Submodule.span ℝ ({v, w} : Set (EuclideanSpace ℝ (Fin 3))))ᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot, h3] at hadd
    omega
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Submodule.mem_orthogonal'] at hn
  refine ⟨(‖n‖⁻¹) • n, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn0)]
  · rw [real_inner_smul_left, hn v (Submodule.subset_span (by simp)), mul_zero]
  · rw [real_inner_smul_left, hn w (Submodule.subset_span (by simp)), mul_zero]

theorem inner3 (v w : (EuclideanSpace ℝ (Fin 3))) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem unit3 {v : (EuclideanSpace ℝ (Fin 3))} (hv : ‖v‖ = 1) : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
  rw [← inner3, real_inner_self_eq_norm_sq, hv, one_pow]

/-- For a unit vector `v` and a unit vector `w`, either the slab normal to `v × w` catches all `z`
with a small triple product, or `w` is close to `v`. -/
theorem plane_pair (v : (EuclideanSpace ℝ (Fin 3))) (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 < s) :
    ∃ n0 : (EuclideanSpace ℝ (Fin 3)), ‖n0‖ = 1 ∧ ∀ w : (EuclideanSpace ℝ (Fin 3)), ‖w‖ = 1 →
      |inner ℝ w n0| ≤ s ∨ ∃ n : (EuclideanSpace ℝ (Fin 3)), ‖n‖ = 1 ∧ ∀ z : (EuclideanSpace ℝ (Fin 3)), |((v 1 * w 2 - v 2 * w 1) * z 0
            + (v 2 * w 0 - v 0 * w 2) * z 1
            + (v 0 * w 1 - v 1 * w 0) * z 2)| < s ^ 2 → |inner ℝ z n| ≤ s := by
  obtain ⟨n0, h1, h2, -⟩ := exists_normal v v
  refine ⟨n0, h1, fun w hw => ?_⟩
  set c : (EuclideanSpace ℝ (Fin 3)) := WithLp.toLp 2 ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]
    with hc
  have c0 : c 0 = v 1 * w 2 - v 2 * w 1 := by simp [hc]
  have c1 : c 1 = v 2 * w 0 - v 0 * w 2 := by simp [hc]
  have c2 : c 2 = v 0 * w 1 - v 1 * w 0 := by simp [hc]
  have hcz : ∀ z : (EuclideanSpace ℝ (Fin 3)), inner ℝ z c = ((v 1 * w 2 - v 2 * w 1) * z 0
            + (v 2 * w 0 - v 0 * w 2) * z 1
            + (v 0 * w 1 - v 1 * w 0) * z 2) := by
    intro z
    rw [inner3, c0, c1, c2]
    ring
  by_cases hsm : ‖c‖ < s
  · left
    have hv3 := unit3 hv
    have hw3 := unit3 hw
    have hn3 := unit3 h1
    rw [inner3] at h2
    have hcc : ‖c‖ ^ 2 = 1 - (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner3, c0, c1, c2]
      linear_combination (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) * hv3 + hw3
    refine le_trans ?_ hsm.le
    refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hcc, inner3]
    set p := v 0 * w 0 + v 1 * w 1 + v 2 * w 2 with hp
    set q := w 0 * n0 0 + w 1 * n0 1 + w 2 * n0 2 with hq
    have e : 1 - p ^ 2 - q ^ 2 = (w 0 - p * v 0 - q * n0 0) ^ 2 + (w 1 - p * v 1 - q * n0 1) ^ 2
        + (w 2 - p * v 2 - q * n0 2) ^ 2 := by
      have : (w 0 - p * v 0 - q * n0 0) ^ 2 + (w 1 - p * v 1 - q * n0 1) ^ 2
        + (w 2 - p * v 2 - q * n0 2) ^ 2 = (w 0 * w 0 + w 1 * w 1 + w 2 * w 2)
          + p ^ 2 * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2)
          + q ^ 2 * (n0 0 * n0 0 + n0 1 * n0 1 + n0 2 * n0 2)
          - 2 * p * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)
          - 2 * q * (w 0 * n0 0 + w 1 * n0 1 + w 2 * n0 2)
          + 2 * p * q * (n0 0 * v 0 + n0 1 * v 1 + n0 2 * v 2) := by ring
      rw [this, h2, hv3, hw3, hn3, ← hp, ← hq]
      ring
    have h0 : 0 ≤ 1 - p ^ 2 - q ^ 2 := by rw [e]; positivity
    linarith
  · right
    push Not at hsm
    have hc0 : 0 < ‖c‖ := hs.trans_le hsm
    refine ⟨‖c‖⁻¹ • c, ?_, fun z hz => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne']
    · rw [real_inner_smul_right, hcz, abs_mul, abs_of_pos (inv_pos.mpr hc0), inv_mul_le_iff₀ hc0]
      nlinarith

theorem vol_ball_le (x : (EuclideanSpace ℝ (Fin 3))) {r : ℝ} (hr : 0 ≤ r) : volume (ball x r) ≤ ENNReal.ofReal (5 * r ^ 3) := by
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 0 ≤ r ^ 3 := by positivity
  nlinarith [Real.pi_lt_d2, mul_le_mul_of_nonneg_left Real.pi_lt_d2.le h3]

/-- Volume of a piece of a tube with parameters in an interval of length `L`. -/
theorem piece (a v : (EuclideanSpace ℝ (Fin 3))) (hv : ‖v‖ = 1) {δ L t0 : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (hS : ∀ x ∈ S, ∃ t : ℝ, t0 ≤ t ∧ t ≤ t0 + L ∧ ‖x - (a + t • v)‖ < δ) :
    volume S ≤ ENNReal.ofReal (40 * δ ^ 2 * (L + δ)) := by
  have hcov : S ⊆ ⋃ k ∈ Finset.range (⌊L / δ⌋₊ + 1), ball (a + (t0 + k * δ) • v) (2 * δ) := by
    intro x hx
    obtain ⟨t, h0, h1, h⟩ := hS x hx
    have hq : 0 ≤ (t - t0) / δ := div_nonneg (by linarith) hδ.le
    refine Set.mem_iUnion₂.mpr ⟨⌊(t - t0) / δ⌋₊, ?_, ?_⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hδ.le)
    · have f1 := Nat.floor_le hq
      have f2 := Nat.lt_floor_add_one ((t - t0) / δ)
      set k : ℝ := (⌊(t - t0) / δ⌋₊ : ℝ)
      rw [le_div_iff₀ hδ] at f1
      rw [div_lt_iff₀ hδ] at f2
      rw [mem_ball, dist_eq_norm]
      have e : x - (a + (t0 + k * δ) • v) = (x - (a + t • v)) + (t - t0 - k * δ) • v := by
        module
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
  calc volume S ≤ volume (⋃ k ∈ Finset.range (⌊L / δ⌋₊ + 1), ball (a + (t0 + k * δ) • v) (2 * δ)) :=
        measure_mono hcov
    _ ≤ ∑ k ∈ Finset.range (⌊L / δ⌋₊ + 1), volume (ball (a + (t0 + k * δ) • v) (2 * δ)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range (⌊L / δ⌋₊ + 1), ENNReal.ofReal (5 * (2 * δ) ^ 3) :=
        Finset.sum_le_sum fun k _ => vol_ball_le _ (by positivity)
    _ = ENNReal.ofReal ((⌊L / δ⌋₊ + 1 : ℕ) * (5 * (2 * δ) ^ 3)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have f1 := Nat.floor_le (div_nonneg hL hδ.le)
        rw [le_div_iff₀ hδ] at f1
        push_cast
        have hd2 : 0 ≤ 40 * δ ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left f1 hd2]

theorem tube_vol (a v : (EuclideanSpace ℝ (Fin 3))) (hv : ‖v‖ = 1) {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    volume (thickening δ (affineSegment ℝ a (a + v))) ≤ ENNReal.ofReal (80 * δ ^ 2) := by
  refine (piece a v hv (L := 1) (t0 := 0) hδ zero_le_one _ ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · intro x hx
    obtain ⟨t, h0, h1, h⟩ := mem_tube.mp hx
    exact ⟨t, h0, by linarith, h⟩
  · have hd2 : 0 ≤ 40 * δ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hd2]

/-- Small powers. -/
theorem small_pow {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d → δ ^ c * K ≤ 1 := by
  refine ⟨(1 / K) ^ (1 / c), by positivity, fun δ hδ hlt => ?_⟩
  have h1 : δ ^ c ≤ ((1 / K) ^ (1 / c)) ^ c := Real.rpow_le_rpow hδ.le hlt.le hc.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hc.ne', Real.rpow_one] at h1
  rwa [le_div_iff₀ hK] at h1

/-- Interpolation: `M` is the mass, `B` the bound of the trilinear integral. -/
theorem interp {ι : Type*} (S : Finset ι) (m k : ι → ℝ) (hm : ∀ i ∈ S, 0 ≤ m i)
    (hk : ∀ i ∈ S, 0 ≤ k i) {M U B : ℝ} (hM : 0 < M) (hB0 : 0 < B)
    (hMk : M / 2 ≤ ∑ i ∈ S, m i * k i) (hU : ∑ i ∈ S, m i ≤ U)
    (hB : ∑ i ∈ S, m i * √(k i ^ 3 / 2) ≤ B) : M ^ 3 ≤ 256 * B ^ 2 * U := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 8 * B / M := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; positivity
  have h1 : ∀ i ∈ S, m i * k i ≤ l ^ 2 * m i + 2 / l * (m i * √(k i ^ 3 / 2)) := by
    intro i hi
    have hk0 := hk i hi
    have hsq := Real.sq_sqrt hk0
    have hs0 := Real.sqrt_nonneg (k i)
    set q := √(k i)
    have h2 : q ^ 3 / 2 ≤ √(k i ^ 3 / 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← hsq]
      have : 0 ≤ q ^ 6 := by positivity
      nlinarith
    have h3 : k i ≤ l ^ 2 + 2 / l * (q ^ 3 / 2) := by
      have e : 2 / l * (q ^ 3 / 2) = q ^ 3 / l := by field_simp
      rw [e, ← hsq]
      rcases le_total q l with h | h
      · have : 0 ≤ q ^ 3 / l := by positivity
        nlinarith
      · have : q ^ 2 ≤ q ^ 3 / l := by
          rw [le_div_iff₀ hl0]
          nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg q)]
        nlinarith [sq_nonneg l]
    have h4 : 2 / l * (q ^ 3 / 2) ≤ 2 / l * √(k i ^ 3 / 2) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left (h3.trans (add_le_add_right h4 _)) (hm i hi)]
  have h2 := hMk.trans (Finset.sum_le_sum h1)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have h3 : 2 / l * ∑ i ∈ S, m i * √(k i ^ 3 / 2) ≤ 2 / l * B := by gcongr
  have h4 : 2 / l * B = M / 4 := by rw [hl]; field_simp; norm_num
  have h5 : l ^ 2 * ∑ i ∈ S, m i ≤ l ^ 2 * U := by gcongr
  have h6 : M / 4 ≤ l ^ 2 * U := by linarith
  rw [hl, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h6
  nlinarith

theorem near_of_floor {x y : (EuclideanSpace ℝ (Fin 3))} {r : ℝ} (hr : 0 < r)
    (h : ∀ i, ⌊x i / (r / 2)⌋ = ⌊y i / (r / 2)⌋) : ‖y - x‖ ≤ r := by
  have hi : ∀ i, (y i - x i) ^ 2 ≤ (r / 2) ^ 2 := by
    intro i
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (h i)
    rw [← sub_div, abs_div, abs_of_pos (half_pos hr), div_lt_one (half_pos hr), abs_sub_comm] at h1
    exact sq_le_sq' (by linarith [(abs_lt.mp h1).1]) (abs_lt.mp h1).2.le
  refine le_of_sq_le_sq ?_ hr.le
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply]
  nlinarith [hi 0, hi 1, hi 2]

theorem floor_near {x y : (EuclideanSpace ℝ (Fin 3))} {r : ℝ} (hr : 0 < r) (h : ‖y - x‖ ≤ r) (i : Fin 3) :
    ⌊x i / (r / 2)⌋ ∈ Finset.Icc (⌊y i / (r / 2)⌋ - 2) (⌊y i / (r / 2)⌋ + 2) := by
  have h1 : |y i - x i| ≤ r := by
    have := PiLp.norm_apply_le (y - x) i
    rw [PiLp.sub_apply, Real.norm_eq_abs] at this
    exact this.trans h
  have h2 : |y i / (r / 2) - x i / (r / 2)| ≤ 2 := by
    rw [← sub_div, abs_div, abs_of_pos (half_pos hr), div_le_iff₀ (half_pos hr)]
    linarith
  rw [abs_le] at h2
  rw [Finset.mem_Icc]
  constructor
  · rw [Int.le_floor]
    push_cast
    linarith [Int.floor_le (y i / (r / 2))]
  · rw [← Int.lt_add_one_iff, Int.floor_lt]
    push_cast
    linarith [Int.lt_floor_add_one (y i / (r / 2))]

open Classical in
/-- Removal of thin cells: the loss is at most (number of cells) times (threshold), per scale. -/
theorem peel_cells {α β : Type*} [DecidableEq β] (S : Finset ℕ) (N : ℕ → α → α → Prop) (c : ℕ → α → β)
    (hc : ∀ i ∈ S, ∀ x y, c i x = c i y → N i x y) (t : ℕ → ℝ) (ht : ∀ i, 0 ≤ t i) (W : Finset α) :
    ∃ C ⊆ W, (∀ i ∈ S, ∀ v ∈ C, t i ≤ ((C.filter (N i v)).card : ℝ)) ∧
      (W.card : ℝ) ≤ C.card + ∑ i ∈ S, ((W.image (c i)).card : ℝ) * t i := by
  induction W using Finset.strongInduction with
  | H W ih =>
    by_cases hst : ∀ i ∈ S, ∀ v ∈ W, t i ≤ ((W.filter (N i v)).card : ℝ)
    · refine ⟨W, subset_rfl, hst, ?_⟩
      have : 0 ≤ ∑ i ∈ S, ((W.image (c i)).card : ℝ) * t i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (ht i)
      linarith
    · push Not at hst
      obtain ⟨i, hi, v, hv, hlt⟩ := hst
      have hsub : W.filter (fun w => ¬ c i v = c i w) ⊂ W := by
        refine Finset.filter_ssubset.mpr ⟨v, hv, ?_⟩
        simp
      obtain ⟨C, hCW, hCs, hCc⟩ := ih _ hsub
      refine ⟨C, hCW.trans hsub.subset, hCs, ?_⟩
      have h1 : ((W.filter fun w => c i v = c i w).card : ℝ) ≤ t i := by
        refine le_trans ?_ hlt.le
        exact_mod_cast Finset.card_le_card
          (Finset.monotone_filter_right _ fun w _ hw => hc i hi v w hw)
      have h2 : ((W.filter fun w => c i v = c i w).card : ℝ) +
          ((W.filter fun w => ¬ c i v = c i w).card : ℝ) = W.card := by
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := W) (fun w => c i v = c i w)
      have h3 : ∑ k ∈ S, (((W.filter fun w => ¬ c i v = c i w).image (c k)).card : ℝ) * t k + t i ≤
          ∑ k ∈ S, ((W.image (c k)).card : ℝ) * t k := by
        rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
        have h4 : (((W.filter fun w => ¬ c i v = c i w).image (c i)).card : ℝ) + 1 ≤
            ((W.image (c i)).card : ℝ) := by
          have : ((W.filter fun w => ¬ c i v = c i w).image (c i)).card < (W.image (c i)).card := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.image_subset_image (Finset.filter_subset _ _), fun h => ?_⟩)
            have hm : c i v ∈ W.image (c i) := Finset.mem_image_of_mem _ hv
            rw [← h] at hm
            obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hm
            exact (Finset.mem_filter.mp hw).2 hwe.symm
          exact_mod_cast this
        have h5 : ∑ k ∈ S.erase i, (((W.filter fun w => ¬ c i v = c i w).image (c k)).card : ℝ) * t k
            ≤ ∑ k ∈ S.erase i, ((W.image (c k)).card : ℝ) * t k := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (ht k)
          exact_mod_cast Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
        nlinarith [mul_le_mul_of_nonneg_right h4 (ht i)]
      linarith

theorem floor_half {x y : ℝ} {r : ℝ} (hr : 0 < r)
    (h : ⌊x / (r * (1 / 2) / 2)⌋ = ⌊y / (r * (1 / 2) / 2)⌋) : ⌊x / (r / 2)⌋ = ⌊y / (r / 2)⌋ := by
  have key : ∀ z : ℝ, ⌊z / (r / 2)⌋ = ⌊z / (r * (1 / 2) / 2)⌋ / 2 := by
    intro z
    have e : z / (r * (1 / 2) / 2) = 2 * (z / (r / 2)) := by field_simp
    rw [e]
    set t := z / (r / 2)
    have h1 := Int.floor_le (2 * t)
    have h2 := Int.lt_floor_add_one (2 * t)
    have h3 : 2 * (⌊2 * t⌋ / 2) ≤ ⌊2 * t⌋ := by omega
    have h4 : ⌊2 * t⌋ + 1 ≤ 2 * (⌊2 * t⌋ / 2) + 2 := by omega
    have h3' : (2 : ℝ) * ((⌊2 * t⌋ / 2 : ℤ) : ℝ) ≤ (⌊2 * t⌋ : ℝ) := by exact_mod_cast h3
    have h4' : (⌊2 * t⌋ : ℝ) + 1 ≤ 2 * ((⌊2 * t⌋ / 2 : ℤ) : ℝ) + 2 := by exact_mod_cast h4
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  rw [key, key, h]

open Classical in
/-- If fewer than half of the triples of `P` are transversal, a quarter of `P` is near a plane. -/
theorem plane_exists (P : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (hP : ∀ v ∈ P, ‖v.2‖ = 1) (hne : P.Nonempty) {s : ℝ}
    (hs : 0 < s)
    (hT : (((P ×ˢ P ×ˢ P).filter fun p => s ^ 2 ≤ |((p.1.2 1 * p.2.1.2 2 - p.1.2 2 * p.2.1.2 1) * p.2.2.2 0
            + (p.1.2 2 * p.2.1.2 0 - p.1.2 0 * p.2.1.2 2) * p.2.2.2 1
            + (p.1.2 0 * p.2.1.2 1 - p.1.2 1 * p.2.1.2 0) * p.2.2.2 2)|).card : ℝ) <
      (P.card : ℝ) ^ 3 / 2) :
    ∃ n : (EuclideanSpace ℝ (Fin 3)), ‖n‖ = 1 ∧ (P.card : ℝ) ≤ 4 * ((P.filter fun v => |inner ℝ v.2 n| ≤ s).card : ℝ) := by
  by_contra hcon
  push Not at hcon
  have hn : (0 : ℝ) < P.card := by exact_mod_cast hne.card_pos
  have hrow : ∀ v ∈ P, ∑ w ∈ P, ((P.filter fun z => |((v.2 1 * w.2 2 - v.2 2 * w.2 1) * z.2 0
            + (v.2 2 * w.2 0 - v.2 0 * w.2 2) * z.2 1
            + (v.2 0 * w.2 1 - v.2 1 * w.2 0) * z.2 2)| < s ^ 2).card : ℝ) ≤
      (P.card : ℝ) ^ 2 / 2 := by
    intro v hv
    obtain ⟨n0, h0, H⟩ := plane_pair v.2 (hP v hv) hs
    have h1 : ∀ w ∈ P, ((P.filter fun z => |((v.2 1 * w.2 2 - v.2 2 * w.2 1) * z.2 0
            + (v.2 2 * w.2 0 - v.2 0 * w.2 2) * z.2 1
            + (v.2 0 * w.2 1 - v.2 1 * w.2 0) * z.2 2)| < s ^ 2).card : ℝ) ≤
        (if |inner ℝ w.2 n0| ≤ s then (P.card : ℝ) else 0) + (P.card : ℝ) / 4 := by
      intro w hw
      by_cases hw0 : |inner ℝ w.2 n0| ≤ s
      · rw [if_pos hw0]
        have : ((P.filter fun z => |((v.2 1 * w.2 2 - v.2 2 * w.2 1) * z.2 0
            + (v.2 2 * w.2 0 - v.2 0 * w.2 2) * z.2 1
            + (v.2 0 * w.2 1 - v.2 1 * w.2 0) * z.2 2)| < s ^ 2).card : ℝ) ≤ P.card := by
          exact_mod_cast Finset.card_filter_le _ _
        linarith
      · rw [if_neg hw0]
        obtain ⟨n, hn1, hn2⟩ := (H w.2 (hP w hw)).resolve_left hw0
        have h3 : ((P.filter fun z => |((v.2 1 * w.2 2 - v.2 2 * w.2 1) * z.2 0
            + (v.2 2 * w.2 0 - v.2 0 * w.2 2) * z.2 1
            + (v.2 0 * w.2 1 - v.2 1 * w.2 0) * z.2 2)| < s ^ 2).card : ℝ) ≤
            (P.filter fun z => |inner ℝ z.2 n| ≤ s).card := by
          exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun (z : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) _ hz => hn2 z.2 hz)
        linarith [hcon n hn1]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    nlinarith [hcon n0 h0]
  have hsum : (((P ×ˢ P ×ˢ P).filter fun p => ¬ s ^ 2 ≤ |((p.1.2 1 * p.2.1.2 2 - p.1.2 2 * p.2.1.2 1) * p.2.2.2 0
            + (p.1.2 2 * p.2.1.2 0 - p.1.2 0 * p.2.1.2 2) * p.2.2.2 1
            + (p.1.2 0 * p.2.1.2 1 - p.1.2 1 * p.2.1.2 0) * p.2.2.2 2)|).card : ℝ) ≤
      (P.card : ℝ) ^ 3 / 2 := by
    have e : (((P ×ˢ P ×ˢ P).filter fun p => ¬ s ^ 2 ≤ |((p.1.2 1 * p.2.1.2 2 - p.1.2 2 * p.2.1.2 1) * p.2.2.2 0
            + (p.1.2 2 * p.2.1.2 0 - p.1.2 0 * p.2.1.2 2) * p.2.2.2 1
            + (p.1.2 0 * p.2.1.2 1 - p.1.2 1 * p.2.1.2 0) * p.2.2.2 2)|).card : ℝ) =
        ∑ v ∈ P, ∑ w ∈ P, ((P.filter fun z => |((v.2 1 * w.2 2 - v.2 2 * w.2 1) * z.2 0
            + (v.2 2 * w.2 0 - v.2 0 * w.2 2) * z.2 1
            + (v.2 0 * w.2 1 - v.2 1 * w.2 0) * z.2 2)| < s ^ 2).card : ℝ) := by
      rw [Finset.card_filter, Finset.sum_product]
      push_cast
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.card_filter]
      push_cast
      simp only [not_le]
    rw [e]
    refine (Finset.sum_le_sum hrow).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have htot : (((P ×ˢ P ×ˢ P).filter fun p => s ^ 2 ≤ |((p.1.2 1 * p.2.1.2 2 - p.1.2 2 * p.2.1.2 1) * p.2.2.2 0
            + (p.1.2 2 * p.2.1.2 0 - p.1.2 0 * p.2.1.2 2) * p.2.2.2 1
            + (p.1.2 0 * p.2.1.2 1 - p.1.2 1 * p.2.1.2 0) * p.2.2.2 2)|).card : ℝ) +
      (((P ×ˢ P ×ˢ P).filter fun p => ¬ s ^ 2 ≤ |((p.1.2 1 * p.2.1.2 2 - p.1.2 2 * p.2.1.2 1) * p.2.2.2 0
            + (p.1.2 2 * p.2.1.2 0 - p.1.2 0 * p.2.1.2 2) * p.2.2.2 1
            + (p.1.2 0 * p.2.1.2 1 - p.1.2 1 * p.2.1.2 0) * p.2.2.2 2)|).card : ℝ) =
      (P.card : ℝ) ^ 3 := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not, Finset.card_product,
      Finset.card_product]
    push_cast
    ring
  linarith

/-- The set of directions whose shading contains `x`. -/
theorem pat_ex : ∃ f : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → (((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) → (EuclideanSpace ℝ (Fin 3)) → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))),
    ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (x : (EuclideanSpace ℝ (Fin 3))) (v : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))), v ∈ f V Y x ↔ v ∈ V ∧ x ∈ Y v := by
  classical
  exact ⟨fun V Y x => V.filter fun v => x ∈ Y v, fun V Y x v => Finset.mem_filter⟩

theorem mem_pat {V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} {Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))} {x : (EuclideanSpace ℝ (Fin 3))} {v : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} :
    v ∈ Classical.choose pat_ex V Y x ↔ v ∈ V ∧ x ∈ Y v := Classical.choose_spec pat_ex V Y x v

theorem meas_pat (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (Q : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop) : MeasurableSet {x | Q (Classical.choose pat_ex V Y x)} := by
  classical
  induction V using Finset.induction_on generalizing Q with
  | empty =>
    have : ∀ x, Classical.choose pat_ex ∅ Y x = ∅ := by
      intro x
      ext z
      simp [mem_pat]
    simp only [this]
    exact MeasurableSet.const _
  | insert v V hv ih =>
    have h1 := ih (fun w hw => hm w (Finset.mem_insert_of_mem hw))
    have hYv := hm v (Finset.mem_insert_self v V)
    have e : {x | Q (Classical.choose pat_ex (insert v V) Y x)} =
        (Y v ∩ {x | Q (insert v (Classical.choose pat_ex V Y x))}) ∪ ((Y v)ᶜ ∩ {x | Q (Classical.choose pat_ex V Y x)}) := by
      ext x
      by_cases hx : x ∈ Y v
      · have h : Classical.choose pat_ex (insert v V) Y x = insert v (Classical.choose pat_ex V Y x) := by
          ext z
          simp only [mem_pat, Finset.mem_insert]
          constructor
          · rintro ⟨h | h, h'⟩
            · exact Or.inl h
            · exact Or.inr ⟨h, h'⟩
          · rintro (rfl | ⟨h, h'⟩)
            · exact ⟨Or.inl rfl, hx⟩
            · exact ⟨Or.inr h, h'⟩
        simp [h, hx]
      · have h : Classical.choose pat_ex (insert v V) Y x = Classical.choose pat_ex V Y x := by
          ext z
          simp only [mem_pat, Finset.mem_insert]
          constructor
          · rintro ⟨h | h, h'⟩
            · exact absurd (h ▸ h') hx
            · exact ⟨h, h'⟩
          · rintro ⟨h, h'⟩
            exact ⟨Or.inr h, h'⟩
        simp [h, hx]
    rw [e]
    exact (hYv.inter (h1 fun P => Q (insert v P))).union (hYv.compl.inter (h1 Q))

theorem fam_vol (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (S : Finset (Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))) (hS : ∀ P ∈ S, P.Nonempty) :
    volume.real {x | Classical.choose pat_ex V Y x ∈ S} = ∑ P ∈ S, volume.real {x | Classical.choose pat_ex V Y x = P} := by
  have e : {x | Classical.choose pat_ex V Y x ∈ S} = ⋃ P ∈ S, {x | Classical.choose pat_ex V Y x = P} := by
    ext x
    simp
  have h1 : Set.PairwiseDisjoint (↑S) fun P => {x | Classical.choose pat_ex V Y x = P} := by
    intro P _ P' _ hne
    refine Set.disjoint_left.mpr fun x hx hx' => hne ?_
    exact (show Classical.choose pat_ex V Y x = P from hx).symm.trans hx'
  have h2 : ∀ P ∈ S, MeasurableSet {x | Classical.choose pat_ex V Y x = P} := by
    intro P _
    exact meas_pat Y V hm fun Q => Q = P
  have h3 : ∀ P ∈ S, volume {x | Classical.choose pat_ex V Y x = P} ≠ ⊤ := by
    intro P hP
    obtain ⟨v, hv⟩ := hS P hP
    by_cases hvV : v ∈ V
    · refine measure_ne_top_of_subset ?_ (hf v hvV)
      intro x hx
      have hx' : Classical.choose pat_ex V Y x = P := hx
      rw [← hx'] at hv
      exact (mem_pat.mp hv).2
    · have : {x | Classical.choose pat_ex V Y x = P} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => hvV ?_
        have hx' : Classical.choose pat_ex V Y x = P := hx
        rw [← hx'] at hv
        exact (mem_pat.mp hv).1
      rw [this, measure_empty]
      exact ENNReal.zero_ne_top
  rw [e, measureReal_biUnion_finset h1 h2 h3]

open Classical in
theorem y_eq (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (S : Finset (Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))) (hS : ∀ P ∈ S, P.Nonempty)
    (w : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (hw : w ∈ V) :
    volume.real (Y w ∩ {x | Classical.choose pat_ex V Y x ∈ S}) =
      ∑ P ∈ S, if w ∈ P then volume.real {x | Classical.choose pat_ex V Y x = P} else 0 := by
  rw [← Finset.sum_filter, ← fam_vol Y V hm hf _ fun P hP => hS P (Finset.mem_filter.mp hP).1]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_filter, mem_pat]
  tauto

theorem pat_fin {V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} {Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))} (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤)
    {P : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} (hP : P.Nonempty) : volume {x | Classical.choose pat_ex V Y x = P} ≠ ⊤ := by
  obtain ⟨v, hv⟩ := hP
  by_cases hvV : v ∈ V
  · refine measure_ne_top_of_subset ?_ (hf v hvV)
    intro x hx
    have hx' : Classical.choose pat_ex V Y x = P := hx
    rw [← hx'] at hv
    exact (mem_pat.mp hv).2
  · have : {x | Classical.choose pat_ex V Y x = P} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => hvV ?_
      have hx' : Classical.choose pat_ex V Y x = P := hx
      rw [← hx'] at hv
      exact (mem_pat.mp hv).1
    rw [this, measure_empty]
    exact ENNReal.zero_ne_top

open Classical in
/-- The trilinear integral bound, read on the patterns with many transversal triples. -/
theorem tri_sum (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (T Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (hYT : ∀ v ∈ V, Y v ⊆ T v)
    (S : Finset (Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))) (hS : ∀ P ∈ S, P.Nonempty) {h B : ℝ} (hB0 : 0 ≤ B)
    (hT : ∀ P ∈ S, (P.card : ℝ) ^ 3 / 2 ≤
      ((P ×ˢ P ×ˢ P).filter fun p => h ≤ |((p.1.2 1 * p.2.1.2 2 - p.1.2 2 * p.2.1.2 1) * p.2.2.2 0
            + (p.1.2 2 * p.2.1.2 0 - p.1.2 0 * p.2.1.2 2) * p.2.2.2 1
            + (p.1.2 0 * p.2.1.2 1 - p.1.2 1 * p.2.1.2 0) * p.2.2.2 2)|).card)
    (hB : ∫⁻ x : (EuclideanSpace ℝ (Fin 3)), ENNReal.ofReal (√({p : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) × ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) × ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) | (p.1 ∈ V ∧ x ∈ T p.1) ∧
        (p.2.1 ∈ V ∧ x ∈ T p.2.1) ∧ (p.2.2 ∈ V ∧ x ∈ T p.2.2) ∧
        h ≤ |((p.1.2 1 * p.2.1.2 2 - p.1.2 2 * p.2.1.2 1) * p.2.2.2 0
            + (p.1.2 2 * p.2.1.2 0 - p.1.2 0 * p.2.1.2 2) * p.2.2.2 1
            + (p.1.2 0 * p.2.1.2 1 - p.1.2 1 * p.2.1.2 0) * p.2.2.2 2)|}.ncard : ℝ)) ≤ ENNReal.ofReal B) :
    ∑ P ∈ S, volume.real {x | Classical.choose pat_ex V Y x = P} * √((P.card : ℝ) ^ 3 / 2) ≤ B := by
  have hmP : ∀ P : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), MeasurableSet {x | Classical.choose pat_ex V Y x = P} := fun P =>
    meas_pat Y V hm fun Q => Q = P
  have h1 : ∫⁻ x : (EuclideanSpace ℝ (Fin 3)), ∑ P ∈ S, ({x | Classical.choose pat_ex V Y x = P} : Set (EuclideanSpace ℝ (Fin 3))).indicator
      (fun _ => ENNReal.ofReal (√((P.card : ℝ) ^ 3 / 2))) x ≤ ENNReal.ofReal B := by
    refine (lintegral_mono fun x => ?_).trans hB
    have e : ∑ P ∈ S, ({x | Classical.choose pat_ex V Y x = P} : Set (EuclideanSpace ℝ (Fin 3))).indicator
        (fun _ => ENNReal.ofReal (√((P.card : ℝ) ^ 3 / 2))) x =
        if Classical.choose pat_ex V Y x ∈ S then ENNReal.ofReal (√(((Classical.choose pat_ex V Y x).card : ℝ) ^ 3 / 2)) else 0 := by
      rw [← Finset.sum_ite_eq S (Classical.choose pat_ex V Y x) fun P => ENNReal.ofReal (√((P.card : ℝ) ^ 3 / 2))]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Set.indicator_apply]
      rfl
    rw [e]
    split_ifs with hx
    · refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ((hT _ hx).trans ?_))
      rw [← Set.ncard_coe_finset]
      refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ ?_)
      · intro p hp
        have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        obtain ⟨g1, g2⟩ := Finset.mem_product.mp hp'.1
        obtain ⟨g2, g3⟩ := Finset.mem_product.mp g2
        have g1 := mem_pat.mp g1
        have g2 := mem_pat.mp g2
        have g3 := mem_pat.mp g3
        exact ⟨⟨g1.1, hYT _ g1.1 g1.2⟩, ⟨g2.1, hYT _ g2.1 g2.2⟩, ⟨g3.1, hYT _ g3.1 g3.2⟩, hp'.2⟩
      · refine (V ×ˢ V ×ˢ V).finite_toSet.subset fun p hp => ?_
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨hp.1.1, Finset.mem_product.mpr ⟨hp.2.1.1, hp.2.2.1.1⟩⟩)
    · exact zero_le
  rw [lintegral_finsetSum S fun P _ => measurable_const.indicator (hmP P)] at h1
  have h2 : ∑ P ∈ S, ∫⁻ x : (EuclideanSpace ℝ (Fin 3)), ({x | Classical.choose pat_ex V Y x = P} : Set (EuclideanSpace ℝ (Fin 3))).indicator
      (fun _ => ENNReal.ofReal (√((P.card : ℝ) ^ 3 / 2))) x =
      ENNReal.ofReal (∑ P ∈ S, volume.real {x | Classical.choose pat_ex V Y x = P} * √((P.card : ℝ) ^ 3 / 2)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun P _ => by positivity]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [lintegral_indicator_const (hmP P), ENNReal.ofReal_mul measureReal_nonneg,
      ofReal_measureReal (pat_fin hf (hS P hP)), mul_comm]
  rw [h2] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hB0).mp h1

open Classical in
/-- Mass of the shadings cut by a pattern-dependent condition. -/
theorem cut_mass (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (S : Finset (Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))) (hS : ∀ P ∈ S, P.Nonempty)
    (hSV : ∀ P ∈ S, P ⊆ V) (G : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop) :
    ∑ v ∈ V, volume.real (Y v ∩ {x | Classical.choose pat_ex V Y x ∈ S.filter fun P => G v P}) =
      ∑ P ∈ S, volume.real {x | Classical.choose pat_ex V Y x = P} * ((P.filter fun v => G v P).card : ℝ) := by
  rw [Finset.sum_congr rfl fun v hv => y_eq Y V hm hf (S.filter fun P => G v P)
    (fun P hP => hS P (Finset.mem_filter.mp hP).1) v hv]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P hP => ?_
  have e : ∀ v ∈ V, (if G v P then (if v ∈ P then volume.real {x | Classical.choose pat_ex V Y x = P} else 0) else 0) =
      if v ∈ P.filter (fun v => G v P) then volume.real {x | Classical.choose pat_ex V Y x = P} else 0 := by
    intro v _
    by_cases h1 : G v P <;> by_cases h2 : v ∈ P <;> simp [h1, h2]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm,
    Finset.inter_eq_right.mpr ((Finset.filter_subset _ _).trans (hSV P hP))]

theorem bnd_mono {δ ε ε' n : ℝ} {m : ENNReal} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : ε ≤ ε') (hn : 0 ≤ n)
    (H : ENNReal.ofReal (δ ^ ε * n * δ ^ 2) ≤ m) : ENNReal.ofReal (δ ^ ε' * n * δ ^ 2) ≤ m := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) H
  have := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 h
  gcongr

theorem mass_real {V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} {Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))} (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (x : ℝ) :
    ENNReal.ofReal x ≤ ∑ v ∈ V, volume (Y v) ↔ x ≤ ∑ v ∈ V, volume.real (Y v) := by
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.sum_ne_top.mpr hf), ENNReal.toReal_sum hf]
  rfl

open Classical in
/-- Cutting the shadings by a condition on the direction and on the pattern of the point. -/
theorem cut (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (G : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop) :
    ∃ Z : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3)), (∀ v, Z v ⊆ Y v) ∧ (∀ v ∈ V, MeasurableSet (Z v)) ∧
      (∀ v ∈ V, ∀ x, x ∈ Z v ↔ x ∈ Y v ∧ G v (Classical.choose pat_ex V Y x)) ∧
      ∑ v ∈ V, volume.real (Z v) = ∑ P ∈ V.powerset.filter (fun P => P.Nonempty),
        volume.real {x | Classical.choose pat_ex V Y x = P} * ((P.filter fun v => G v P).card : ℝ) := by
  obtain ⟨S0, hd⟩ : ∃ S0 : Finset (Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))), S0 = V.powerset.filter (fun P => P.Nonempty) :=
    ⟨_, rfl⟩
  rw [← hd]
  have hS0 : ∀ P ∈ S0, P.Nonempty := fun P hP => by
    rw [hd] at hP; exact (Finset.mem_filter.mp hP).2
  have hS0V : ∀ P ∈ S0, P ⊆ V := fun P hP => by
    rw [hd] at hP; exact Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
  have hin : ∀ P : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), P ⊆ V → P.Nonempty → P ∈ S0 := fun P h1 h2 => by
    rw [hd]; exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h2⟩
  clear hd
  have hc := cut_mass V Y hm hf S0 hS0 hS0V G
  refine ⟨fun v => Y v ∩ {x | Classical.choose pat_ex V Y x ∈ S0.filter fun P => G v P}, fun v => Set.inter_subset_left,
    fun v hv => (hm v hv).inter (meas_pat Y V hm fun Q => Q ∈ S0.filter fun P => G v P), ?_, hc⟩
  intro v hv x
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (Finset.mem_filter.mp h2).2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Finset.mem_filter.mpr ⟨hin _ (fun w hw => (mem_pat.mp hw).1)
      ⟨v, mem_pat.mpr ⟨hv, h1⟩⟩, h2⟩⟩

open Classical in
theorem mass_pat (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) :
    ∑ v ∈ V, volume.real (Y v) = ∑ P ∈ V.powerset.filter (fun P => P.Nonempty),
        volume.real {x | Classical.choose pat_ex V Y x = P} * (P.card : ℝ) := by
  obtain ⟨Z, h1, h2, h3, h4⟩ := cut V Y hm hf fun _ _ => True
  simp only [Finset.filter_true] at h4
  rw [← h4]
  refine Finset.sum_congr rfl fun v hv => ?_
  congr 1
  ext x
  rw [h3 v hv x]
  simp

theorem fin_facts {V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} {Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hV : ∀ v ∈ V, ‖v.2‖ = 1)
    (hY : ∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) :
    (∀ v ∈ V, volume (Y v) ≠ ⊤) ∧ volume (⋃ v ∈ V, Y v) ≠ ⊤ := by
  have hf : ∀ v ∈ V, volume (Y v) ≠ ⊤ := fun v hv =>
    (((measure_mono (hY v hv).2).trans (tube_vol v.1 v.2 (hV v hv) hδ hδ1)).trans_lt
      ENNReal.ofReal_lt_top).ne
  exact ⟨hf, ((measure_biUnion_finset_le V Y).trans_lt (ENNReal.sum_lt_top.mpr fun v hv =>
      (hf v hv).lt_top)).ne⟩

theorem lower_mass {V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} {Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))} {e d : ℝ} (he : 0 ≤ e) (hd : 0 < d)
    (hM : e * (V.card : ℝ) * d ≤ ∑ v ∈ V, volume.real (Y v))
    (hY : ∀ v ∈ V, volume.real (Y v) ≤ 80 * d) :
    e * (V.card : ℝ) ≤ 160 * (((V.filter fun v => e / 2 * d ≤ volume.real (Y v)).card : ℕ) : ℝ) := by
  have k1 : ∀ v ∈ V, volume.real (Y v) ≤
      (if e / 2 * d ≤ volume.real (Y v) then 80 * d else 0) + e / 2 * d := by
    intro v hv
    have h0 : 0 ≤ e / 2 * d := by positivity
    split_ifs with h
    · linarith [hY v hv]
    · linarith [not_le.mp h]
  have k2 := hM.trans (Finset.sum_le_sum k1)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at k2
  refine le_of_mul_le_mul_right ?_ hd
  linarith

theorem fin_arithA {δ ε η q M U : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hη : η ≤ ε / 16) {ζ : ℝ} (hζ : ζ ≤ ε / 16)
    (hq : 0 < q) (hq1 : q ≤ 10 ^ 4 * δ ^ (-ζ)) (hM : δ ^ η * q ≤ M)
    (h5 : δ ^ (ε / 4) * 2560000 ≤ 1)
    (h : M ^ 3 ≤ 256 * (δ ^ (-(ε / 8)) * √(q ^ 3)) ^ 2 * U) : δ ^ ε * q ≤ U := by
  have hE : 0 < δ ^ η := Real.rpow_pos_of_pos hδ _
  have hF : 0 < δ ^ (ε / 8) := Real.rpow_pos_of_pos hδ _
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.rpow_neg hδ.le] at h
  have h1 : (δ ^ η * q) ^ 3 ≤ M ^ 3 := by gcongr
  have h2 : (δ ^ η) ^ 3 * (δ ^ (ε / 8)) ^ 2 ≤ 256 * U := by
    have h3 := h1.trans h
    have h4 : (δ ^ η) ^ 3 * q ^ 3 ≤ (256 * ((δ ^ (ε / 8))⁻¹) ^ 2 * U) * q ^ 3 := by
      calc _ = (δ ^ η * q) ^ 3 := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    have h6 := le_of_mul_le_mul_right h4 (by positivity)
    calc _ ≤ (256 * ((δ ^ (ε / 8))⁻¹) ^ 2 * U) * (δ ^ (ε / 8)) ^ 2 := by gcongr
      _ = _ := by field_simp
  have h7 : δ ^ ε ≤ (δ ^ η) ^ 3 * (δ ^ (ε / 8)) ^ 2 * δ ^ (ε / 4) * δ ^ ζ := by
    rw [← Real.rpow_natCast (δ ^ η), ← Real.rpow_natCast (δ ^ (ε / 8)), ← Real.rpow_mul hδ.le,
      ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
    refine Real.rpow_le_rpow_of_exponent_ge hδ hδ1 ?_
    push_cast
    linarith
  have hG : 0 < δ ^ (ε / 4) := Real.rpow_pos_of_pos hδ _
  have hU : 0 ≤ U := by
    have : 0 < (δ ^ η) ^ 3 * (δ ^ (ε / 8)) ^ 2 := by positivity
    linarith
  have h8 : δ ^ ε ≤ 256 * U * δ ^ (ε / 4) * δ ^ ζ := h7.trans (by gcongr)
  have hZ : 0 < δ ^ ζ := Real.rpow_pos_of_pos hδ _
  calc δ ^ ε * q ≤ (256 * U * δ ^ (ε / 4) * δ ^ ζ) * (10 ^ 4 * δ ^ (-ζ)) := by gcongr
    _ = U * (δ ^ (ε / 4) * 2560000) * (δ ^ ζ * δ ^ (-ζ)) := by ring
    _ = U * (δ ^ (ε / 4) * 2560000) := by
        rw [← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ U * 1 := by gcongr
    _ = U := mul_one U

/-- The number of dyadic multiplicity levels is absorbed in a small power. -/
theorem levels {δ x N : ℝ} {k : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hN : δ ^ 3 * N ≤ 10 ^ 4)
    (hk : (2 : ℝ) ^ k ≤ N) (hx : 0 ≤ x) (h : x * (4 * (Real.logb 2 (1 / δ) + 1)) ≤ 1) :
    x * ((k : ℝ) + 1) ≤ 4 := by
  have h1 : (k : ℝ) ≤ 14 + 3 * Real.logb 2 (1 / δ) := by
    have e : (14 : ℝ) + 3 * Real.logb 2 (1 / δ) = Real.logb 2 (16384 * (1 / δ) ^ 3) := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
        show (16384 : ℝ) = 2 ^ (14 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      push_cast
      ring
    rw [e, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast, div_pow,
      one_pow, mul_one_div, le_div_iff₀ (by positivity)]
    have : 2 ^ k * δ ^ 3 ≤ N * δ ^ 3 := by gcongr
    linarith
  have h2 : 0 ≤ Real.logb 2 (1 / δ) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hδ]; linarith)
  calc x * ((k : ℝ) + 1) ≤ x * (4 * (4 * (Real.logb 2 (1 / δ) + 1))) := by
        gcongr
        linarith
    _ = 4 * (x * (4 * (Real.logb 2 (1 / δ) + 1))) := by ring
    _ ≤ 4 := by linarith

open Classical in
/-- Pigeonhole on the multiplicity: it is enough to treat shadings of constant multiplicity. -/
theorem regular (C : ℝ → ℝ → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop)
    (hC2 : ∀ ζ ζ' δ V, 0 < δ → δ ≤ 1 → ζ ≤ ζ' → C ζ δ V → C ζ' δ V)
    (hC3 : ∀ ζ δ V, 0 < δ → δ ≤ 1 → C ζ δ V → δ ^ 2 * (V.card : ℝ) ≤ 10 ^ 4 * δ ^ (-ζ))
    (hC4 : ∀ ζ δ V, C ζ δ V → ∃ u : (EuclideanSpace ℝ (Fin 3)), ‖u‖ = 1 ∧ ∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3)
    (ε κ θ α : ℝ) (h : (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ((∃ n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ κ)) ∧ (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤
          δ ^ (-α) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) ∧ (∃ μ : ℝ, 0 < μ ∧ ∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧
        ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ)) → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v))) :
    (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      Measurable n → (∀ x, ‖n x‖ = 1) → (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ κ) → (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤
          δ ^ (-α) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) := by
  obtain ⟨ζ, hζ, η₂, hη₂, d₂, hd₂, G⟩ := h
  obtain ⟨d₃, hd₃, hd₃1, G3⟩ := log_absorb (η₂ / 4) (by linarith)
  obtain ⟨d₄, hd₄, G4⟩ := small_pow (c := η₂ / 4) (K := 4) (by linarith) (by norm_num)
  refine ⟨min ζ 1, lt_min hζ one_pos, η₂ / 2, by linarith, min d₂ (min d₃ d₄), lt_min hd₂ (lt_min hd₃ hd₄), ?_⟩
  intro δ hδ hlt V Y n hCV hY hM hn hn1 hpl hbr
  simp only [lt_min_iff] at hlt
  obtain ⟨hl2, hl3, hl4⟩ := hlt
  have hδ1 : δ ≤ 1 := (hl3.trans_le hd₃1).le
  obtain ⟨u, hu, hV⟩ := hC4 _ _ _ hCV
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · simp
  obtain ⟨hf, hUf⟩ := fin_facts hδ hδ1 (fun v hv => (hV v hv).1) hY
  have hm : ∀ v ∈ V, MeasurableSet (Y v) := fun v hv => (hY v hv).1
  rw [mass_real hf] at hM
  have hcuts := fun k : ℕ => cut V Y hm hf fun _ P => Nat.log 2 P.card = k
  choose Z hZY hZm hZi hZs using hcuts
  have hZf : ∀ k, ∀ v ∈ V, volume (Z k v) ≠ ⊤ := fun k v hv =>
    measure_ne_top_of_subset (hZY k v) (hf v hv)
  have htot : ∑ k ∈ Finset.range (Nat.log 2 V.card + 1), ∑ v ∈ V, volume.real (Z k v) =
      ∑ v ∈ V, volume.real (Y v) := by
    rw [mass_pat V Y hm hf, Finset.sum_congr rfl fun k _ => hZs k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hPV := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
    rw [Finset.sum_eq_single_of_mem (Nat.log 2 P.card) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right (Finset.card_le_card hPV))))]
    · simp
    · intro k _ hk
      simp [hk.symm]
  have hN3 : δ ^ 3 * (V.card : ℝ) ≤ 10 ^ 4 := by
    have k1 := hC3 _ _ _ hδ hδ1 (hC2 _ 1 _ _ hδ hδ1 (min_le_right _ _) hCV)
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hδ] at k1
    exact le_trans (le_of_eq (by ring)) k1
  have hlev : δ ^ (η₂ / 4) * ((Nat.log 2 V.card : ℕ) + 1 : ℝ) ≤ 4 := by
    refine levels hδ hδ1 hN3 ?_ (Real.rpow_nonneg hδ.le _) (G3 δ hδ hl3)
    exact_mod_cast Nat.pow_log_le_self 2 hVne.card_pos.ne'
  obtain ⟨k, _, hk⟩ : ∃ k ∈ Finset.range (Nat.log 2 V.card + 1),
      δ ^ η₂ * (V.card : ℝ) * δ ^ 2 ≤ ∑ v ∈ V, volume.real (Z k v) := by
    refine Finset.exists_le_of_sum_le ⟨0, by simp⟩ ?_
    rw [htot, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine le_trans ?_ hM
    have e : δ ^ η₂ = δ ^ (η₂ / 2) * (δ ^ (η₂ / 4) * δ ^ (η₂ / 4)) := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; congr 1; ring
    have p1 : 0 < δ ^ (η₂ / 2) := Real.rpow_pos_of_pos hδ _
    have p2 : 0 < δ ^ (η₂ / 4) := Real.rpow_pos_of_pos hδ _
    have q := G4 δ hδ hl4
    push_cast
    rw [e]
    calc _ = δ ^ (η₂ / 2) * (V.card : ℝ) * δ ^ 2 *
          (δ ^ (η₂ / 4) * (δ ^ (η₂ / 4) * ((Nat.log 2 V.card : ℕ) + 1 : ℝ))) := by ring
      _ ≤ δ ^ (η₂ / 2) * (V.card : ℝ) * δ ^ 2 * (δ ^ (η₂ / 4) * 4) := by gcongr
      _ ≤ δ ^ (η₂ / 2) * (V.card : ℝ) * δ ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  have hZeq : ∀ v ∈ V, ∀ x ∈ Z k v, (∀ w ∈ V, (x ∈ Z k w ↔ x ∈ Y w)) ∧
      Nat.log 2 (Classical.choose pat_ex V Y x).card = k := by
    intro v hv x hx
    have h0 := ((hZi k v hv x).mp hx).2
    exact ⟨fun w hw => ⟨fun h => hZY k w h, fun h => (hZi k w hw x).mpr ⟨h, h0⟩⟩, h0⟩
  have hset : ∀ v ∈ V, ∀ x ∈ Z k v, {w | w ∈ V ∧ x ∈ Z k w} = {w | w ∈ V ∧ x ∈ Y w} := by
    intro v hv x hx
    ext w
    exact and_congr_right fun hw => (hZeq v hv x hx).1 w hw
  refine (G δ hδ hl2 V (Z k) (hC2 _ _ _ _ hδ hδ1 (min_le_left _ _) hCV)
    (fun v hv => ⟨hZm k v hv, (hZY k v).trans (hY v hv).2⟩) ((mass_real (hZf k) _).mpr hk)
    ⟨⟨n, hn, hn1, fun v hv x hx => hpl v hv x (hZY k v hx)⟩, ?_, ?_⟩).trans
    (measure_mono (Set.iUnion₂_mono fun v _ => hZY k v))
  · intro x w ρ hρ hρ1
    by_cases hx : ∃ v ∈ V, x ∈ Z k v
    · obtain ⟨v, hv, hxv⟩ := hx
      rw [hset v hv x hxv]
      have b3 : ({v | v ∈ V ∧ x ∈ Z k v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤
          ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) := by
        refine Nat.cast_le.mpr (Set.ncard_le_ncard (fun z hz => ⟨hz.1, hZY k z hz.2.1, hz.2.2⟩)
          (V.finite_toSet.subset fun z hz => hz.1))
      exact b3.trans (hbr x w ρ hρ hρ1)
    · have e : {v | v ∈ V ∧ x ∈ Z k v ∧ ‖v.2 - w‖ ≤ ρ} = ∅ :=
        Set.eq_empty_of_forall_notMem fun z hz => hx ⟨z, hz.1, hz.2.1⟩
      rw [e, Set.ncard_empty, Nat.cast_zero]
      have h1 : 0 < δ ^ (-α) := Real.rpow_pos_of_pos hδ _
      have h2 : 0 ≤ ρ ^ θ := Real.rpow_nonneg (hδ.le.trans hρ) _
      positivity
  · refine ⟨2 ^ k, by positivity, fun v hv x hx => ?_⟩
    rw [hset v hv x hx]
    have e1 : {w | w ∈ V ∧ x ∈ Y w} = ↑(Classical.choose pat_ex V Y x) := by
      ext z; simp [mem_pat]
    rw [e1, Set.ncard_coe_finset]
    have h0 := (hZeq v hv x hx).2
    have hne : (Classical.choose pat_ex V Y x).card ≠ 0 :=
      Finset.card_ne_zero_of_mem (mem_pat.mpr ⟨hv, hZY k v hx⟩)
    have l1 := Nat.pow_log_le_self 2 hne
    have l2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (Classical.choose pat_ex V Y x).card
    rw [h0] at l1 l2
    refine ⟨by exact_mod_cast l1, ?_⟩
    have l3 : ((Classical.choose pat_ex V Y x).card : ℝ) < 2 ^ (k + 1) := by exact_mod_cast l2
    rw [pow_succ] at l3
    linarith


set_option maxHeartbeats 1000000 in
open Classical in
/-- The broad case without a plane condition: the transversal points are handled by the trilinear estimate. -/
theorem broad_of (C : ℝ → ℝ → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop)
    (hC2 : ∀ ζ ζ' δ V, 0 < δ → δ ≤ 1 → ζ ≤ ζ' → C ζ δ V → C ζ' δ V)
    (hC3 : ∀ ζ δ V, 0 < δ → δ ≤ 1 → C ζ δ V → δ ^ 2 * (V.card : ℝ) ≤ 10 ^ 4 * δ ^ (-ζ))
    (hC4 : ∀ ζ δ V, C ζ δ V → ∃ u : (EuclideanSpace ℝ (Fin 3)), ‖u‖ = 1 ∧ ∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3)
    (h1 : ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : (EuclideanSpace ℝ (Fin 3))) (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))), ‖u‖ = 1 →
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ Metric.closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 3) →
      ∫⁻ x : (EuclideanSpace ℝ (Fin 3)), ENNReal.ofReal (Real.sqrt
        ({p : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) × ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) × ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) |
          (p.1 ∈ V ∧ x ∈ Metric.thickening δ (affineSegment ℝ p.1.1 (p.1.1 + p.1.2))) ∧
          (p.2.1 ∈ V ∧ x ∈ Metric.thickening δ (affineSegment ℝ p.2.1.1 (p.2.1.1 + p.2.1.2))) ∧
          (p.2.2 ∈ V ∧ x ∈ Metric.thickening δ (affineSegment ℝ p.2.2.1 (p.2.2.1 + p.2.2.2))) ∧
          δ ^ κ ≤ |(p.1.2 1 * p.2.1.2 2 - p.1.2 2 * p.2.1.2 1) * p.2.2.2 0
            + (p.1.2 2 * p.2.1.2 0 - p.1.2 0 * p.2.1.2 2) * p.2.2.2 1
            + (p.1.2 0 * p.2.1.2 1 - p.1.2 1 * p.2.1.2 0) * p.2.2.2 2|}.ncard : ℝ)) ≤
        ENNReal.ofReal (δ ^ (-ε) * Real.sqrt ((δ ^ 2 * (V.card : ℝ)) ^ 3))
)
    (ε θ α : ℝ) (hε : 0 < ε) (hα : 0 < α)
    (hh : ∀ κ : ℝ, 0 < κ → (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      Measurable n → (∀ x, ‖n x‖ = 1) → (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ κ) → (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤
          δ ^ (-(α + α)) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v))) :
    (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤
          δ ^ (-α) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) := by
  obtain ⟨κ, hκ, d₁, hd₁, G1⟩ := h1 (ε / 8) (by linarith)
  obtain ⟨ζ, hζ, η₂, hη₂, d₂, hd₂, G2⟩ := hh (κ / 2) (by linarith)
  obtain ⟨d₅, hd₅, G5⟩ := small_pow (c := ε / 4) (K := 2560000) (by linarith) (by norm_num)
  obtain ⟨d₆, hd₆, G6⟩ := small_pow (c := η₂ / 2) (K := 8) (by linarith) (by norm_num)
  obtain ⟨d₇, hd₇, G7⟩ := small_pow (c := α) (K := 4) hα (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (η₂ / 2) (ε / 16) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]; exact lt_min (by linarith) (by linarith)
  have hηa : η ≤ η₂ / 2 := by rw [hη]; exact min_le_left _ _
  have hηc : η ≤ ε / 16 := by rw [hη]; exact min_le_right _ _
  clear hη
  refine ⟨min ζ (ε / 16), lt_min hζ (by linarith), η, hη0, min (min d₁ d₂) (min (min 1 d₇) (min d₅ d₆)),
    lt_min (lt_min hd₁ hd₂) (lt_min (lt_min one_pos hd₇) (lt_min hd₅ hd₆)), ?_⟩
  intro δ hδ hlt V Y hCV hY hM hbr
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hl1, hl2⟩, ⟨hl3, hl7⟩, hl5, hl6⟩ := hlt
  have hδ1 : δ ≤ 1 := hl3.le
  obtain ⟨u, hu, hV⟩ := hC4 _ _ _ hCV
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · simp
  have hN : (0 : ℝ) < V.card := by exact_mod_cast hVne.card_pos
  obtain ⟨hf, hUf⟩ := fin_facts hδ hδ1 (fun v hv => (hV v hv).1) hY
  have hm : ∀ v ∈ V, MeasurableSet (Y v) := fun v hv => (hY v hv).1
  have hE : 0 < δ ^ η := Real.rpow_pos_of_pos hδ _
  rw [mass_real hf, mass_pat V Y hm hf] at hM
  set S0 : Finset (Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) := V.powerset.filter fun P => P.Nonempty with hS0d
  have hS0 : ∀ P ∈ S0, P.Nonempty := fun P hP => (Finset.mem_filter.mp hP).2
  have hS0V : ∀ P ∈ S0, P ⊆ V := fun P hP =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
  let m : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ℝ := fun P => volume.real {x | Classical.choose pat_ex V Y x = P}
  have hm0 : ∀ P, 0 ≤ m P := fun P => measureReal_nonneg
  have hmass : δ ^ η * (δ ^ 2 * V.card) ≤ ∑ P ∈ S0, m P * P.card :=
    le_trans (le_of_eq (by ring)) hM
  have hMpos : 0 < ∑ P ∈ S0, m P * P.card := lt_of_lt_of_le (by positivity) hmass
  have hssq : (δ ^ (κ / 2)) ^ 2 = δ ^ κ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    congr 1
    push_cast
    ring
  let T : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop := fun P => (P.card : ℝ) ^ 3 / 2 ≤
    ((P ×ˢ P ×ˢ P).filter fun p => δ ^ κ ≤ |((p.1.2 1 * p.2.1.2 2 - p.1.2 2 * p.2.1.2 1) * p.2.2.2 0
            + (p.1.2 2 * p.2.1.2 0 - p.1.2 0 * p.2.1.2 2) * p.2.2.2 1
            + (p.1.2 0 * p.2.1.2 1 - p.1.2 1 * p.2.1.2 0) * p.2.2.2 2)|).card
  have hsplit : ∑ P ∈ S0.filter T, m P * P.card + ∑ P ∈ S0.filter (fun P => ¬ T P), m P * P.card =
      ∑ P ∈ S0, m P * P.card := Finset.sum_filter_add_sum_filter_not _ _ _
  by_cases hA : (∑ P ∈ S0, m P * P.card) / 2 ≤ ∑ P ∈ S0.filter T, m P * P.card
  · -- transversal case
    have hSA : ∀ P ∈ S0.filter T, P.Nonempty := fun P hP => hS0 P (Finset.mem_filter.mp hP).1
    have hB0 : 0 < δ ^ (-(ε / 8)) * √((δ ^ 2 * (V.card : ℝ)) ^ 3) := by positivity
    have k1 := tri_sum V (fun v => thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) Y hm hf
      (fun v hv => (hY v hv).2) (S0.filter T) hSA hB0.le
      (fun P hP => (Finset.mem_filter.mp hP).2) (G1 δ hδ hl1 u V hu hV)
    have k2 : ∑ P ∈ S0.filter T, m P ≤ volume.real (⋃ v ∈ V, Y v) := by
      rw [← fam_vol Y V hm hf _ hSA]
      refine measureReal_mono (fun x hx => ?_) hUf
      obtain ⟨v, hv⟩ := hSA _ hx
      exact Set.mem_iUnion₂.mpr ⟨v, (mem_pat.mp hv).1, (mem_pat.mp hv).2⟩
    have k3 := interp (S0.filter T) m (fun P => (P.card : ℝ)) (fun P _ => hm0 P)
      (fun P _ => Nat.cast_nonneg _) hMpos hB0 hA k2 k1
    have hq1 := hC3 _ _ _ hδ hδ1 hCV
    have k4 := fin_arithA hδ hδ1 hε hηc (min_le_right ζ _) (by positivity) hq1 hmass (G5 δ hδ hl5) k3
    refine (ENNReal.ofReal_le_iff_le_toReal hUf).mpr (le_trans (le_of_eq ?_) k4)
    ring
  · -- plany case
    push Not at hA
    have hs0 : 0 < δ ^ (κ / 2) := Real.rpow_pos_of_pos hδ _
    have hex : ∀ P : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), ∃ n : (EuclideanSpace ℝ (Fin 3)), ‖n‖ = 1 ∧ (P ∈ S0 → ¬ T P →
        (P.card : ℝ) ≤ 4 * ((P.filter fun v => |inner ℝ v.2 n| ≤ δ ^ (κ / 2)).card : ℝ)) := by
      intro P
      by_cases hP : P ∈ S0 ∧ ¬ T P
      · obtain ⟨hP0, hPT⟩ := hP
        obtain ⟨n, hn, hn2⟩ := plane_exists P (fun v hv => (hV v (hS0V P hP0 hv)).1) (hS0 P hP0) hs0
          (by rw [hssq]; exact not_le.mp hPT)
        exact ⟨n, hn, fun _ _ => hn2⟩
      · exact ⟨u, hu, fun h h' => absurd ⟨h, h'⟩ hP⟩
    choose g hg1 hg2 using hex
    obtain ⟨Z, hZY, hZm, hZi, hZs⟩ := cut V Y hm hf fun v P => ¬ T P ∧ |inner ℝ v.2 (g P)| ≤ δ ^ (κ / 2)
    have hZf : ∀ v ∈ V, volume (Z v) ≠ ⊤ := fun v hv => measure_ne_top_of_subset (hZY v) (hf v hv)
    have hfl : ∀ P, ¬ T P → (P.filter fun v => ¬ T P ∧ |inner ℝ v.2 (g P)| ≤ δ ^ (κ / 2)) =
        P.filter fun v => |inner ℝ v.2 (g P)| ≤ δ ^ (κ / 2) := by
      intro P hP
      simp only [hP, not_false_eq_true, true_and]
    have hZmass : (∑ P ∈ S0, m P * P.card) / 8 ≤ ∑ v ∈ V, volume.real (Z v) := by
      have hZs' : ∑ v ∈ V, volume.real (Z v) = ∑ P ∈ S0,
          m P * ((P.filter fun v => ¬ T P ∧ |inner ℝ v.2 (g P)| ≤ δ ^ (κ / 2)).card : ℝ) := by
        convert hZs
      rw [hZs']
      have k1 : ∑ P ∈ S0.filter (fun P => ¬ T P), m P * P.card ≤ ∑ P ∈ S0.filter (fun P => ¬ T P),
          4 * (m P * ((P.filter fun v => ¬ T P ∧ |inner ℝ v.2 (g P)| ≤ δ ^ (κ / 2)).card : ℝ)) := by
        refine Finset.sum_le_sum fun P hP => ?_
        obtain ⟨hP0, hPT⟩ := Finset.mem_filter.mp hP
        rw [hfl P hPT]
        have := mul_le_mul_of_nonneg_left (hg2 P hP0 hPT) (hm0 P)
        linarith
      have k2 : ∑ P ∈ S0.filter (fun P => ¬ T P),
          4 * (m P * ((P.filter fun v => ¬ T P ∧ |inner ℝ v.2 (g P)| ≤ δ ^ (κ / 2)).card : ℝ)) ≤
          ∑ P ∈ S0,
          4 * (m P * ((P.filter fun v => ¬ T P ∧ |inner ℝ v.2 (g P)| ≤ δ ^ (κ / 2)).card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
          mul_nonneg (by norm_num) (mul_nonneg (hm0 P) (Nat.cast_nonneg _))
      have k3 := (k1.trans k2).trans_eq (Finset.mul_sum _ _ _).symm
      have k4 : (∑ P ∈ S0, m P * P.card) / 2 < ∑ P ∈ S0.filter (fun P => ¬ T P), m P * P.card := by
        linarith
      linarith
    have hη2 : δ ^ η₂ * 8 ≤ δ ^ η := by
      have e : δ ^ η₂ = δ ^ (η₂ / 2) * δ ^ (η₂ / 2) := by rw [← Real.rpow_add hδ, add_halves]
      have l : δ ^ (η₂ / 2) ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hηa
      have p : 0 < δ ^ (η₂ / 2) := Real.rpow_pos_of_pos hδ _
      have q := G6 δ hδ hl6
      rw [e]
      nlinarith
    have key := G2 δ hδ hl2 V Z (fun x => g (Classical.choose pat_ex V Y x)) (hC2 _ _ _ _ hδ hδ1 (min_le_left _ _) hCV)
      (fun v hv => ⟨hZm v hv, (hZY v).trans (hY v hv).2⟩)
      ((mass_real hZf _).mpr (by
        refine le_trans ?_ hZmass
        have : 0 ≤ (V.card : ℝ) * δ ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_right hη2 this
        linarith))
      (fun s _ => meas_pat Y V hm fun P => g P ∈ s) (fun x => hg1 _)
      (fun v hv x hx => ((hZi v hv x).mp hx).2.2)
      (by
        intro x w ρ hρ hρ1
        have hr0 : 0 ≤ ρ ^ θ := Real.rpow_nonneg (hδ.le.trans hρ) _
        have hd0 : 0 < δ ^ (-α) := Real.rpow_pos_of_pos hδ _
        by_cases hx : ∃ v ∈ V, x ∈ Z v
        · obtain ⟨v, hv, hxv⟩ := hx
          obtain ⟨hxY, hxT, _⟩ := (hZi v hv x).mp hxv
          have hP0 : Classical.choose pat_ex V Y x ∈ S0 := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr fun w hw => (mem_pat.mp hw).1, ⟨v, mem_pat.mpr ⟨hv, hxY⟩⟩⟩
          have b1 := hbr x w ρ hρ hρ1
          have b2 := hg2 _ hP0 hxT
          have e1 : {v | v ∈ V ∧ x ∈ Y v} = ↑(Classical.choose pat_ex V Y x) := by
            ext z; simp [mem_pat]
          have e2 : {v | v ∈ V ∧ x ∈ Z v} =
              ↑((Classical.choose pat_ex V Y x).filter fun v => |inner ℝ v.2 (g (Classical.choose pat_ex V Y x))| ≤ δ ^ (κ / 2)) := by
            ext z
            simp only [Set.mem_ofPred_eq, Finset.coe_filter, mem_pat]
            constructor
            · rintro ⟨h1, h2⟩
              have := (hZi z h1 x).mp h2
              exact ⟨⟨h1, this.1⟩, this.2.2⟩
            · rintro ⟨⟨h1, h2⟩, h3⟩
              exact ⟨h1, (hZi z h1 x).mpr ⟨h2, hxT, h3⟩⟩
          rw [e1, Set.ncard_coe_finset] at b1
          rw [e2, Set.ncard_coe_finset]
          have b3 : ({v | v ∈ V ∧ x ∈ Z v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤
              ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) := by
            refine Nat.cast_le.mpr (Set.ncard_le_ncard (fun z hz => ⟨hz.1, hZY z hz.2.1, hz.2.2⟩)
              (V.finite_toSet.subset fun z hz => hz.1))
          have b4 : δ ^ (-α) * 4 ≤ δ ^ (-(α + α)) := by
            have e : δ ^ (-(α + α)) = δ ^ (-α) * δ ^ (-α) := by
              rw [← Real.rpow_add hδ]; congr 1; ring
            have q := G7 δ hδ hl7
            have q1 : 4 ≤ δ ^ (-α) := by
              rw [Real.rpow_neg hδ.le, le_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos hδ _)]
              linarith
            rw [e]
            gcongr
          refine b3.trans (b1.trans ?_)
          generalize (((Classical.choose pat_ex V Y x).filter fun v => |inner ℝ v.2 (g (Classical.choose pat_ex V Y x))| ≤ δ ^ (κ / 2)).card : ℝ) = K
            at b2 ⊢
          have hK : 0 ≤ K := by
            have : (0 : ℝ) ≤ ((Classical.choose pat_ex V Y x).card : ℝ) := Nat.cast_nonneg _
            linarith
          calc _ ≤ δ ^ (-α) * ρ ^ θ * (4 * K) := mul_le_mul_of_nonneg_left b2 (by positivity)
            _ = (δ ^ (-α) * 4) * ρ ^ θ * K := by ring
            _ ≤ _ := by gcongr
        · have e : {v | v ∈ V ∧ x ∈ Z v ∧ ‖v.2 - w‖ ≤ ρ} = ∅ :=
            Set.eq_empty_of_forall_notMem fun z hz => hx ⟨z, hz.1, hz.2.1⟩
          rw [e, Set.ncard_empty, Nat.cast_zero]
          have : 0 < δ ^ (-(α + α)) := Real.rpow_pos_of_pos hδ _
          positivity)
    exact key.trans (measure_mono (Set.iUnion₂_mono fun v _ => hZY v))


set_option maxHeartbeats 1000000 in
open Classical in
/-- One step below a critical exponent: narrow points use the narrow step, broad points the core. -/
theorem step (C : ℝ → ℝ → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop)
    (hC2 : ∀ ζ ζ' δ V, 0 < δ → δ ≤ 1 → ζ ≤ ζ' → C ζ δ V → C ζ' δ V)
    (hC3 : ∀ ζ δ V, 0 < δ → δ ≤ 1 → C ζ δ V → δ ^ 2 * (V.card : ℝ) ≤ 10 ^ 4 * δ ^ (-ζ))
    (hC4 : ∀ ζ δ V, C ζ δ V → ∃ u : (EuclideanSpace ℝ (Fin 3)), ‖u‖ = 1 ∧ ∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3)
    (h1 : ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : (EuclideanSpace ℝ (Fin 3))) (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))), ‖u‖ = 1 →
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ Metric.closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 3) →
      ∫⁻ x : (EuclideanSpace ℝ (Fin 3)), ENNReal.ofReal (Real.sqrt
        ({p : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) × ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) × ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) |
          (p.1 ∈ V ∧ x ∈ Metric.thickening δ (affineSegment ℝ p.1.1 (p.1.1 + p.1.2))) ∧
          (p.2.1 ∈ V ∧ x ∈ Metric.thickening δ (affineSegment ℝ p.2.1.1 (p.2.1.1 + p.2.1.2))) ∧
          (p.2.2 ∈ V ∧ x ∈ Metric.thickening δ (affineSegment ℝ p.2.2.1 (p.2.2.1 + p.2.2.2))) ∧
          δ ^ κ ≤ |(p.1.2 1 * p.2.1.2 2 - p.1.2 2 * p.2.1.2 1) * p.2.2.2 0
            + (p.1.2 2 * p.2.1.2 0 - p.1.2 0 * p.2.1.2 2) * p.2.2.2 1
            + (p.1.2 0 * p.2.1.2 1 - p.1.2 1 * p.2.1.2 0) * p.2.2.2 2|}.ncard : ℝ)) ≤
        ENNReal.ofReal (δ ^ (-ε) * Real.sqrt ((δ ^ 2 * (V.card : ℝ)) ^ 3))
)
    (h2 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ ε' : ℝ, ε < ε' → (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      True → ENNReal.ofReal (δ ^ ε' * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v))) →
      ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < ε ∧ ∀ κ : ℝ, 0 < κ → ∀ θ : ℝ, 0 < θ →
        (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ((∃ n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ δ ^ κ)) ∧ (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ ρ}.ncard : ℝ) ≤
          δ ^ (-(σ * θ)) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) ∧ (∃ μ : ℝ, 0 < μ ∧ ∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧
        ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ)) → ENNReal.ofReal (δ ^ ε₁ * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)))
    (h3 : ∀ ε : ℝ, 0 < ε → (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      True → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) → ∀ σ : ℝ, 0 < σ → σ < 1 → ∀ ε₁ : ℝ, (1 - σ) * ε < ε₁ →
      (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      (∀ x : (EuclideanSpace ℝ (Fin 3)), ∀ v ∈ V, ∀ w ∈ V, x ∈ Y v → x ∈ Y w → ‖v.2 - w.2‖ ≤ 2 * δ ^ σ) → ENNReal.ofReal (δ ^ ε₁ * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)))
    (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hall : ∀ ε' : ℝ, ε < ε' → (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ENNReal.ofReal (δ ^ ε' * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v))) :
    ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < ε ∧ (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), C ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ENNReal.ofReal (δ ^ ε'' * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) := by
  obtain ⟨σ, hσ, hσ1, ε₁, hε₁, hε₁ε, h2'⟩ := h2 ε hε hε2 (fun ε' hε' => by
    obtain ⟨ζ, hζ, η, hη, d, hd, G⟩ := hall ε' hε'
    exact ⟨ζ, hζ, η, hη, d, hd, fun δ hδ hlt V Y e1 e2 e3 _ =>
      G δ hδ hlt V Y e1 e2 e3⟩)
  have hεp : ε < ε * (1 + σ / 8) := by nlinarith
  obtain ⟨ζ₃, hζ₃, η₃, hη₃, d₃, hd₃, G3⟩ := h3 (ε * (1 + σ / 8)) (by positivity) (by
    obtain ⟨ζ, hζ, η, hη, d, hd, G⟩ := hall _ hεp
    exact ⟨ζ, hζ, η, hη, d, hd, fun δ hδ hlt V Y e1 e2 e3 _ =>
      G δ hδ hlt V Y e1 e2 e3⟩) (σ / 2) (by linarith) (by linarith)
    ((1 - σ / 4) * ε) (by
      have : 0 < σ * ε := by positivity
      have : 0 < σ * σ * ε := by positivity
      nlinarith)
  have hα0 : 0 < σ / 2 * (η₃ / 4) := by positivity
  obtain ⟨ζ₄, hζ₄, η₄, hη₄, d₄, hd₄, G4⟩ := broad_of C hC2 hC3 hC4 h1 ε₁ (η₃ / 4) (σ / 2 * (η₃ / 4)) hε₁ hα0
    (fun κ hκ => by
      have e : σ / 2 * (η₃ / 4) + σ / 2 * (η₃ / 4) = σ * (η₃ / 4) := by ring
      rw [e]
      exact regular C hC2 hC3 hC4 ε₁ κ (η₃ / 4) (σ * (η₃ / 4)) (h2' κ hκ (η₃ / 4) (by linarith)))
  refine ⟨max ε₁ ((1 - σ / 4) * ε), lt_max_of_lt_left hε₁, max_lt hε₁ε (by nlinarith [mul_pos hσ hε]), ?_⟩
  obtain ⟨d₅, hd₅, G5⟩ := small_pow (c := η₄ / 2) (K := 2) (by linarith) (by norm_num)
  obtain ⟨d₆, hd₆, G6⟩ := small_pow (c := η₃ / 4) (K := 2) (by linarith) (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (η₃ / 4) (η₄ / 2) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]; exact lt_min (by linarith) (by linarith)
  have hηa : η ≤ η₃ / 4 := by rw [hη]; exact min_le_left _ _
  have hηb : η ≤ η₄ / 2 := by rw [hη]; exact min_le_right _ _
  clear hη
  refine ⟨min ζ₃ ζ₄, lt_min hζ₃ hζ₄, η, hη0, min (min d₃ d₄) (min 1 (min d₅ d₆)),
    lt_min (lt_min hd₃ hd₄) (lt_min one_pos (lt_min hd₅ hd₆)), ?_⟩
  intro δ hδ hlt V Y hCV hY hM
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hl3, hl4⟩, hl1, hl5, hl6⟩ := hlt
  have hδ1 : δ ≤ 1 := hl1.le
  obtain ⟨u, hu, hV⟩ := hC4 _ _ _ hCV
  obtain ⟨hf, hUf⟩ := fin_facts hδ hδ1 (fun v hv => (hV v hv).1) hY
  have hm : ∀ v ∈ V, MeasurableSet (Y v) := fun v hv => (hY v hv).1
  have hN : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
  rw [mass_real hf, mass_pat V Y hm hf] at hM
  set S0 : Finset (Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) := V.powerset.filter fun P => P.Nonempty with hS0d
  let m : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ℝ := fun P => volume.real {x | Classical.choose pat_ex V Y x = P}
  have hm0 : ∀ P, 0 ≤ m P := fun P => measureReal_nonneg
  let B : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Prop := fun P => ∀ (w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
    ((P.filter fun v => ‖v.2 - w‖ ≤ ρ).card : ℝ) ≤ δ ^ (-(σ / 2 * (η₃ / 4))) * ρ ^ (η₃ / 4) * (P.card : ℝ)
  have hex : ∀ P : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), ∃ (w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), ¬ B P → δ ≤ ρ ∧ ρ ≤ 1 ∧
      δ ^ (-(σ / 2 * (η₃ / 4))) * ρ ^ (η₃ / 4) * (P.card : ℝ) < ((P.filter fun v => ‖v.2 - w‖ ≤ ρ).card : ℝ) := by
    intro P
    by_cases hP : B P
    · exact ⟨0, 0, fun h => absurd hP h⟩
    · have hP' := hP
      simp only [B] at hP'
      push Not at hP'
      obtain ⟨w, ρ, h1, h2, h3⟩ := hP'
      exact ⟨w, ρ, fun _ => ⟨h1, h2, h3⟩⟩
  choose q r hqr using hex
  have hr12 : ∀ P, ¬ B P → r P ≤ δ ^ (σ / 2) := by
    intro P hP
    obtain ⟨g1, g2, g3⟩ := hqr P hP
    have g4 : ((P.filter fun v => ‖v.2 - q P‖ ≤ r P).card : ℝ) ≤ P.card := by
      exact_mod_cast Finset.card_filter_le _ _
    have hP0 : (0 : ℝ) < P.card := by
      rcases (Nat.cast_nonneg (α := ℝ) P.card).eq_or_lt with h | h
      · rw [← h] at g3 g4
        linarith
      · exact h
    have g5 : δ ^ (-(σ / 2 * (η₃ / 4))) * r P ^ (η₃ / 4) < 1 := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.mp hcon) hP0.le
      linarith
    rw [Real.rpow_neg hδ.le, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos hδ _), mul_one] at g5
    have g6 : δ ^ (σ / 2 * (η₃ / 4)) = (δ ^ (σ / 2)) ^ (η₃ / 4) := by
      rw [← Real.rpow_mul hδ.le]
    rw [g6] at g5
    exact ((Real.rpow_lt_rpow_iff (hδ.le.trans g1) (Real.rpow_nonneg hδ.le _)
      (by linarith)).mp g5).le
  have hshare : ∀ P, ¬ B P → δ ^ (η₃ / 4) * (P.card : ℝ) ≤
      ((P.filter fun v => ‖v.2 - q P‖ ≤ r P).card : ℝ) := by
    intro P hP
    obtain ⟨g1, g2, g3⟩ := hqr P hP
    refine le_trans ?_ g3.le
    have k1 : δ ^ (η₃ / 4) ≤ r P ^ (η₃ / 4) := Real.rpow_le_rpow hδ.le g1 (by linarith)
    have k2 : 1 ≤ δ ^ (-(σ / 2 * (η₃ / 4))) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
    have k3 : δ ^ (η₃ / 4) ≤ δ ^ (-(σ / 2 * (η₃ / 4))) * r P ^ (η₃ / 4) := by
      have : 0 ≤ r P ^ (η₃ / 4) := Real.rpow_nonneg (hδ.le.trans g1) _
      nlinarith
    exact mul_le_mul_of_nonneg_right k3 (Nat.cast_nonneg _)
  obtain ⟨Z, hZY, hZm, hZi, hZs⟩ := cut V Y hm hf fun _ P => B P
  obtain ⟨X, hXY, hXm, hXi, hXs⟩ := cut V Y hm hf fun v P => ¬ B P ∧ ‖v.2 - q P‖ ≤ r P
  have hZf : ∀ v ∈ V, volume (Z v) ≠ ⊤ := fun v hv => measure_ne_top_of_subset (hZY v) (hf v hv)
  have hXf : ∀ v ∈ V, volume (X v) ≠ ⊤ := fun v hv => measure_ne_top_of_subset (hXY v) (hf v hv)
  have hD : 0 < δ ^ (η₃ / 4) := Real.rpow_pos_of_pos hδ _
  have hD1 : δ ^ (η₃ / 4) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by linarith)
  have hsum : δ ^ (η₃ / 4) * ∑ P ∈ S0, m P * P.card ≤
      δ ^ (η₃ / 4) * ∑ v ∈ V, volume.real (Z v) + ∑ v ∈ V, volume.real (X v) := by
    have hZs' : ∑ v ∈ V, volume.real (Z v) = ∑ P ∈ S0,
        m P * ((P.filter fun _ => B P).card : ℝ) := by
      convert hZs
    have hXs' : ∑ v ∈ V, volume.real (X v) = ∑ P ∈ S0,
        m P * ((P.filter fun v => ¬ B P ∧ ‖v.2 - q P‖ ≤ r P).card : ℝ) := by
      convert hXs
    rw [hZs', hXs', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun P _ => ?_
    by_cases hP : B P
    · have e1 : (P.filter fun _ => B P) = P := Finset.filter_true_of_mem fun _ _ => hP
      rw [e1]
      have : 0 ≤ m P * ((P.filter fun v => ¬ B P ∧ ‖v.2 - q P‖ ≤ r P).card : ℝ) :=
        mul_nonneg (hm0 P) (Nat.cast_nonneg _)
      exact le_add_of_nonneg_right this
    · have e2 : (P.filter fun v => ¬ B P ∧ ‖v.2 - q P‖ ≤ r P) = P.filter fun v => ‖v.2 - q P‖ ≤ r P := by
        simp only [hP, not_false_eq_true, true_and]
      rw [e2]
      have k1 := mul_le_mul_of_nonneg_left (hshare P hP) (hm0 P)
      have k2 : 0 ≤ δ ^ (η₃ / 4) * (m P * ((P.filter fun _ => B P).card : ℝ)) :=
        mul_nonneg hD.le (mul_nonneg (hm0 P) (Nat.cast_nonneg _))
      refine le_trans (le_of_eq ?_) (k1.trans (le_add_of_nonneg_left k2))
      ring
  have hNd : 0 ≤ (V.card : ℝ) * δ ^ 2 := by positivity
  by_cases hA : (∑ P ∈ S0, m P * P.card) / 2 ≤ ∑ v ∈ V, volume.real (Z v)
  · -- broad points carry half of the mass
    have k : δ ^ η₄ * 2 ≤ δ ^ η := by
      have e : δ ^ η₄ = δ ^ (η₄ / 2) * δ ^ (η₄ / 2) := by rw [← Real.rpow_add hδ, add_halves]
      have l : δ ^ (η₄ / 2) ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hηb
      have p : 0 < δ ^ (η₄ / 2) := Real.rpow_pos_of_pos hδ _
      have q := G5 δ hδ hl5
      rw [e]
      nlinarith
    have key := G4 δ hδ hl4 V Z (hC2 _ _ _ _ hδ hδ1 (min_le_right _ _) hCV)
      (fun v hv => ⟨hZm v hv, (hZY v).trans (hY v hv).2⟩)
      ((mass_real hZf _).mpr (by
        refine le_trans ?_ hA
        have := mul_le_mul_of_nonneg_right k hNd
        have hM' : δ ^ η * (V.card : ℝ) * δ ^ 2 ≤ ∑ P ∈ S0, m P * P.card := hM
        linarith))
      (by
        intro x w ρ hρ hρ1
        by_cases hx : ∃ v ∈ V, x ∈ Z v
        · obtain ⟨v, hv, hxv⟩ := hx
          obtain ⟨hxY, hxB⟩ := (hZi v hv x).mp hxv
          have e2 : {v | v ∈ V ∧ x ∈ Z v} = ↑(Classical.choose pat_ex V Y x) := by
            ext z
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_pat]
            exact ⟨fun h => ⟨h.1, hZY z h.2⟩, fun h => ⟨h.1, (hZi z h.1 x).mpr ⟨h.2, hxB⟩⟩⟩
          have e3 : {v | v ∈ V ∧ x ∈ Z v ∧ ‖v.2 - w‖ ≤ ρ} =
              ↑((Classical.choose pat_ex V Y x).filter fun v => ‖v.2 - w‖ ≤ ρ) := by
            ext z
            simp only [Set.mem_ofPred_eq, Finset.coe_filter, mem_pat]
            exact ⟨fun h => ⟨⟨h.1, hZY z h.2.1⟩, h.2.2⟩,
              fun h => ⟨h.1.1, (hZi z h.1.1 x).mpr ⟨h.1.2, hxB⟩, h.2⟩⟩
          rw [e2, e3, Set.ncard_coe_finset, Set.ncard_coe_finset]
          exact hxB w ρ hρ hρ1
        · have e : {v | v ∈ V ∧ x ∈ Z v ∧ ‖v.2 - w‖ ≤ ρ} = ∅ :=
            Set.eq_empty_of_forall_notMem fun z hz => hx ⟨z, hz.1, hz.2.1⟩
          rw [e, Set.ncard_empty, Nat.cast_zero]
          have h1 : 0 < δ ^ (-(σ / 2 * (η₃ / 4))) := Real.rpow_pos_of_pos hδ _
          have h2 : 0 ≤ ρ ^ (η₃ / 4) := Real.rpow_nonneg (hδ.le.trans hρ) _
          positivity)
    exact bnd_mono hδ hδ1 (le_max_left _ _) hN
      (key.trans (measure_mono (Set.iUnion₂_mono fun v _ => hZY v)))
  · -- narrow points carry half of the mass
    push Not at hA
    have k : δ ^ η₃ * 2 ≤ δ ^ (η₃ / 4) * δ ^ η := by
      have e : δ ^ η₃ ≤ δ ^ (η₃ / 4) * δ ^ η * δ ^ (η₃ / 4) := by
        rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
        exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      have p : 0 < δ ^ (η₃ / 4) * δ ^ η := mul_pos hD (Real.rpow_pos_of_pos hδ _)
      have q := G6 δ hδ hl6
      nlinarith
    have key := G3 δ hδ hl3 V X (hC2 _ _ _ _ hδ hδ1 (min_le_left _ _) hCV)
      (fun v hv => ⟨hXm v hv, (hXY v).trans (hY v hv).2⟩)
      ((mass_real hXf _).mpr (by
        have := mul_le_mul_of_nonneg_right k hNd
        have hM' : δ ^ η * (V.card : ℝ) * δ ^ 2 ≤ ∑ P ∈ S0, m P * P.card := hM
        have k5 := mul_le_mul_of_nonneg_left hM' hD.le
        have k6 := mul_le_mul_of_nonneg_left hA.le hD.le
        linarith))
      (by
        intro x v hv w hw hxv hxw
        obtain ⟨_, hB, h5⟩ := (hXi v hv x).mp hxv
        obtain ⟨_, _, h6⟩ := (hXi w hw x).mp hxw
        have h7 := hr12 _ hB
        have h8 := norm_sub_le_norm_sub_add_norm_sub v.2 (q (Classical.choose pat_ex V Y x)) w.2
        rw [norm_sub_rev (q (Classical.choose pat_ex V Y x)) w.2] at h8
        linarith)
    exact bnd_mono hδ hδ1 (le_max_right _ _) hN
      (key.trans (measure_mono (Set.iUnion₂_mono fun v _ => hXY v)))

/-- The convex condition, read for a subfamily and a bound of the volume. -/
theorem kt_use {T S : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} {δ M v : ℝ} (hM : 0 ≤ M) (hv : 0 ≤ v)
    (hK : ∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      ENNReal.ofReal (({t | t ∈ T ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) * δ ^ 2)
        ≤ ENNReal.ofReal M * volume K) (hS : S ⊆ T)
    (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))) (h1 : Convex ℝ K) (h2 : ∀ x ∈ K, -x ∈ K)
    (h3 : volume K ≤ ENNReal.ofReal v)
    (h4 : ∀ t ∈ S, ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K) :
    (S.card : ℝ) * δ ^ 2 ≤ M * v := by
  have h5 := (hK p K h1 h2).trans (mul_le_mul_right h3 _)
  rw [← ENNReal.ofReal_mul hM, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  refine le_trans ?_ h5
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun t ht => ⟨hS ht, h4 t ht⟩) (T.finite_toSet.subset fun t ht => ht.1)

theorem ball_symm (R : ℝ) : ∀ x ∈ ball (0 : (EuclideanSpace ℝ (Fin 3))) R, -x ∈ ball (0 : (EuclideanSpace ℝ (Fin 3))) R := by
  intro x hx
  rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]

/-- A thin tube inside a fat tube has nearly the same end points, up to a reversal. -/
theorem near_end {t s : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))} {δ ρ : ℝ} (hδ : 0 < δ) (ht : ‖t.2‖ = 1) (hs : ‖s.2‖ = 1)
    (h : thickening δ (affineSegment ℝ t.1 (t.1 + t.2)) ⊆ thickening ρ (affineSegment ℝ s.1 (s.1 + s.2))) :
    (‖t.1 - s.1‖ ≤ 4 * ρ ∧ ‖t.2 - s.2‖ ≤ 4 * ρ) ∨
      (‖t.1 - (s.1 + s.2)‖ ≤ 4 * ρ ∧ ‖t.2 - -s.2‖ ≤ 4 * ρ) := by
  obtain ⟨a, a0, a1, ha⟩ := mem_tube.mp (h (mem_tube.mpr ⟨0, le_rfl, zero_le_one, by simpa using hδ⟩ :
    t.1 ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2))))
  obtain ⟨b, b0, b1, hb⟩ := mem_tube.mp (h (mem_tube.mpr ⟨1, zero_le_one, le_rfl, by simpa using hδ⟩ :
    t.1 + t.2 ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2))))
  obtain ⟨e, he⟩ : ∃ e, e = t.1 - (s.1 + a • s.2) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = t.1 + t.2 - (s.1 + b • s.2) := ⟨_, rfl⟩
  rw [← he] at ha
  rw [← hf] at hb
  have hfe : ‖f - e‖ ≤ 2 * ρ := (norm_sub_le _ _).trans (by linarith)
  have hm : ∀ c : ℝ, ‖c • s.2‖ = |c| := fun c => by rw [norm_smul, hs, mul_one, Real.norm_eq_abs]
  have h2 : t.2 = (b - a) • s.2 + (f - e) := by rw [he, hf]; module
  have h3 : 1 ≤ |b - a| + 2 * ρ := by
    have := norm_add_le ((b - a) • s.2) (f - e)
    rw [← h2, ht, hm] at this
    linarith
  rcases le_total a b with hab | hab
  · rw [abs_of_nonneg (by linarith)] at h3
    left
    constructor
    · have e1 : t.1 - s.1 = a • s.2 + e := by rw [he]; module
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [hm, abs_of_nonneg a0]
      linarith
    · have e1 : t.2 - s.2 = (b - a - 1) • s.2 + (f - e) := by rw [he, hf]; module
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [hm, abs_of_nonpos (by linarith)]
      linarith
  · rw [abs_of_nonpos (by linarith)] at h3
    right
    constructor
    · have e1 : t.1 - (s.1 + s.2) = (a - 1) • s.2 + e := by rw [he]; module
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [hm, abs_of_nonpos (by linarith)]
      linarith
    · have e1 : t.2 - -s.2 = (b - a + 1) • s.2 + (f - e) := by rw [he, hf]; module
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [hm, abs_of_nonneg (by linarith)]
      linarith

theorem floor_near' {x y : (EuclideanSpace ℝ (Fin 3))} {r d : ℝ} {M : ℕ} (hr : 0 < r) (h : ‖x - y‖ ≤ d)
    (hM : 2 * d / r ≤ M) (i : Fin 3) :
    ⌊x i / (r / 2)⌋ ∈ Finset.Icc (⌊y i / (r / 2)⌋ - M) (⌊y i / (r / 2)⌋ + M) := by
  have h1 : |x i - y i| ≤ d := by
    have := PiLp.norm_apply_le (x - y) i
    rw [PiLp.sub_apply, Real.norm_eq_abs] at this
    exact this.trans h
  have h2 : |x i / (r / 2) - y i / (r / 2)| ≤ M := by
    refine le_trans ?_ hM
    rw [← sub_div, abs_div, abs_of_pos (half_pos hr), div_le_div_iff₀ (half_pos hr) hr]
    nlinarith
  rw [abs_le] at h2
  rw [Finset.mem_Icc]
  constructor
  · rw [Int.le_floor]
    push_cast
    linarith [Int.floor_le (y i / (r / 2))]
  · rw [← Int.lt_add_one_iff, Int.floor_lt]
    push_cast
    linarith [Int.lt_floor_add_one (y i / (r / 2))]

open Classical in
/-- The number of grid cells at one scale, from a cover by fat tubes. -/
theorem cells_bound {δ ζ r ρ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hζ : 0 < ζ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hrρ : r ≤ ρ) (hρ : ρ ≤ δ ^ (-ζ) * r) (V S : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (c : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (hVne : V.Nonempty)
    (hV : ∀ v ∈ V, ‖v.2‖ = 1 ∧ v.1 ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 3)
    (hK : ∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      ENNReal.ofReal (({t | t ∈ S ∧ ∀ x ∈ thickening ρ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) * ρ ^ 2)
        ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K)
    (hc : ∀ t ∈ V, c t ∈ S ∧ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)) ⊆
      thickening ρ (affineSegment ℝ (c t).1 ((c t).1 + (c t).2)))
    (hS : ∀ s ∈ S, ‖s.2‖ = 1 ∧ δ ^ ζ * (V.card : ℝ) ≤ ({t | t ∈ V ∧ c t = s}.ncard : ℝ) * S.card) :
    ((V.image fun v => ((fun i => ⌊v.2 i / (r / 2)⌋, fun i => ⌊v.1 i / (r / 2)⌋) :
      (Fin 3 → ℤ) × (Fin 3 → ℤ))).card : ℝ) * r ^ 2 ≤ 10 ^ 12 * (δ ^ (-ζ)) ^ 10 := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = δ ^ (-ζ) := ⟨_, rfl⟩
  rw [← hq] at hρ hK ⊢
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hρ0 : 0 < ρ := hr.trans_le hrρ
  have hρq : ρ ≤ q := by nlinarith
  have hfull : ∀ s ∈ S, ∃ t ∈ V, c t = s := by
    intro s hs
    by_contra hno
    push Not at hno
    have e : {t | t ∈ V ∧ c t = s} = ∅ := Set.eq_empty_of_forall_notMem fun t ht => hno t ht.1 ht.2
    have h1 := (hS s hs).2
    rw [e, Set.ncard_empty, Nat.cast_zero, zero_mul] at h1
    have h2 : (0 : ℝ) < V.card := by exact_mod_cast hVne.card_pos
    have h3 : 0 < δ ^ ζ := Real.rpow_pos_of_pos hδ _
    have := mul_pos h3 h2
    linarith
  -- few fat tubes
  have hScard : (S.card : ℝ) * r ^ 2 ≤ 3645 * q ^ 4 := by
    have h1 := kt_use (v := 5 * (9 * q) ^ 3) (by linarith) (by positivity) hK subset_rfl 0
      (ball 0 (9 * q)) (convex_ball _ _) (ball_symm _) (vol_ball_le _ (by positivity)) (by
        intro s hs x hx
        obtain ⟨t, ht, rfl⟩ := hfull s hs
        obtain ⟨g1, g2⟩ := hV t ht
        rw [mem_closedBall_zero_iff] at g2
        obtain ⟨a, a0, a1, ha⟩ := mem_tube.mp hx
        have hs1 := (hS _ hs).1
        rw [sub_zero, mem_ball_zero_iff]
        rcases near_end hδ g1 hs1 (hc t ht).2 with ⟨k1, _⟩ | ⟨k1, _⟩
        · have e : x = (x - ((c t).1 + a • (c t).2)) + (t.1 - (t.1 - (c t).1)) + a • (c t).2 := by module
          have n1 := norm_add_le ((x - ((c t).1 + a • (c t).2)) + (t.1 - (t.1 - (c t).1))) (a • (c t).2)
          have n2 := norm_add_le (x - ((c t).1 + a • (c t).2)) (t.1 - (t.1 - (c t).1))
          have n3 := norm_sub_le t.1 (t.1 - (c t).1)
          rw [← e, norm_smul, hs1, Real.norm_of_nonneg a0] at n1
          linarith
        · have e : x = (x - ((c t).1 + a • (c t).2)) + (t.1 - (t.1 - ((c t).1 + (c t).2))) +
              (a - 1) • (c t).2 := by module
          have n1 := norm_add_le ((x - ((c t).1 + a • (c t).2)) + (t.1 - (t.1 - ((c t).1 + (c t).2))))
            ((a - 1) • (c t).2)
          have n2 := norm_add_le (x - ((c t).1 + a • (c t).2)) (t.1 - (t.1 - ((c t).1 + (c t).2)))
          have n3 := norm_sub_le t.1 (t.1 - ((c t).1 + (c t).2))
          rw [← e, norm_smul, hs1, Real.norm_of_nonpos (by linarith)] at n1
          linarith)
    have h2 : (S.card : ℝ) * r ^ 2 ≤ S.card * ρ ^ 2 := by gcongr
    refine h2.trans (h1.trans (le_of_eq ?_))
    ring
  -- few cells for each fat tube
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈8 * q⌉₊ := ⟨_, rfl⟩
  have hM1 : 8 * q ≤ M := by rw [hM]; exact Nat.le_ceil _
  have hM2 : (M : ℝ) < 8 * q + 1 := by rw [hM]; exact Nat.ceil_lt_add_one (by positivity)
  have hM3 : 2 * (4 * ρ) / r ≤ M := by
    refine le_trans ?_ hM1
    rw [div_le_iff₀ hr]
    nlinarith
  let B : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) := fun w =>
    (Fintype.piFinset fun i => Finset.Icc (⌊w.2 i / (r / 2)⌋ - M) (⌊w.2 i / (r / 2)⌋ + M)) ×ˢ
    (Fintype.piFinset fun i => Finset.Icc (⌊w.1 i / (r / 2)⌋ - M) (⌊w.1 i / (r / 2)⌋ + M))
  have hB : ∀ w, (B w).card = (2 * M + 1) ^ 6 := by
    intro w
    have e : ∀ z : ℤ, (Finset.Icc (z - M) (z + M)).card = 2 * M + 1 := by
      intro z
      rw [Int.card_Icc]
      omega
    simp only [B, Finset.card_product, Fintype.card_piFinset, e]
    simp
    ring
  have hsub : (V.image fun v => ((fun i => ⌊v.2 i / (r / 2)⌋, fun i => ⌊v.1 i / (r / 2)⌋) :
      (Fin 3 → ℤ) × (Fin 3 → ℤ))) ⊆ S.biUnion fun s => B s ∪ B (s.1 + s.2, -s.2) := by
    intro k hk
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨c1, c2⟩ := hc t ht
    refine Finset.mem_biUnion.mpr ⟨c t, c1, ?_⟩
    rcases near_end hδ (hV t ht).1 (hS _ c1).1 c2 with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun i => floor_near' hr k2 hM3 i,
          Fintype.mem_piFinset.mpr fun i => floor_near' hr k1 hM3 i⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun i => floor_near' (y := -(c t).2) hr k2 hM3 i,
          Fintype.mem_piFinset.mpr fun i => floor_near' (y := (c t).1 + (c t).2) hr k1 hM3 i⟩)
  have h1 : (V.image fun v => ((fun i => ⌊v.2 i / (r / 2)⌋, fun i => ⌊v.1 i / (r / 2)⌋) :
      (Fin 3 → ℤ) × (Fin 3 → ℤ))).card ≤ S.card * (2 * (2 * M + 1) ^ 6) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun s _ => ?_)
    refine (Finset.card_union_le _ _).trans ?_
    rw [hB, hB]
    omega
  have h2 : ((V.image fun v => ((fun i => ⌊v.2 i / (r / 2)⌋, fun i => ⌊v.1 i / (r / 2)⌋) :
      (Fin 3 → ℤ) × (Fin 3 → ℤ))).card : ℝ) ≤ S.card * (2 * (2 * M + 1) ^ 6) := by exact_mod_cast h1
  have h3 : (2 * (M : ℝ) + 1) ^ 6 ≤ (19 * q) ^ 6 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 6
    linarith
  calc _ ≤ ((S.card : ℝ) * (2 * (2 * M + 1) ^ 6)) * r ^ 2 := by gcongr
    _ = (S.card * r ^ 2) * (2 * (2 * M + 1) ^ 6) := by ring
    _ ≤ (3645 * q ^ 4) * (2 * (19 * q) ^ 6) := by gcongr
    _ = (3645 * 2 * 19 ^ 6) * q ^ 10 := by ring
    _ ≤ _ := by gcongr; norm_num

open Classical in
/-- A sticky family of almost full cardinality contains a tree of cells of almost maximal size, and
the removed part is very small. -/
theorem tree {δ ζ z : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hζ : 0 < ζ) (hz : 40 * ζ ≤ z)
    (hlog : δ ^ (z / 4) * (4 * (Real.logb 2 (1 / δ) + 1)) ≤ 1)
    (hsm : δ ^ (z / 4) * (160 * 10 ^ 12) ≤ 1) (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
    (hV : ∀ v ∈ V, ‖v.2‖ = 1 ∧ v.1 ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 3)
    (hfull : δ ^ ζ ≤ (V.card : ℝ) * δ ^ 2)
    (hSt : ∀ r : ℝ, δ ≤ r → r ≤ 1 → ∃ ρ : ℝ, r ≤ ρ ∧ ρ ≤ δ ^ (-ζ) * r ∧
      ∃ (S : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (c : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))), (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      ENNReal.ofReal (({t | t ∈ S ∧ ∀ x ∈ thickening ρ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) * ρ ^ 2)
        ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
        (∀ t ∈ V, c t ∈ S ∧ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)) ⊆
          thickening ρ (affineSegment ℝ (c t).1 ((c t).1 + (c t).2))) ∧
        ∀ s ∈ S, ‖s.2‖ = 1 ∧ δ ^ ζ * (V.card : ℝ) ≤ ({t | t ∈ V ∧ c t = s}.ncard : ℝ) * S.card) :
    ∃ C ⊆ V, (V.card : ℝ) ≤ C.card + δ ^ ζ * V.card / 160 ∧
      ∃ c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ)),
      (∀ j : ℕ, ∀ v ∈ C, ∀ w ∈ C, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j : ℕ, ∀ v ∈ C, ∀ w ∈ C, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      (∀ j : ℕ, ∀ v ∈ C, δ ^ z * ((1 / 2) ^ j / δ) ^ 2 ≤
        ({w | w ∈ C ∧ c j w = c j v}.ncard : ℝ)) := by
  have hZ : 0 < δ ^ ζ := Real.rpow_pos_of_pos hδ _
  have hVne : V.Nonempty := by
    rcases V.eq_empty_or_nonempty with h | h
    · rw [h, Finset.card_empty, Nat.cast_zero, zero_mul] at hfull
      linarith
    · exact h
  have hinv : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hlog0 : 0 ≤ Real.logb 2 (1 / δ) := Real.logb_nonneg (by norm_num) hinv
  let J : ℕ := ⌊Real.logb 2 (1 / δ)⌋₊
  let S : Finset ℕ := (Finset.range (J + 1)).filter fun j => δ ≤ (1 / 2 : ℝ) ^ j
  have hSmem : ∀ j : ℕ, δ ≤ (1 / 2 : ℝ) ^ j → j ∈ S := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), hj⟩
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast,
      le_div_iff₀ hδ]
    calc (2 : ℝ) ^ j * δ ≤ 2 ^ j * (1 / 2) ^ j := by gcongr
      _ = 1 := by rw [← mul_pow]; norm_num
  have hScard : (S.card : ℝ) ≤ Real.logb 2 (1 / δ) + 1 := by
    have h5 : (S.card : ℝ) ≤ (J : ℝ) + 1 := by
      have := Finset.card_filter_le (Finset.range (J + 1)) fun j => δ ≤ (1 / 2 : ℝ) ^ j
      rw [Finset.card_range] at this
      exact_mod_cast this
    have h6 : (J : ℝ) ≤ Real.logb 2 (1 / δ) := Nat.floor_le hlog0
    linarith
  obtain ⟨c, hcd⟩ : ∃ c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ)), c = fun j v =>
    (fun i => ⌊v.2 i / ((1 / 2 : ℝ) ^ j / 2)⌋, fun i => ⌊v.1 i / ((1 / 2 : ℝ) ^ j / 2)⌋) := ⟨_, rfl⟩
  obtain ⟨C, hCW, hCs, hCc⟩ := peel_cells S (fun j v w => c j w = c j v) c
    (fun j _ x y hxy => hxy.symm)
    (fun j => δ ^ z * ((1 / 2) ^ j / δ) ^ 2) (fun j => by positivity) V
  refine ⟨C, hCW, ?_, c, ?_, ?_, ?_⟩
  · have hN : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
    obtain ⟨p, hp⟩ : ∃ p : ℝ, p = δ ^ (z / 4) := ⟨_, rfl⟩
    rw [← hp] at hlog hsm
    have hp0 : 0 < p := by rw [hp]; exact Real.rpow_pos_of_pos hδ _
    have hterm : ∀ j ∈ S, ((V.image (c j)).card : ℝ) *
        (δ ^ z * ((1 / 2) ^ j / δ) ^ 2) ≤ 10 ^ 12 * (p * p) * (δ ^ ζ * V.card) := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      obtain ⟨ρ, g1, g2, R, k, g3, g4, g5⟩ := hSt ((1 / 2 : ℝ) ^ j) hj' (pow_le_one₀ (by norm_num) (by norm_num))
      have h1 := cells_bound hδ hδ1 hζ (r := (1 / 2 : ℝ) ^ j) (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)) g1 g2 V R k hVne hV g3 g4 g5
      have h4 : 0 < δ ^ z := Real.rpow_pos_of_pos hδ _
      have h3 : δ ^ z * (δ ^ (-ζ)) ^ 10 ≤ p * p * (δ ^ ζ * δ ^ ζ) := by
        rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ, ← Real.rpow_add hδ,
          ← Real.rpow_add hδ, ← Real.rpow_add hδ]
        refine Real.rpow_le_rpow_of_exponent_ge hδ hδ1 ?_
        push_cast
        linarith
      have h6 : δ ^ z * (δ ^ (-ζ)) ^ 10 ≤ p * p * (δ ^ ζ * V.card) * δ ^ 2 := by
        refine h3.trans ?_
        calc _ ≤ p * p * (δ ^ ζ * (V.card * δ ^ 2)) := by gcongr
          _ = _ := by ring
      rw [← mul_assoc, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have h7 : ((V.image (c j)).card : ℝ) * ((1 / 2 : ℝ) ^ j) ^ 2 ≤ 10 ^ 12 * (δ ^ (-ζ)) ^ 10 := by
        rw [hcd]; exact h1
      calc _ = δ ^ z * (((V.image (c j)).card : ℝ) * ((1 / 2 : ℝ) ^ j) ^ 2) := by ring
        _ ≤ δ ^ z * (10 ^ 12 * (δ ^ (-ζ)) ^ 10) := by gcongr
        _ = 10 ^ 12 * (δ ^ z * (δ ^ (-ζ)) ^ 10) := by ring
        _ ≤ 10 ^ 12 * (p * p * (δ ^ ζ * V.card) * δ ^ 2) := by gcongr
        _ = _ := by ring
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hSp : p * S.card ≤ 1 := by
      have : p * S.card ≤ p * (4 * (Real.logb 2 (1 / δ) + 1)) := by
        gcongr
        linarith
      linarith
    have hfin : (S.card : ℝ) * (10 ^ 12 * (p * p) * (δ ^ ζ * V.card)) ≤ δ ^ ζ * V.card / 160 := by
      have e : (S.card : ℝ) * (10 ^ 12 * (p * p) * (δ ^ ζ * V.card)) =
          (p * S.card) * ((p * (160 * 10 ^ 12)) * (δ ^ ζ * V.card / 160)) := by ring
      rw [e]
      have h0 : 0 ≤ δ ^ ζ * V.card / 160 := by positivity
      calc _ ≤ 1 * (1 * (δ ^ ζ * V.card / 160)) := by gcongr
        _ = _ := by ring
    exact hCc.trans (add_le_add_right (hsum.trans hfin) _)
  · intro j v _ w _ h
    simp only [hcd, pow_succ] at h ⊢
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hp : (0 : ℝ) < (1 / 2) ^ j := by positivity
    exact Prod.ext (funext fun i => floor_half hp (congrFun h1 i))
      (funext fun i => floor_half hp (congrFun h2 i))
  · intro j v _ w _ h
    simp only [hcd] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    rw [Prod.norm_def]
    exact max_le (near_of_floor (by positivity) fun i => congrFun h2 i)
      (near_of_floor (by positivity) fun i => congrFun h1 i)
  · intro j v hv
    have e : {w | w ∈ C ∧ c j w = c j v} = ↑(C.filter fun w => c j w = c j v) := by
      ext z; simp
    rw [e, Set.ncard_coe_finset]
    by_cases hj : δ ≤ (1 / 2 : ℝ) ^ j
    · convert hCs j (hSmem j hj) v hv
    · push Not at hj
      have h1 : (1 : ℝ) ≤ ((C.filter fun w => c j w = c j v).card : ℝ) := by
        have h0 : 0 < (C.filter fun w => c j w = c j v).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
        exact_mod_cast h0
      refine le_trans ?_ h1
      have h2 : (1 / 2 : ℝ) ^ j / δ ≤ 1 := by rw [div_le_one hδ]; exact hj.le
      have h3 : ((1 / 2 : ℝ) ^ j / δ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h2
      have h4 : δ ^ z ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by linarith)
      calc _ ≤ (1 : ℝ) * 1 := by gcongr
        _ = 1 := one_mul 1

open Classical in
/-- The Wolff range for the class with base points in the ball of radius `3`: one of `343` pieces is
translated to the ball of radius `2`. -/
theorem wolff (h4 : H4) (ε : ℝ) (hε : 1 / 2 < ε) :
    (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), (fun ζ δ V =>
    ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ)
          * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) := by
  obtain ⟨η₀, hη₀, d₀, hd₀, G⟩ := h4 ((ε + 1 / 2) / 2) (by linarith)
  obtain ⟨d₁, hd₁, G1⟩ := small_pow (c := η₀ / 2) (K := 343) (by linarith) (by norm_num)
  obtain ⟨d₂, hd₂, G2⟩ := small_pow (c := (ε - 1 / 2) / 4) (K := 27440) (by linarith) (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (η₀ / 2) ((ε - 1 / 2) / 4) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]; exact lt_min (by linarith) (by linarith)
  have hηa : η ≤ η₀ / 2 := by rw [hη]; exact min_le_left _ _
  have hηb : η ≤ (ε - 1 / 2) / 4 := by rw [hη]; exact min_le_right _ _
  clear hη
  refine ⟨η₀, hη₀, η, hη0, min (min d₀ 1) (min d₁ d₂),
    lt_min (lt_min hd₀ one_pos) (lt_min hd₁ hd₂), ?_⟩
  rintro δ hδ hlt V Y ⟨u, c, hu, hV, hKT, _, _, _⟩ hY hM
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hl0, hl1⟩, hl2, hl3⟩ := hlt
  have hδ1 : δ ≤ 1 := hl1.le
  obtain ⟨hf, hUf⟩ := fin_facts hδ hδ1 (fun v hv => (hV v hv).1) hY
  rw [mass_real hf] at hM
  have hE : 0 < δ ^ η := Real.rpow_pos_of_pos hδ _
  have hd2 : 0 < δ ^ 2 := by positivity
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · simp
  have hNp : (0 : ℝ) < V.card := by exact_mod_cast hVne.card_pos
  -- the pieces
  let k : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → (Fin 3 → ℤ) := fun t i => ⌊t.1 i / (2 / 2 : ℝ)⌋
  obtain ⟨q, hq⟩ : ∃ q, (∑ v ∈ V, volume.real (Y v)) / 343 ≤
      ∑ v ∈ V.filter (fun t => k t = q), volume.real (Y v) := by
    let R : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-3) 3
    have hkR : ∀ t ∈ V, k t ∈ R := by
      intro t ht
      refine Fintype.mem_piFinset.mpr fun i => ?_
      have g := (hV t ht).2.2
      rw [mem_closedBall_zero_iff] at g
      have g1 := (PiLp.norm_apply_le t.1 i).trans g
      rw [Real.norm_eq_abs, abs_le] at g1
      rw [Finset.mem_Icc]
      simp only [k, div_self (two_ne_zero' ℝ), div_one]
      constructor
      · rw [Int.le_floor]; push_cast; linarith
      · rw [← Int.lt_add_one_iff, Int.floor_lt]; push_cast; linarith
    have hRc : R.card = 343 := by simp [R]
    obtain ⟨q, _, hq⟩ : ∃ q ∈ R, (∑ v ∈ V, volume.real (Y v)) / 343 ≤
        ∑ v ∈ V.filter (fun t => k t = q), volume.real (Y v) := by
      refine Finset.exists_le_of_sum_le (Finset.card_pos.mp (by rw [hRc]; norm_num)) ?_
      rw [Finset.sum_fiberwise_of_maps_to hkR, Finset.sum_const, hRc, nsmul_eq_mul]
      refine le_of_eq ?_
      push_cast
      ring
    exact ⟨q, hq⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), T = V.filter fun t => k t = q := ⟨_, rfl⟩
  rw [← hT] at hq
  have hTV : ∀ t ∈ T, t ∈ V := fun t ht => by rw [hT] at ht; exact (Finset.mem_filter.mp ht).1
  have hTq : ∀ t ∈ T, k t = q := fun t ht => by rw [hT] at ht; exact (Finset.mem_filter.mp ht).2
  have hq1 : δ ^ η * (V.card : ℝ) * δ ^ 2 / 343 ≤ ∑ v ∈ T, volume.real (Y v) := by linarith
  have hTne : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty] at hq1
      have : 0 < δ ^ η * (V.card : ℝ) * δ ^ 2 / 343 := by positivity
      linarith
    · exact h
  obtain ⟨t₀, ht₀⟩ := hTne
  have hTN : (T.card : ℝ) ≤ V.card := by
    exact_mod_cast Finset.card_le_card fun t ht => hTV t ht
  have hup : ∑ v ∈ T, volume.real (Y v) ≤ T.card * (80 * δ ^ 2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv => ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono (hY v (hTV v hv)).2).trans (tube_vol v.1 v.2 (hV v (hTV v hv)).1 hδ hδ1))
  -- the translation
  obtain ⟨a, ha⟩ : ∃ a, a = t₀.1 := ⟨_, rfl⟩
  have hnear : ∀ t ∈ T, ‖t.1 - a‖ ≤ 2 := by
    intro t ht
    rw [ha]
    exact near_of_floor two_pos fun i => congrFun ((hTq t₀ ht₀).trans (hTq t ht).symm) i
  let g : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) := fun t => (t.1 - a, t.2)
  let g' : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) := fun t => (t.1 + a, t.2)
  have hgg : ∀ t, g' (g t) = t := fun t => by simp [g, g']
  have hinj : Function.Injective g := fun s t h => by rw [← hgg s, ← hgg t, h]
  have htub : ∀ (t : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (x : (EuclideanSpace ℝ (Fin 3))), x ∈ thickening δ (affineSegment ℝ (g t).1 ((g t).1 + (g t).2)) ↔
      x + a ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)) := by
    intro t x
    rw [mem_tube, mem_tube]
    have e : ∀ s : ℝ, x - ((g t).1 + s • (g t).2) = x + a - (t.1 + s • t.2) := fun s => by
      simp only [g]; abel
    simp only [e]
  let Z : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3)) := fun t => (fun x => x + a) ⁻¹' Y (g' t)
  have hZg : ∀ t, Z (g t) = (fun x => x + a) ⁻¹' Y t := fun t => by simp only [Z, hgg]
  have hvol : ∀ t, volume (Z (g t)) = volume (Y t) := fun t => by
    rw [hZg, measure_preimage_add_right]
  have key := G δ hδ hl0 u (T.image g) Z hu
    (by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨g1, g2, _⟩ := hV t (hTV t ht)
      exact ⟨g1, g2, mem_closedBall_zero_iff.mpr (hnear t ht)⟩)
    (by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨g1, g2⟩ := hY t (hTV t ht)
      rw [hZg]
      exact ⟨(measurable_add_const a) g1, fun x hx => (htub t x).mpr (g2 hx)⟩)
    (by
      intro p K h1 h2
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hKT (p + a) K h1 h2)
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hd2.le
      refine Set.ncard_le_ncard_of_injOn g' ?_ ?_ (V.finite_toSet.subset fun t ht => ht.1)
      · rintro s ⟨hs, hs2⟩
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        rw [hgg]
        refine ⟨hTV t ht, fun x hx => ?_⟩
        have := hs2 (x - a) ((htub t _).mpr (by rwa [sub_add_cancel]))
        rwa [sub_sub, add_comm a p] at this
      · intro s _ t _ h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact Prod.ext (add_right_cancel h1) h2)
    (by
      rw [Finset.sum_image hinj.injOn, Finset.card_image_of_injective _ hinj,
        Finset.sum_congr rfl fun t _ => hvol t, mass_real fun v hv => hf v (hTV v hv)]
      refine le_trans ?_ hq1
      have e : δ ^ η₀ = δ ^ (η₀ / 2) * δ ^ (η₀ / 2) := by rw [← Real.rpow_add hδ, add_halves]
      have l : δ ^ (η₀ / 2) ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hηa
      have p : 0 < δ ^ (η₀ / 2) := Real.rpow_pos_of_pos hδ _
      have q := G1 δ hδ hl2
      have r : δ ^ η₀ ≤ δ ^ η / 343 := by rw [e]; nlinarith
      calc δ ^ η₀ * (T.card : ℝ) * δ ^ 2 ≤ (δ ^ η / 343) * V.card * δ ^ 2 := by gcongr
        _ = _ := by ring)
  have hU : volume (⋃ s ∈ T.image g, Z s) ≤ volume (⋃ v ∈ V, Y v) := by
    rw [← measure_preimage_add_right volume a (⋃ v ∈ V, Y v)]
    refine measure_mono fun x hx => ?_
    obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    rw [hZg] at hx
    exact Set.mem_iUnion₂.mpr ⟨t, hTV t ht, hx⟩
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (key.trans hU)
  rw [Finset.card_image_of_injective _ hinj]
  refine mul_le_mul_of_nonneg_right ?_ hd2.le
  have hc : δ ^ η * (V.card : ℝ) ≤ 27440 * T.card := by
    refine le_of_mul_le_mul_right ?_ hd2
    linarith
  have e : δ ^ ε ≤ δ ^ ((ε + 1 / 2) / 2) * δ ^ ((ε - 1 / 2) / 4) * δ ^ η := by
    rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have q := G2 δ hδ hl3
  have p1 : 0 < δ ^ ((ε + 1 / 2) / 2) := Real.rpow_pos_of_pos hδ _
  have p2 : 0 < δ ^ ((ε - 1 / 2) / 4) := Real.rpow_pos_of_pos hδ _
  calc δ ^ ε * (V.card : ℝ)
      ≤ (δ ^ ((ε + 1 / 2) / 2) * δ ^ ((ε - 1 / 2) / 4) * δ ^ η) * V.card := by gcongr
    _ = δ ^ ((ε + 1 / 2) / 2) * δ ^ ((ε - 1 / 2) / 4) * (δ ^ η * V.card) := by ring
    _ ≤ δ ^ ((ε + 1 / 2) / 2) * δ ^ ((ε - 1 / 2) / 4) * (27440 * T.card) := by gcongr
    _ = δ ^ ((ε + 1 / 2) / 2) * T.card * (δ ^ ((ε - 1 / 2) / 4) * 27440) := by ring
    _ ≤ δ ^ ((ε + 1 / 2) / 2) * T.card * 1 := by gcongr
    _ = _ := mul_one _


theorem hall (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (ε : ℝ) (hε : 0 < ε) :
    (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), (fun ζ δ V =>
    ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ)
          * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) := by
  refine OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1.loc_all (fun ε => (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), (fun ζ δ V =>
    ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ)
          * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) ζ δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)))
    (by
      rintro ε ε' ⟨ζ, hζ, η, hη, d, hd, G⟩ hle
      refine ⟨ζ, hζ, η, hη, min d 1, lt_min hd one_pos, ?_⟩
      intro δ hδ hlt V Y hC hY hM
      exact bnd_mono hδ (hlt.trans_le (min_le_right _ _)).le hle (Nat.cast_nonneg _)
        (G δ hδ (hlt.trans_le (min_le_left _ _)) V Y hC hY hM))
    (fun ε hε => wolff h4 ε (by linarith))
    (OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1.split_half _ (wolff h4)
      (step ((fun ζ δ V =>
    ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ)
          * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ))) ?_ ?_ ?_ h1 h2 h3)) ε hε
  · rintro ζ ζ' δ V hδ hδ1 hle ⟨u, c, hu, hV, hK, t1, t2, t3⟩
    refine ⟨u, c, hu, hV, fun p K k1 k2 => (hK p K k1 k2).trans ?_, t1, t2, fun j v hv => le_trans ?_ (t3 j v hv)⟩
    · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
    · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hle) (by positivity)
  · rintro ζ δ V hδ hδ1 ⟨u, c, hu, hV, hK, _⟩
    have h0 : 0 < δ ^ (-ζ) := Real.rpow_pos_of_pos hδ _
    have := kt_use (v := 5 * 5 ^ 3) h0.le (by positivity) hK subset_rfl 0 (ball 0 5) (convex_ball _ _)
      (ball_symm _) (vol_ball_le _ (by positivity)) (by
        intro t ht x hx
        obtain ⟨g1, _, g2⟩ := hV t ht
        rw [mem_closedBall_zero_iff] at g2
        obtain ⟨a, a0, a1, ha⟩ := mem_tube.mp hx
        rw [sub_zero, mem_ball_zero_iff]
        have e : x = (x - (t.1 + a • t.2)) + t.1 + a • t.2 := by module
        have n1 := norm_add₃_le (a := x - (t.1 + a • t.2)) (b := t.1) (c := a • t.2)
        rw [← e, norm_smul, g1, Real.norm_of_nonneg a0] at n1
        linarith)
    nlinarith
  · rintro ζ δ V ⟨u, c, hu, hV, _⟩
    exact ⟨u, hu, hV⟩

/-- The target from the four hypotheses: a sticky family contains a tree of cells. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 ε hε
  obtain ⟨z, hz, η, hη, d, hd, G⟩ := hall h1 h2 h3 h4 (ε / 2) (half_pos hε)
  refine ⟨min (z / 40) (η / 2), lt_min (by linarith) (by linarith), ?_⟩
  intro ζ hζ hζle
  have hζz : 40 * ζ ≤ z := by linarith [hζle.trans (min_le_left _ _)]
  have hζη : ζ ≤ η / 2 := hζle.trans (min_le_right _ _)
  obtain ⟨d₁, hd₁, hd₁1, G1⟩ := log_absorb (z / 4) (by linarith)
  obtain ⟨d₂, hd₂, G2⟩ := small_pow (c := z / 4) (K := 160 * 10 ^ 12) (by linarith) (by norm_num)
  obtain ⟨d₃, hd₃, G3⟩ := small_pow (c := η / 2) (K := 2) (by linarith) (by norm_num)
  obtain ⟨d₄, hd₄, G4⟩ := small_pow (c := ε / 2) (K := 2) (by linarith) (by norm_num)
  refine ⟨min d (min d₁ (min d₂ (min d₃ d₄))),
    lt_min hd (lt_min hd₁ (lt_min hd₂ (lt_min hd₃ hd₄))), ?_⟩
  intro δ hδ hlt T Y hF hfull hSt
  obtain ⟨⟨u, hu, hV⟩, hY, hKT, hM⟩ := hF
  simp only [lt_min_iff] at hlt
  obtain ⟨l0, l1, l2, l3, l4⟩ := hlt
  have hδ1 : δ ≤ 1 := (l1.trans_le hd₁1).le
  obtain ⟨hf, hUf⟩ := fin_facts hδ hδ1 (fun v hv => (hV v hv).1) hY
  obtain ⟨D, hDT, hDc, c, t1, t2, t3⟩ := tree hδ hδ1 hζ hζz (G1 δ hδ l1) (G2 δ hδ l2) T
    (fun v hv => ⟨(hV v hv).1, (hV v hv).2.2⟩) hfull (by
      intro r r1 r2
      obtain ⟨ρ, k1, k2, S, k, k3, k4, k5⟩ := hSt r r1 r2
      exact ⟨ρ, k1, k2, S, k, k3, k4, fun s hs => ⟨(k5 s hs).1, (k5 s hs).2.1⟩⟩)
  have hd2 : 0 < δ ^ 2 := by positivity
  have hZ : 0 < δ ^ ζ := Real.rpow_pos_of_pos hδ _
  have hZ1 : δ ^ ζ ≤ 1 := Real.rpow_le_one hδ.le hδ1 hζ.le
  have hN : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
  have hDN : (D.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card hDT
  have hM' := (mass_real hf _).mp hM
  -- the mass of the subfamily
  have hup : ∑ v ∈ T \ D, volume.real (Y v) ≤ ((T \ D).card : ℝ) * (80 * δ ^ 2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun v hv => ?_
    have hv' := (Finset.mem_sdiff.mp hv).1
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono (hY v hv').2).trans (tube_vol v.1 v.2 (hV v hv').1 hδ hδ1))
  have hcard : ((T \ D).card : ℝ) + D.card = T.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hDT
  have hspl := Finset.sum_sdiff (f := fun v => volume.real (Y v)) hDT
  have hmass : δ ^ ζ * (T.card : ℝ) * δ ^ 2 / 2 ≤ ∑ v ∈ D, volume.real (Y v) := by
    have k1 : ((T \ D).card : ℝ) * (80 * δ ^ 2) ≤ (δ ^ ζ * T.card / 160) * (80 * δ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hE : δ ^ η * 2 ≤ δ ^ ζ := by
    have e : δ ^ η = δ ^ (η / 2) * δ ^ (η / 2) := by rw [← Real.rpow_add hδ, add_halves]
    have k1 : δ ^ (η / 2) ≤ δ ^ ζ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hζη
    have k2 : 0 < δ ^ (η / 2) := Real.rpow_pos_of_pos hδ _
    have k3 := G3 δ hδ l3
    rw [e]
    nlinarith
  have key := G δ hδ l0 D Y
    ⟨u, c, hu, fun v hv => hV v (hDT hv), fun p K k1 k2 => by
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((hKT p K k1 k2).trans ?_)
      · refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ ?_)) hd2.le
        · exact fun t ht => ⟨hDT ht.1, ht.2⟩
        · exact T.finite_toSet.subset fun t ht => ht.1
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith), t1, t2, t3⟩
    (fun v hv => hY v (hDT hv))
    ((mass_real (fun v hv => hf v (hDT hv)) _).mpr (by
      refine le_trans ?_ hmass
      have k1 : δ ^ η * (D.card : ℝ) ≤ δ ^ ζ / 2 * T.card :=
        mul_le_mul (by linarith) hDN hD0 (by positivity)
      calc _ ≤ (δ ^ ζ / 2 * T.card) * δ ^ 2 := mul_le_mul_of_nonneg_right k1 hd2.le
        _ = _ := by ring))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (key.trans (measure_mono
    (Set.biUnion_subset_biUnion_left hDT)))
  refine mul_le_mul_of_nonneg_right ?_ hd2.le
  have k0 : 0 < δ ^ (ε / 2) := Real.rpow_pos_of_pos hδ _
  have k1 : (T.card : ℝ) ≤ 2 * D.card := by
    have : δ ^ ζ * (T.card : ℝ) ≤ 1 * T.card := mul_le_mul_of_nonneg_right hZ1 hN
    linarith
  have e : δ ^ ε = δ ^ (ε / 2) * δ ^ (ε / 2) := by rw [← Real.rpow_add hδ, add_halves]
  have k2 := G4 δ hδ l4
  calc δ ^ ε * (T.card : ℝ) ≤ δ ^ ε * (2 * D.card) := by gcongr
    _ = (δ ^ (ε / 2) * 2) * (δ ^ (ε / 2) * D.card) := by rw [e]; ring
    _ ≤ 1 * (δ ^ (ε / 2) * D.card) := by gcongr
    _ = _ := one_mul _

end OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
