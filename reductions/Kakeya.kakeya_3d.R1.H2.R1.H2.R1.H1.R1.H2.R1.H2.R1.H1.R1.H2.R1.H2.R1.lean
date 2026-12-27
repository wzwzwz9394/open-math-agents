import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
Extremal form of the broad plany sticky case

The parent step has free parameters `θ` and `α`. For `α ≥ θ` its broadness hypothesis says nothing,
because `δ^(-α) ρ^θ ≥ 1` for all `ρ ≥ δ`. So the parent step contains the plany sticky case without any
broadness. This reduction gives a leaf with a real broadness hypothesis and an induction hypothesis.

- `H1`: trilinear Kakeya with a power loss (Bennett-Carbery-Tao, Guth arXiv:1409.4683), the same
  statement as `H1` of the parent reduction. It is needed again to find the plane.
- `H2`: the open core (a part of Wang-Zahl arXiv:2210.09581) at a critical exponent `ε`. The sticky
  estimate is known for every loss exponent above `ε`. A loss exponent `ε₁ < ε` is required, only for
  plany families with constant multiplicity, for which a cap of radius `δ^s` holds at most a share
  `δ^(θ (s - σ))` of the directions through a point. The prover selects `σ` and `ε₁` before the other
  parameters are given.
- `H3`: the narrow step at every scale `δ^σ`: the loss `δ^ε` becomes about `δ^((1-σ) ε)`.
- `H4`: Wolff range: the estimate with pointwise large shadings holds for every exponent above `1/2`.
- `main`: a point is broad, or a cap of radius at most `δ^(σ/2)` holds a large share of its
  directions. Narrow points use `H3`. Broad points use `H1` (transversal) and `H2` (plany), after a
  pigeonhole on the multiplicity. So a critical exponent in `(0, 1/2]` cannot exist, and `H4` starts
  the infimum argument.
-/

namespace OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open MeasureTheory Metric Module
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1 (tube_vol count pat_ex mem_pat meas_pat
  fam_vol plane_exists small_pow interp tri_sum fin_arithA)
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1 (log_absorb)
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1 (bnd_mono mass_real cut mass_pat fin_facts card_25)

/-- Trilinear (transversal) Kakeya estimate with an arbitrarily small power loss: the square root
of the number of transversal triples of tubes through a point has the expected integral. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
      ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (Real.sqrt
        ({p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
          (p.1 ∈ V ∧ x ∈ Metric.thickening δ (affineSegment ℝ (a p.1) (a p.1 + p.1))) ∧
          (p.2.1 ∈ V ∧ x ∈ Metric.thickening δ (affineSegment ℝ (a p.2.1) (a p.2.1 + p.2.1))) ∧
          (p.2.2 ∈ V ∧ x ∈ Metric.thickening δ (affineSegment ℝ (a p.2.2) (a p.2.2 + p.2.2))) ∧
          δ ^ κ ≤ |(p.1 1 * p.2.1 2 - p.1 2 * p.2.1 1) * p.2.2 0
            + (p.1 2 * p.2.1 0 - p.1 0 * p.2.1 2) * p.2.2 1
            + (p.1 0 * p.2.1 1 - p.1 1 * p.2.1 0) * p.2.2 2|}.ncard : ℝ)) ≤
        ENNReal.ofReal (δ ^ (-ε) * Real.sqrt ((δ ^ 2 * (V.card : ℝ)) ^ 3))

/-- Extremal broad plany sticky case (the open core). `Q ε b` is the averaged sticky estimate with
loss `δ ^ ε` for the families that satisfy `b`. If `Q` holds for all families above the exponent `ε`,
then some smaller exponent holds for the families that are plany, broad with a small loss
`δ ^ (-(σ * θ))`, and of constant multiplicity up to a factor `2`. -/
def H2 : Prop :=
  let Q : ℝ → (ℝ → Finset (EuclideanSpace ℝ (Fin 3)) → ((EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))) → Prop) → Prop := fun ε b =>
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : (EuclideanSpace ℝ (Fin 3))) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (Y : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
      (c : ℕ → (EuclideanSpace ℝ (Fin 3)) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))),
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w →
        ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j) →
      (∀ j : ℕ, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤
        ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) →
      b δ V Y → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ ε' : ℝ, ε < ε' → Q ε' fun _ _ _ => True) →
  ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < ε ∧ ∀ κ : ℝ, 0 < κ → ∀ θ : ℝ, 0 < θ →
    Q ε₁ fun δ V Y => ((∃ n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v (n x)| ≤ δ ^ κ)) ∧ (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) ≤
          δ ^ (-(σ * θ)) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) ∧ (∃ μ : ℝ, 0 < μ ∧ ∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧
        ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ))

/-- Narrow step at the scale `δ ^ σ`, by rescaling: if the estimate holds with loss `δ ^ ε`, and the
directions through each point have diameter at most `2 δ ^ σ`, then every loss exponent above
`(1 - σ) ε` is possible. -/
def H3 : Prop :=
  let Q : ℝ → (ℝ → Finset (EuclideanSpace ℝ (Fin 3)) → ((EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))) → Prop) → Prop := fun ε b =>
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : (EuclideanSpace ℝ (Fin 3))) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (Y : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
      (c : ℕ → (EuclideanSpace ℝ (Fin 3)) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))),
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w →
        ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j) →
      (∀ j : ℕ, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤
        ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) →
      b δ V Y → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)
  ∀ ε : ℝ, 0 < ε → (Q ε fun _ _ _ => True) → ∀ σ : ℝ, 0 < σ → σ < 1 →
  ∀ ε₁ : ℝ, (1 - σ) * ε < ε₁ →
    Q ε₁ fun δ V Y => ∀ x : (EuclideanSpace ℝ (Fin 3)), ∀ v ∈ V, ∀ w ∈ V, x ∈ Y v → x ∈ Y w → ‖v - w‖ ≤ 2 * δ ^ σ

/-- Wolff range: the localized estimate holds for every exponent above `1/2`. -/
def H4 : Prop :=
  let Loc : ℝ → Prop := fun ε =>
  ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))),
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v)) ∧
        ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (Y v)) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)
  ∀ ε : ℝ, 1 / 2 < ε → Loc ε

theorem lower_mass {V : Finset (EuclideanSpace ℝ (Fin 3))} {Y : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))} {e d : ℝ} (he : 0 ≤ e) (hd : 0 < d)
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

open Classical in
/-- The Wolff range in the averaged form: keep the tubes with a large shading. -/
theorem wolff (h4 : H4) (ε : ℝ) (hε : 1 / 2 < ε) : (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (u : (EuclideanSpace ℝ (Fin 3))) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (Y : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
      (c : ℕ → (EuclideanSpace ℝ (Fin 3)) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w →
        ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j) →
      (∀ j : ℕ, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤
        ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) := by
  obtain ⟨η₀, hη₀, d₀, hd₀, G⟩ := h4 ((ε + 1 / 2) / 2) (by linarith)
  obtain ⟨d₁, hd₁, G1⟩ := small_pow (c := η₀ / 2) (K := 2) (by linarith) (by norm_num)
  obtain ⟨d₂, hd₂, G2⟩ := small_pow (c := (ε - 1 / 2) / 4) (K := 160) (by linarith) (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (η₀ / 2) ((ε - 1 / 2) / 4) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]; exact lt_min (by linarith) (by linarith)
  have hηa : η ≤ η₀ / 2 := by rw [hη]; exact min_le_left _ _
  have hηb : η ≤ (ε - 1 / 2) / 4 := by rw [hη]; exact min_le_right _ _
  clear hη
  refine ⟨1, one_pos, η, hη0, min (min d₀ 1) (min d₁ d₂),
    lt_min (lt_min hd₀ one_pos) (lt_min hd₁ hd₂), ?_⟩
  intro δ hδ hlt u V a Y c hu hV hsep ha hY hM _ _ _
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hl0, hl1⟩, hl2, hl3⟩ := hlt
  have hδ1 : δ ≤ 1 := hl1.le
  obtain ⟨hf, hUf⟩ := fin_facts hδ hδ1 (fun v hv => (hV v hv).1) hY
  rw [mass_real hf] at hM
  have hE : 0 < δ ^ η := Real.rpow_pos_of_pos hδ _
  have hd2 : 0 < δ ^ 2 := by positivity
  have hc := lower_mass hE.le hd2 hM (fun v hv => ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((measure_mono (hY v hv).2).trans (tube_vol (a v) v (hV v hv).1 hδ hδ1)))
  obtain ⟨C, hC⟩ : ∃ C : Finset (EuclideanSpace ℝ (Fin 3)), C = V.filter fun v => δ ^ η / 2 * δ ^ 2 ≤ volume.real (Y v) :=
    ⟨_, rfl⟩
  rw [← hC] at hc
  have hCV : ∀ v ∈ C, v ∈ V ∧ δ ^ η / 2 * δ ^ 2 ≤ volume.real (Y v) := fun v hv => by
    rw [hC] at hv; exact Finset.mem_filter.mp hv
  have hp : δ ^ η₀ ≤ δ ^ η / 2 := by
    have e : δ ^ η₀ = δ ^ (η₀ / 2) * δ ^ (η₀ / 2) := by rw [← Real.rpow_add hδ, add_halves]
    have l : δ ^ (η₀ / 2) ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hηa
    have p : 0 < δ ^ (η₀ / 2) := Real.rpow_pos_of_pos hδ _
    have q := G1 δ hδ hl2
    rw [e]
    nlinarith
  have key := G δ hδ hl0 u C a Y hu (fun v hv => hV v (hCV v hv).1)
    (fun v hv w hw => hsep v (hCV v hv).1 w (hCV w hw).1) (fun v hv => ha v (hCV v hv).1)
    (fun v hv => ⟨(hY v (hCV v hv).1).1, (hY v (hCV v hv).1).2,
      (ENNReal.ofReal_le_iff_le_toReal (hf v (hCV v hv).1)).mpr
        ((mul_le_mul_of_nonneg_right hp hd2.le).trans (hCV v hv).2)⟩)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (key.trans (measure_mono (Set.biUnion_subset_biUnion_left fun v hv => (hCV v hv).1)))
  refine mul_le_mul_of_nonneg_right ?_ hd2.le
  have e : δ ^ ε ≤ δ ^ ((ε + 1 / 2) / 2) * δ ^ ((ε - 1 / 2) / 4) * δ ^ η := by
    rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have q := G2 δ hδ hl3
  have p1 : 0 < δ ^ ((ε + 1 / 2) / 2) := Real.rpow_pos_of_pos hδ _
  have p2 : 0 < δ ^ ((ε - 1 / 2) / 4) := Real.rpow_pos_of_pos hδ _
  have hN : (0 : ℝ) ≤ C.card := Nat.cast_nonneg _
  calc δ ^ ε * (V.card : ℝ)
      ≤ (δ ^ ((ε + 1 / 2) / 2) * δ ^ ((ε - 1 / 2) / 4) * δ ^ η) * V.card := by gcongr
    _ = δ ^ ((ε + 1 / 2) / 2) * δ ^ ((ε - 1 / 2) / 4) * (δ ^ η * V.card) := by ring
    _ ≤ δ ^ ((ε + 1 / 2) / 2) * δ ^ ((ε - 1 / 2) / 4) * (160 * C.card) := by gcongr
    _ = δ ^ ((ε + 1 / 2) / 2) * C.card * (δ ^ ((ε - 1 / 2) / 4) * 160) := by ring
    _ ≤ δ ^ ((ε + 1 / 2) / 2) * C.card * 1 := by gcongr
    _ = _ := mul_one _

/-- The number of dyadic multiplicity levels is absorbed in a small power. -/
theorem levels {δ x N : ℝ} {k : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hN : δ ^ 2 * N ≤ 25)
    (hk : (2 : ℝ) ^ k ≤ N) (hx : 0 ≤ x) (h : x * (4 * (Real.logb 2 (1 / δ) + 1)) ≤ 1) :
    x * ((k : ℝ) + 1) ≤ 2 := by
  have h1 : (k : ℝ) ≤ 5 + 2 * Real.logb 2 (1 / δ) := by
    have e : (5 : ℝ) + 2 * Real.logb 2 (1 / δ) = Real.logb 2 (32 * (1 / δ) ^ 2) := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
        show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      push_cast
      ring
    rw [e, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast, div_pow,
      one_pow, mul_one_div, le_div_iff₀ (by positivity)]
    have : 2 ^ k * δ ^ 2 ≤ N * δ ^ 2 := by gcongr
    linarith
  have h2 : 0 ≤ Real.logb 2 (1 / δ) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hδ]; linarith)
  calc x * ((k : ℝ) + 1) ≤ x * (2 * (4 * (Real.logb 2 (1 / δ) + 1))) := by
        gcongr
        linarith
    _ = 2 * (x * (4 * (Real.logb 2 (1 / δ) + 1))) := by ring
    _ ≤ 2 := by linarith

open Classical in
/-- Pigeonhole on the multiplicity: it is enough to treat shadings of constant multiplicity. -/
theorem regular (ε κ θ α : ℝ) (h : (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (u : (EuclideanSpace ℝ (Fin 3))) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (Y : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
      (c : ℕ → (EuclideanSpace ℝ (Fin 3)) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w →
        ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j) →
      (∀ j : ℕ, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤
        ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) → ((∃ n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v (n x)| ≤ δ ^ κ)) ∧ (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) ≤
          δ ^ (-α) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) ∧ (∃ μ : ℝ, 0 < μ ∧ ∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧
        ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ)) → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v))) : (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (u : (EuclideanSpace ℝ (Fin 3))) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (Y : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
      (c : ℕ → (EuclideanSpace ℝ (Fin 3)) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))) (n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))), ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w →
        ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j) →
      (∀ j : ℕ, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤
        ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) → Measurable n → (∀ x, ‖n x‖ = 1) → (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v (n x)| ≤ δ ^ κ) → (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) ≤
          δ ^ (-α) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) := by
  obtain ⟨ζ, hζ, η₂, hη₂, d₂, hd₂, G⟩ := h
  obtain ⟨d₃, hd₃, hd₃1, G3⟩ := log_absorb (η₂ / 4) (by linarith)
  obtain ⟨d₄, hd₄, G4⟩ := small_pow (c := η₂ / 4) (K := 2) (by linarith) (by norm_num)
  refine ⟨ζ, hζ, η₂ / 2, by linarith, min d₂ (min d₃ d₄), lt_min hd₂ (lt_min hd₃ hd₄), ?_⟩
  intro δ hδ hlt u V a Y c n hu hV hsep ha hY hM t1 t2 t3 hn hn1 hpl hbr
  simp only [lt_min_iff] at hlt
  obtain ⟨hl2, hl3, hl4⟩ := hlt
  have hδ1 : δ ≤ 1 := (hl3.trans_le hd₃1).le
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
  have hlev : δ ^ (η₂ / 4) * ((Nat.log 2 V.card : ℕ) + 1 : ℝ) ≤ 2 := by
    refine levels hδ hδ1 (card_25 hδ hδ1 hu hV hsep) ?_ (Real.rpow_nonneg hδ.le _) (G3 δ hδ hl3)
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
      _ ≤ δ ^ (η₂ / 2) * (V.card : ℝ) * δ ^ 2 * (δ ^ (η₂ / 4) * 2) := by gcongr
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
  refine (G δ hδ hl2 u V a (Z k) c hu hV hsep ha
    (fun v hv => ⟨hZm k v hv, (hZY k v).trans (hY v hv).2⟩) ((mass_real (hZf k) _).mpr hk) t1 t2 t3
    ⟨⟨n, hn, hn1, fun v hv x hx => hpl v hv x (hZY k v hx)⟩, ?_, ?_⟩).trans
    (measure_mono (Set.iUnion₂_mono fun v _ => hZY k v))
  · intro x w ρ hρ hρ1
    by_cases hx : ∃ v ∈ V, x ∈ Z k v
    · obtain ⟨v, hv, hxv⟩ := hx
      rw [hset v hv x hxv]
      have b3 : ({v | v ∈ V ∧ x ∈ Z k v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) ≤
          ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) := by
        refine Nat.cast_le.mpr (Set.ncard_le_ncard (fun z hz => ⟨hz.1, hZY k z hz.2.1, hz.2.2⟩)
          (V.finite_toSet.subset fun z hz => hz.1))
      exact b3.trans (hbr x w ρ hρ hρ1)
    · have e : {v | v ∈ V ∧ x ∈ Z k v ∧ ‖v - w‖ ≤ ρ} = ∅ :=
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
/-- The broad case without a plane condition: the transversal points are handled by `H1`. -/
theorem broad_of (h1 : H1) (ε θ α : ℝ) (hε : 0 < ε) (hα : 0 < α)
    (hh : ∀ κ : ℝ, 0 < κ → (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (u : (EuclideanSpace ℝ (Fin 3))) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (Y : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
      (c : ℕ → (EuclideanSpace ℝ (Fin 3)) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))) (n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))), ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w →
        ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j) →
      (∀ j : ℕ, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤
        ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) → Measurable n → (∀ x, ‖n x‖ = 1) → (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v (n x)| ≤ δ ^ κ) → (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) ≤
          δ ^ (-(α + α)) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v))) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : (EuclideanSpace ℝ (Fin 3))) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (Y : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
      (c : ℕ → (EuclideanSpace ℝ (Fin 3)) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))),
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w →
        ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j) →
      (∀ j : ℕ, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤
        ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) →
      (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) ≤
          δ ^ (-α) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v) := by
  obtain ⟨κ, hκ, d₁, hd₁, G1⟩ := h1 (ε / 8) (by linarith)
  obtain ⟨ζ, hζ, η₂, hη₂, d₂, hd₂, G2⟩ := hh (κ / 2) (by linarith)
  obtain ⟨d₅, hd₅, G5⟩ := small_pow (c := ε / 4) (K := 6400) (by linarith) (by norm_num)
  obtain ⟨d₆, hd₆, G6⟩ := small_pow (c := η₂ / 2) (K := 8) (by linarith) (by norm_num)
  obtain ⟨d₇, hd₇, G7⟩ := small_pow (c := α) (K := 4) hα (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (η₂ / 2) (ε / 16) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]; exact lt_min (by linarith) (by linarith)
  have hηa : η ≤ η₂ / 2 := by rw [hη]; exact min_le_left _ _
  have hηc : η ≤ ε / 16 := by rw [hη]; exact min_le_right _ _
  clear hη
  refine ⟨ζ, hζ, η, hη0, min (min d₁ d₂) (min (min 1 d₇) (min d₅ d₆)),
    lt_min (lt_min hd₁ hd₂) (lt_min (lt_min one_pos hd₇) (lt_min hd₅ hd₆)), ?_⟩
  intro δ hδ hlt u V a Y c hu hV hsep ha hY hM t1 t2 t3 hbr
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hl1, hl2⟩, ⟨hl3, hl7⟩, hl5, hl6⟩ := hlt
  have hδ1 : δ ≤ 1 := hl3.le
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · simp
  have hN : (0 : ℝ) < V.card := by exact_mod_cast hVne.card_pos
  obtain ⟨hf, hUf⟩ := fin_facts hδ hδ1 (fun v hv => (hV v hv).1) hY
  have hm : ∀ v ∈ V, MeasurableSet (Y v) := fun v hv => (hY v hv).1
  have hE : 0 < δ ^ η := Real.rpow_pos_of_pos hδ _
  rw [mass_real hf, mass_pat V Y hm hf] at hM
  set S0 : Finset (Finset (EuclideanSpace ℝ (Fin 3))) := V.powerset.filter fun P => P.Nonempty with hS0d
  have hS0 : ∀ P ∈ S0, P.Nonempty := fun P hP => (Finset.mem_filter.mp hP).2
  have hS0V : ∀ P ∈ S0, P ⊆ V := fun P hP =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
  let m : Finset (EuclideanSpace ℝ (Fin 3)) → ℝ := fun P => volume.real {x | Classical.choose pat_ex V Y x = P}
  have hm0 : ∀ P, 0 ≤ m P := fun P => measureReal_nonneg
  have hmass : δ ^ η * (δ ^ 2 * V.card) ≤ ∑ P ∈ S0, m P * P.card :=
    le_trans (le_of_eq (by ring)) hM
  have hMpos : 0 < ∑ P ∈ S0, m P * P.card := lt_of_lt_of_le (by positivity) hmass
  have hssq : (δ ^ (κ / 2)) ^ 2 = δ ^ κ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    congr 1
    push_cast
    ring
  let T : Finset (EuclideanSpace ℝ (Fin 3)) → Prop := fun P => (P.card : ℝ) ^ 3 / 2 ≤
    ((P ×ˢ P ×ˢ P).filter fun p => δ ^ κ ≤ |((p.1 1 * p.2.1 2 - p.1 2 * p.2.1 1) * p.2.2 0
            + (p.1 2 * p.2.1 0 - p.1 0 * p.2.1 2) * p.2.2 1
            + (p.1 0 * p.2.1 1 - p.1 1 * p.2.1 0) * p.2.2 2)|).card
  have hsplit : ∑ P ∈ S0.filter T, m P * P.card + ∑ P ∈ S0.filter (fun P => ¬ T P), m P * P.card =
      ∑ P ∈ S0, m P * P.card := Finset.sum_filter_add_sum_filter_not _ _ _
  by_cases hA : (∑ P ∈ S0, m P * P.card) / 2 ≤ ∑ P ∈ S0.filter T, m P * P.card
  · -- transversal case
    have hSA : ∀ P ∈ S0.filter T, P.Nonempty := fun P hP => hS0 P (Finset.mem_filter.mp hP).1
    have hB0 : 0 < δ ^ (-(ε / 8)) * √((δ ^ 2 * (V.card : ℝ)) ^ 3) := by positivity
    have k1 := tri_sum V (fun v => thickening δ (affineSegment ℝ (a v) (a v + v))) Y hm hf
      (fun v hv => (hY v hv).2) (S0.filter T) hSA hB0.le
      (fun P hP => (Finset.mem_filter.mp hP).2) (G1 δ hδ hl1 u V a hu hV hsep ha)
    have k2 : ∑ P ∈ S0.filter T, m P ≤ volume.real (⋃ v ∈ V, Y v) := by
      rw [← fam_vol Y V hm hf _ hSA]
      refine measureReal_mono (fun x hx => ?_) hUf
      obtain ⟨v, hv⟩ := hSA _ hx
      exact Set.mem_iUnion₂.mpr ⟨v, (mem_pat.mp hv).1, (mem_pat.mp hv).2⟩
    have k3 := interp (S0.filter T) m (fun P => (P.card : ℝ)) (fun P _ => hm0 P)
      (fun P _ => Nat.cast_nonneg _) hMpos hB0 hA k2 k1
    have hq1 : δ ^ 2 * (V.card : ℝ) ≤ 25 := card_25 hδ hδ1 hu hV hsep
    have k4 := fin_arithA hδ hδ1 hε hηc (by positivity) hq1 hmass (G5 δ hδ hl5) k3
    refine (ENNReal.ofReal_le_iff_le_toReal hUf).mpr (le_trans (le_of_eq ?_) k4)
    ring
  · -- plany case
    push Not at hA
    have hs0 : 0 < δ ^ (κ / 2) := Real.rpow_pos_of_pos hδ _
    have hex : ∀ P : Finset (EuclideanSpace ℝ (Fin 3)), ∃ n : (EuclideanSpace ℝ (Fin 3)), ‖n‖ = 1 ∧ (P ∈ S0 → ¬ T P →
        (P.card : ℝ) ≤ 4 * ((P.filter fun v => |inner ℝ v n| ≤ δ ^ (κ / 2)).card : ℝ)) := by
      intro P
      by_cases hP : P ∈ S0 ∧ ¬ T P
      · obtain ⟨hP0, hPT⟩ := hP
        obtain ⟨n, hn, hn2⟩ := plane_exists P (fun v hv => (hV v (hS0V P hP0 hv)).1) (hS0 P hP0) hs0
          (by rw [hssq]; exact not_le.mp hPT)
        exact ⟨n, hn, fun _ _ => hn2⟩
      · exact ⟨u, hu, fun h h' => absurd ⟨h, h'⟩ hP⟩
    choose g hg1 hg2 using hex
    obtain ⟨Z, hZY, hZm, hZi, hZs⟩ := cut V Y hm hf fun v P => ¬ T P ∧ |inner ℝ v (g P)| ≤ δ ^ (κ / 2)
    have hZf : ∀ v ∈ V, volume (Z v) ≠ ⊤ := fun v hv => measure_ne_top_of_subset (hZY v) (hf v hv)
    have hfl : ∀ P, ¬ T P → (P.filter fun v => ¬ T P ∧ |inner ℝ v (g P)| ≤ δ ^ (κ / 2)) =
        P.filter fun v => |inner ℝ v (g P)| ≤ δ ^ (κ / 2) := by
      intro P hP
      simp only [hP, not_false_eq_true, true_and]
    have hZmass : (∑ P ∈ S0, m P * P.card) / 8 ≤ ∑ v ∈ V, volume.real (Z v) := by
      have hZs' : ∑ v ∈ V, volume.real (Z v) = ∑ P ∈ S0,
          m P * ((P.filter fun v => ¬ T P ∧ |inner ℝ v (g P)| ≤ δ ^ (κ / 2)).card : ℝ) := by
        convert hZs
      rw [hZs']
      have k1 : ∑ P ∈ S0.filter (fun P => ¬ T P), m P * P.card ≤ ∑ P ∈ S0.filter (fun P => ¬ T P),
          4 * (m P * ((P.filter fun v => ¬ T P ∧ |inner ℝ v (g P)| ≤ δ ^ (κ / 2)).card : ℝ)) := by
        refine Finset.sum_le_sum fun P hP => ?_
        obtain ⟨hP0, hPT⟩ := Finset.mem_filter.mp hP
        rw [hfl P hPT]
        have := mul_le_mul_of_nonneg_left (hg2 P hP0 hPT) (hm0 P)
        linarith
      have k2 : ∑ P ∈ S0.filter (fun P => ¬ T P),
          4 * (m P * ((P.filter fun v => ¬ T P ∧ |inner ℝ v (g P)| ≤ δ ^ (κ / 2)).card : ℝ)) ≤
          ∑ P ∈ S0,
          4 * (m P * ((P.filter fun v => ¬ T P ∧ |inner ℝ v (g P)| ≤ δ ^ (κ / 2)).card : ℝ)) :=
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
    have key := G2 δ hδ hl2 u V a Z c (fun x => g (Classical.choose pat_ex V Y x)) hu hV hsep ha
      (fun v hv => ⟨hZm v hv, (hZY v).trans (hY v hv).2⟩)
      ((mass_real hZf _).mpr (by
        refine le_trans ?_ hZmass
        have : 0 ≤ (V.card : ℝ) * δ ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_right hη2 this
        linarith)) t1 t2 t3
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
              ↑((Classical.choose pat_ex V Y x).filter fun v => |inner ℝ v (g (Classical.choose pat_ex V Y x))| ≤ δ ^ (κ / 2)) := by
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
          have b3 : ({v | v ∈ V ∧ x ∈ Z v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) ≤
              ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) := by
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
          generalize (((Classical.choose pat_ex V Y x).filter fun v => |inner ℝ v (g (Classical.choose pat_ex V Y x))| ≤ δ ^ (κ / 2)).card : ℝ) = K
            at b2 ⊢
          have hK : 0 ≤ K := by
            have : (0 : ℝ) ≤ ((Classical.choose pat_ex V Y x).card : ℝ) := Nat.cast_nonneg _
            linarith
          calc _ ≤ δ ^ (-α) * ρ ^ θ * (4 * K) := mul_le_mul_of_nonneg_left b2 (by positivity)
            _ = (δ ^ (-α) * 4) * ρ ^ θ * K := by ring
            _ ≤ _ := by gcongr
        · have e : {v | v ∈ V ∧ x ∈ Z v ∧ ‖v - w‖ ≤ ρ} = ∅ :=
            Set.eq_empty_of_forall_notMem fun z hz => hx ⟨z, hz.1, hz.2.1⟩
          rw [e, Set.ncard_empty, Nat.cast_zero]
          have : 0 < δ ^ (-(α + α)) := Real.rpow_pos_of_pos hδ _
          positivity)
    exact key.trans (measure_mono (Set.iUnion₂_mono fun v _ => hZY v))

set_option maxHeartbeats 1000000 in
open Classical in
/-- One step below a critical exponent: narrow points use `H3`, broad points use `H2`. -/
theorem step (h1 : H1) (h2 : H2) (h3 : H3) (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hall : ∀ ε' : ℝ, ε < ε' → (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (u : (EuclideanSpace ℝ (Fin 3))) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (Y : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
      (c : ℕ → (EuclideanSpace ℝ (Fin 3)) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w →
        ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j) →
      (∀ j : ℕ, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤
        ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) → ENNReal.ofReal (δ ^ ε' * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v))) :
    ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < ε ∧ (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (u : (EuclideanSpace ℝ (Fin 3))) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (Y : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
      (c : ℕ → (EuclideanSpace ℝ (Fin 3)) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w →
        ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j) →
      (∀ j : ℕ, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤
        ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) → ENNReal.ofReal (δ ^ ε'' * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) := by
  obtain ⟨σ, hσ, hσ1, ε₁, hε₁, hε₁ε, h2'⟩ := h2 ε hε hε2 (fun ε' hε' => by
    obtain ⟨ζ, hζ, η, hη, d, hd, G⟩ := hall ε' hε'
    exact ⟨ζ, hζ, η, hη, d, hd, fun δ hδ hlt u V a Y c e1 e2 e3 e4 e5 e6 e7 e8 e9 _ =>
      G δ hδ hlt u V a Y c e1 e2 e3 e4 e5 e6 e7 e8 e9⟩)
  have hεp : ε < ε * (1 + σ / 8) := by nlinarith
  obtain ⟨ζ₃, hζ₃, η₃, hη₃, d₃, hd₃, G3⟩ := h3 (ε * (1 + σ / 8)) (by positivity) (by
    obtain ⟨ζ, hζ, η, hη, d, hd, G⟩ := hall _ hεp
    exact ⟨ζ, hζ, η, hη, d, hd, fun δ hδ hlt u V a Y c e1 e2 e3 e4 e5 e6 e7 e8 e9 _ =>
      G δ hδ hlt u V a Y c e1 e2 e3 e4 e5 e6 e7 e8 e9⟩) (σ / 2) (by linarith) (by linarith)
    ((1 - σ / 4) * ε) (by
      have : 0 < σ * ε := by positivity
      have : 0 < σ * σ * ε := by positivity
      nlinarith)
  have hα0 : 0 < σ / 2 * (η₃ / 4) := by positivity
  obtain ⟨ζ₄, hζ₄, η₄, hη₄, d₄, hd₄, G4⟩ := broad_of h1 ε₁ (η₃ / 4) (σ / 2 * (η₃ / 4)) hε₁ hα0
    (fun κ hκ => by
      have e : σ / 2 * (η₃ / 4) + σ / 2 * (η₃ / 4) = σ * (η₃ / 4) := by ring
      rw [e]
      exact regular ε₁ κ (η₃ / 4) (σ * (η₃ / 4)) (h2' κ hκ (η₃ / 4) (by linarith)))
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
  intro δ hδ hlt u V a Y c hu hV hsep ha hY hM t1 t2 t3
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hl3, hl4⟩, hl1, hl5, hl6⟩ := hlt
  have hδ1 : δ ≤ 1 := hl1.le
  obtain ⟨hf, hUf⟩ := fin_facts hδ hδ1 (fun v hv => (hV v hv).1) hY
  have hm : ∀ v ∈ V, MeasurableSet (Y v) := fun v hv => (hY v hv).1
  have hN : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
  have t3' : ∀ z : ℝ, min ζ₃ ζ₄ ≤ z → ∀ j : ℕ, ∀ v ∈ V, δ ^ z * ((1 / 2) ^ j / δ) ^ 2 ≤
        ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ) := by
    intro z hz j v hv
    refine le_trans ?_ (t3 j v hv)
    have := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hz
    gcongr
  rw [mass_real hf, mass_pat V Y hm hf] at hM
  set S0 : Finset (Finset (EuclideanSpace ℝ (Fin 3))) := V.powerset.filter fun P => P.Nonempty with hS0d
  let m : Finset (EuclideanSpace ℝ (Fin 3)) → ℝ := fun P => volume.real {x | Classical.choose pat_ex V Y x = P}
  have hm0 : ∀ P, 0 ≤ m P := fun P => measureReal_nonneg
  let B : Finset (EuclideanSpace ℝ (Fin 3)) → Prop := fun P => ∀ (w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
    ((P.filter fun v => ‖v - w‖ ≤ ρ).card : ℝ) ≤ δ ^ (-(σ / 2 * (η₃ / 4))) * ρ ^ (η₃ / 4) * (P.card : ℝ)
  have hex : ∀ P : Finset (EuclideanSpace ℝ (Fin 3)), ∃ (w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), ¬ B P → δ ≤ ρ ∧ ρ ≤ 1 ∧
      δ ^ (-(σ / 2 * (η₃ / 4))) * ρ ^ (η₃ / 4) * (P.card : ℝ) < ((P.filter fun v => ‖v - w‖ ≤ ρ).card : ℝ) := by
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
    have g4 : ((P.filter fun v => ‖v - q P‖ ≤ r P).card : ℝ) ≤ P.card := by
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
      ((P.filter fun v => ‖v - q P‖ ≤ r P).card : ℝ) := by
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
  obtain ⟨X, hXY, hXm, hXi, hXs⟩ := cut V Y hm hf fun v P => ¬ B P ∧ ‖v - q P‖ ≤ r P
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
        m P * ((P.filter fun v => ¬ B P ∧ ‖v - q P‖ ≤ r P).card : ℝ) := by
      convert hXs
    rw [hZs', hXs', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun P _ => ?_
    by_cases hP : B P
    · have e1 : (P.filter fun _ => B P) = P := Finset.filter_true_of_mem fun _ _ => hP
      rw [e1]
      have : 0 ≤ m P * ((P.filter fun v => ¬ B P ∧ ‖v - q P‖ ≤ r P).card : ℝ) :=
        mul_nonneg (hm0 P) (Nat.cast_nonneg _)
      exact le_add_of_nonneg_right this
    · have e2 : (P.filter fun v => ¬ B P ∧ ‖v - q P‖ ≤ r P) = P.filter fun v => ‖v - q P‖ ≤ r P := by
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
    have key := G4 δ hδ hl4 u V a Z c hu hV hsep ha
      (fun v hv => ⟨hZm v hv, (hZY v).trans (hY v hv).2⟩)
      ((mass_real hZf _).mpr (by
        refine le_trans ?_ hA
        have := mul_le_mul_of_nonneg_right k hNd
        have hM' : δ ^ η * (V.card : ℝ) * δ ^ 2 ≤ ∑ P ∈ S0, m P * P.card := hM
        linarith)) t1 t2 (t3' ζ₄ (min_le_right _ _))
      (by
        intro x w ρ hρ hρ1
        by_cases hx : ∃ v ∈ V, x ∈ Z v
        · obtain ⟨v, hv, hxv⟩ := hx
          obtain ⟨hxY, hxB⟩ := (hZi v hv x).mp hxv
          have e2 : {v | v ∈ V ∧ x ∈ Z v} = ↑(Classical.choose pat_ex V Y x) := by
            ext z
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_pat]
            exact ⟨fun h => ⟨h.1, hZY z h.2⟩, fun h => ⟨h.1, (hZi z h.1 x).mpr ⟨h.2, hxB⟩⟩⟩
          have e3 : {v | v ∈ V ∧ x ∈ Z v ∧ ‖v - w‖ ≤ ρ} =
              ↑((Classical.choose pat_ex V Y x).filter fun v => ‖v - w‖ ≤ ρ) := by
            ext z
            simp only [Set.mem_ofPred_eq, Finset.coe_filter, mem_pat]
            exact ⟨fun h => ⟨⟨h.1, hZY z h.2.1⟩, h.2.2⟩,
              fun h => ⟨h.1.1, (hZi z h.1.1 x).mpr ⟨h.1.2, hxB⟩, h.2⟩⟩
          rw [e2, e3, Set.ncard_coe_finset, Set.ncard_coe_finset]
          exact hxB w ρ hρ hρ1
        · have e : {v | v ∈ V ∧ x ∈ Z v ∧ ‖v - w‖ ≤ ρ} = ∅ :=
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
    have key := G3 δ hδ hl3 u V a X c hu hV hsep ha
      (fun v hv => ⟨hXm v hv, (hXY v).trans (hY v hv).2⟩)
      ((mass_real hXf _).mpr (by
        have := mul_le_mul_of_nonneg_right k hNd
        have hM' : δ ^ η * (V.card : ℝ) * δ ^ 2 ≤ ∑ P ∈ S0, m P * P.card := hM
        have k5 := mul_le_mul_of_nonneg_left hM' hD.le
        have k6 := mul_le_mul_of_nonneg_left hA.le hD.le
        linarith)) t1 t2 (t3' ζ₃ (min_le_left _ _))
      (by
        intro x v hv w hw hxv hxw
        obtain ⟨_, hB, h5⟩ := (hXi v hv x).mp hxv
        obtain ⟨_, _, h6⟩ := (hXi w hw x).mp hxw
        have h7 := hr12 _ hB
        have h8 := norm_sub_le_norm_sub_add_norm_sub v (q (Classical.choose pat_ex V Y x)) w
        rw [norm_sub_rev (q (Classical.choose pat_ex V Y x)) w] at h8
        linarith)
    exact bnd_mono hδ hδ1 (le_max_right _ _) hN
      (key.trans (measure_mono (Set.iUnion₂_mono fun v _ => hXY v)))

/-- The reduction. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 ε hε _ κ _ θ _ α _
  have hall := OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1.loc_all (fun ε => (∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ (u : (EuclideanSpace ℝ (Fin 3))) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (Y : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
      (c : ℕ → (EuclideanSpace ℝ (Fin 3)) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w →
        ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j) →
      (∀ j : ℕ, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤
        ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)))
    (by
      rintro ε ε' ⟨ζ, hζ, η, hη, d, hd, G⟩ hle
      refine ⟨ζ, hζ, η, hη, min d 1, lt_min hd one_pos, ?_⟩
      intro δ hδ hlt u V a Y c hu hV hsep ha hY hM t1 t2 t3
      exact bnd_mono hδ (hlt.trans_le (min_le_right _ _)).le hle (Nat.cast_nonneg _)
        (G δ hδ (hlt.trans_le (min_le_left _ _)) u V a Y c hu hV hsep ha hY hM t1 t2 t3))
    (fun ε hε => wolff h4 ε (by linarith))
    (OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1.split_half _ (wolff h4) (step h1 h2 h3)) ε hε
  obtain ⟨ζ, hζ, η, hη, d, hd, G⟩ := hall
  exact ⟨ζ, hζ, η, hη, d, hd, fun δ hδ hlt u V a Y c _ e1 e2 e3 e4 e5 e6 e7 e8 e9 _ _ _ _ =>
    G δ hδ hlt u V a Y c e1 e2 e3 e4 e5 e6 e7 e8 e9⟩

end OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
