import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @bigdegenenergy

/-!
Broad versus narrow split of the plany sticky case, by induction on the exponent

All statements use a tree form of stickiness: `c j v` is the cell of the tube `v` at scale
`(1/2)^j`. Cells are nested, a cell has diameter at most `(1/2)^j` in direction and position, and
it holds at least `δ^ζ ((1/2)^j/δ)^2` tubes. The shaded mass is large on average only, so that a
shading can be cut without a change of the family.

- `H1`: trilinear Kakeya with a power loss (Bennett-Carbery-Tao, Guth arXiv:1409.4683). It is the
  same statement as `H1` of the parent reduction. It is needed again, because the narrow step gives
  up the plane condition.
- `H2`: the broad plany sticky case (the open core, a part of Wang-Zahl arXiv:2210.09581). In
  addition to the parent hypotheses, a cap of radius `ρ` holds at most a share `δ^(-α) ρ^θ` of the
  directions through each point, at all scales `ρ` between `δ` and `1`.
- `H3`: the narrow step. If the directions through each point have diameter at most `2 δ^(1/2)`,
  then the cells of scale about `δ^(1/2)` have essentially disjoint unions, and the anisotropic
  dilation of one cell is a sticky family at scale about `δ^(1/2)`. So the loss `δ^ε` becomes
  about `δ^(ε/2)`.
- `main`: a point is broad, or a cap of radius at most `δ^(1/2)` holds a share `δ^θ` of its
  directions. The transversal broad points are handled by `H1`, the plany broad points by `H2`, the
  narrow points by `H3`. This improves the loss exponent `ε` to `3ε/4`. The iteration starts at the
  trivial exponent `4`.
-/

namespace OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open MeasureTheory Metric Module
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1 (tube_vol count pat_ex mem_pat meas_pat
  fam_vol plane_exists peel_cells cl_ex cl_eq near_of_floor cells_le small_pow interp tri_sum
  cut_mass fin_arithA)
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1 (log_absorb)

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

/-- Broad plany sticky case (the open core). The tubes are organised in a tree of cells `c j`
(fat tubes of width `(1/2)^j`), each cell has almost maximal size, the shaded mass is large on
average, the directions through each point lie within `δ ^ κ` of a plane, and they are broad:
a cap of radius `ρ` holds at most a share `δ^(-α) ρ^θ` of them, at every scale `ρ`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ κ : ℝ, 0 < κ → ∀ θ : ℝ, 0 < θ → ∀ α : ℝ, 0 < α →
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : (EuclideanSpace ℝ (Fin 3))) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (Y : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
      (c : ℕ → (EuclideanSpace ℝ (Fin 3)) → ((Fin 3 → ℤ) × (Fin 3 → ℤ)))
      (n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))),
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
      Measurable n → (∀ x, ‖n x‖ = 1) →
      (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v (n x)| ≤ δ ^ κ) →
      (∀ (x w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) ≤
          δ ^ (-α) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)

/-- Self-improvement for narrow families by rescaling: `Q ε b` is the averaged sticky estimate with
loss `δ ^ ε`, where `b` says if the directions through each point must have diameter at most
`2 δ^(1/2)`. If the estimate holds for all families with loss `δ ^ ε`, then it holds for the
narrow families with every loss exponent above `ε / 2`. -/
def H3 : Prop :=
  let Q : ℝ → Prop → Prop := fun ε b =>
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
      (b → ∀ x : (EuclideanSpace ℝ (Fin 3)), ∀ v ∈ V, ∀ w ∈ V, x ∈ Y v → x ∈ Y w →
        ‖v - w‖ ≤ 2 * δ ^ (1 / 2 : ℝ)) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)
  ∀ ε : ℝ, 0 < ε → Q ε False → ∀ ε₁ : ℝ, ε / 2 < ε₁ → Q ε₁ True

theorem bnd_mono {δ ε ε' n : ℝ} {m : ENNReal} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : ε ≤ ε') (hn : 0 ≤ n)
    (H : ENNReal.ofReal (δ ^ ε * n * δ ^ 2) ≤ m) : ENNReal.ofReal (δ ^ ε' * n * δ ^ 2) ≤ m := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) H
  have := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 h
  gcongr

theorem mass_real {V : Finset (EuclideanSpace ℝ (Fin 3))} {Y : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))} (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (x : ℝ) :
    ENNReal.ofReal x ≤ ∑ v ∈ V, volume (Y v) ↔ x ≤ ∑ v ∈ V, volume.real (Y v) := by
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.sum_ne_top.mpr hf), ENNReal.toReal_sum hf]
  rfl

open Classical in
/-- Cutting the shadings by a condition on the direction and on the pattern of the point. -/
theorem cut (V : Finset (EuclideanSpace ℝ (Fin 3))) (Y : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (G : (EuclideanSpace ℝ (Fin 3)) → Finset (EuclideanSpace ℝ (Fin 3)) → Prop) :
    ∃ Z : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)), (∀ v, Z v ⊆ Y v) ∧ (∀ v ∈ V, MeasurableSet (Z v)) ∧
      (∀ v ∈ V, ∀ x, x ∈ Z v ↔ x ∈ Y v ∧ G v (Classical.choose pat_ex V Y x)) ∧
      ∑ v ∈ V, volume.real (Z v) = ∑ P ∈ V.powerset.filter (fun P => P.Nonempty),
        volume.real {x | Classical.choose pat_ex V Y x = P} * ((P.filter fun v => G v P).card : ℝ) := by
  obtain ⟨S0, hd⟩ : ∃ S0 : Finset (Finset (EuclideanSpace ℝ (Fin 3))), S0 = V.powerset.filter (fun P => P.Nonempty) :=
    ⟨_, rfl⟩
  rw [← hd]
  have hS0 : ∀ P ∈ S0, P.Nonempty := fun P hP => by
    rw [hd] at hP; exact (Finset.mem_filter.mp hP).2
  have hS0V : ∀ P ∈ S0, P ⊆ V := fun P hP => by
    rw [hd] at hP; exact Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
  have hin : ∀ P : Finset (EuclideanSpace ℝ (Fin 3)), P ⊆ V → P.Nonempty → P ∈ S0 := fun P h1 h2 => by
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
theorem mass_pat (V : Finset (EuclideanSpace ℝ (Fin 3))) (Y : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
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

theorem fin_facts {V : Finset (EuclideanSpace ℝ (Fin 3))} {a : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} {Y : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hV : ∀ v ∈ V, ‖v‖ = 1)
    (hY : ∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v))) :
    (∀ v ∈ V, volume (Y v) ≠ ⊤) ∧ volume (⋃ v ∈ V, Y v) ≠ ⊤ := by
  have hf : ∀ v ∈ V, volume (Y v) ≠ ⊤ := fun v hv =>
    (((measure_mono (hY v hv).2).trans (tube_vol (a v) v (hV v hv) hδ hδ1)).trans_lt
      ENNReal.ofReal_lt_top).ne
  exact ⟨hf, ((measure_biUnion_finset_le V Y).trans_lt (ENNReal.sum_lt_top.mpr fun v hv =>
      (hf v hv).lt_top)).ne⟩

theorem card_25 {u : (EuclideanSpace ℝ (Fin 3))} {V : Finset (EuclideanSpace ℝ (Fin 3))} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hu : ‖u‖ = 1)
    (hV : ∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ))
    (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) : δ ^ 2 * (V.card : ℝ) ≤ 25 := by
  classical
  have c1 := count u V hu hδ hV hsep u 1 hδ1
  have c2 : V.filter (fun w => ‖u - w‖ < 1) = V := by
    refine Finset.filter_true_of_mem fun w hw => ?_
    have := (hV w hw).2
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at this
    linarith
  rw [c2, div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)] at c1
  linarith

set_option maxHeartbeats 1000000 in
open Classical in
/-- The broad case without a plane condition: the transversal points are handled by `H1`. -/
theorem broad_of (h1 : H1) (h2 : H2) (ε θ α : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hθ : 0 < θ)
    (hα : 0 < α) :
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
  obtain ⟨ζ, hζ, η₂, hη₂, d₂, hd₂, G2⟩ := h2 ε hε hε2 (κ / 2) (by linarith) θ hθ (α + α)
    (by linarith)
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
/-- One step of the induction on the exponent: narrow points use `H3`, broad points `broad_of`. -/
theorem step (h1 : H1) (h2 : H2) (h3 : H3) (ε : ℝ) (hε : 0 < ε)
    (hQ : ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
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
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) :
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
      ENNReal.ofReal (δ ^ (3 / 4 * ε) * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v) := by
  have hQ' : ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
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
      (False → ∀ x : (EuclideanSpace ℝ (Fin 3)), ∀ v ∈ V, ∀ w ∈ V, x ∈ Y v → x ∈ Y w →
        ‖v - w‖ ≤ 2 * δ ^ (1 / 2 : ℝ)) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v) := by
    obtain ⟨ζ, hζ, η, hη, d, hd, G⟩ := hQ
    exact ⟨ζ, hζ, η, hη, d, hd, fun δ hδ hlt u V a Y c e1 e2 e3 e4 e5 e6 e7 e8 e9 _ =>
      G δ hδ hlt u V a Y c e1 e2 e3 e4 e5 e6 e7 e8 e9⟩
  obtain ⟨ζ₃, hζ₃, η₃, hη₃, d₃, hd₃, G3⟩ := h3 ε hε hQ' (5 / 8 * ε) (by linarith)
  obtain ⟨ζ₄, hζ₄, η₄, hη₄, d₄, hd₄, G4⟩ := broad_of h1 h2 (min (5 / 8 * ε) (1 / 2)) (η₃ / 4) (η₃ / 8)
    (lt_min (by linarith) (by norm_num)) (min_le_right _ _) (by linarith) (by linarith)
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
    ((P.filter fun v => ‖v - w‖ ≤ ρ).card : ℝ) ≤ δ ^ (-(η₃ / 8)) * ρ ^ (η₃ / 4) * (P.card : ℝ)
  have hex : ∀ P : Finset (EuclideanSpace ℝ (Fin 3)), ∃ (w : (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), ¬ B P → δ ≤ ρ ∧ ρ ≤ 1 ∧
      δ ^ (-(η₃ / 8)) * ρ ^ (η₃ / 4) * (P.card : ℝ) < ((P.filter fun v => ‖v - w‖ ≤ ρ).card : ℝ) := by
    intro P
    by_cases hP : B P
    · exact ⟨0, 0, fun h => absurd hP h⟩
    · have hP' := hP
      simp only [B] at hP'
      push Not at hP'
      obtain ⟨w, ρ, h1, h2, h3⟩ := hP'
      exact ⟨w, ρ, fun _ => ⟨h1, h2, h3⟩⟩
  choose q r hqr using hex
  have hr12 : ∀ P, ¬ B P → r P ≤ δ ^ (1 / 2 : ℝ) := by
    intro P hP
    obtain ⟨g1, g2, g3⟩ := hqr P hP
    have g4 : ((P.filter fun v => ‖v - q P‖ ≤ r P).card : ℝ) ≤ P.card := by
      exact_mod_cast Finset.card_filter_le _ _
    have hP0 : (0 : ℝ) < P.card := by
      rcases (Nat.cast_nonneg (α := ℝ) P.card).eq_or_lt with h | h
      · rw [← h] at g3 g4
        linarith
      · exact h
    have g5 : δ ^ (-(η₃ / 8)) * r P ^ (η₃ / 4) < 1 := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.mp hcon) hP0.le
      linarith
    rw [Real.rpow_neg hδ.le, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos hδ _), mul_one] at g5
    have g6 : δ ^ (η₃ / 8) = (δ ^ (1 / 2 : ℝ)) ^ (η₃ / 4) := by
      rw [← Real.rpow_mul hδ.le]; congr 1; ring
    rw [g6] at g5
    exact ((Real.rpow_lt_rpow_iff (hδ.le.trans g1) (Real.rpow_nonneg hδ.le _)
      (by linarith)).mp g5).le
  have hshare : ∀ P, ¬ B P → δ ^ (η₃ / 4) * (P.card : ℝ) ≤
      ((P.filter fun v => ‖v - q P‖ ≤ r P).card : ℝ) := by
    intro P hP
    obtain ⟨g1, g2, g3⟩ := hqr P hP
    refine le_trans ?_ g3.le
    have k1 : δ ^ (η₃ / 4) ≤ r P ^ (η₃ / 4) := Real.rpow_le_rpow hδ.le g1 (by linarith)
    have k2 : 1 ≤ δ ^ (-(η₃ / 8)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
    have k3 : δ ^ (η₃ / 4) ≤ δ ^ (-(η₃ / 8)) * r P ^ (η₃ / 4) := by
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
          have h1 : 0 < δ ^ (-(η₃ / 8)) := Real.rpow_pos_of_pos hδ _
          have h2 : 0 ≤ ρ ^ (η₃ / 4) := Real.rpow_nonneg (hδ.le.trans hρ) _
          positivity)
    exact bnd_mono hδ hδ1 ((min_le_left _ _).trans (by linarith)) hN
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
        intro _ x v hv w hw hxv hxw
        obtain ⟨_, hB, h5⟩ := (hXi v hv x).mp hxv
        obtain ⟨_, _, h6⟩ := (hXi w hw x).mp hxw
        have h7 := hr12 _ hB
        have h8 := norm_sub_le_norm_sub_add_norm_sub v (q (Classical.choose pat_ex V Y x)) w
        rw [norm_sub_rev (q (Classical.choose pat_ex V Y x)) w] at h8
        linarith)
    exact bnd_mono hδ hδ1 (by linarith) hN
      (key.trans (measure_mono (Set.iUnion₂_mono fun v _ => hXY v)))

/-- Trivial start of the induction. -/
theorem base :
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
      ENNReal.ofReal (δ ^ (4 : ℝ) * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v) := by
  refine ⟨1, one_pos, 1, one_pos, 1 / 25, by norm_num, ?_⟩
  intro δ hδ hlt u V a Y c hu hV hsep ha hY hM _ _ _
  have hδ1 : δ ≤ 1 := by linarith
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · simp
  obtain ⟨hf, hUf⟩ := fin_facts hδ hδ1 (fun v hv => (hV v hv).1) hY
  rw [mass_real hf] at hM
  obtain ⟨v, hv, hle⟩ : ∃ v ∈ V, δ ^ (1 : ℝ) * δ ^ 2 ≤ volume.real (Y v) := by
    refine Finset.exists_le_of_sum_le hVne ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have h25 := card_25 hδ hδ1 hu hV hsep
  refine (ENNReal.ofReal_le_iff_le_toReal hUf).mpr ?_
  have h1 : volume.real (Y v) ≤ volume.real (⋃ v ∈ V, Y v) :=
    measureReal_mono (Set.subset_biUnion_of_mem (u := fun v => Y v) hv) hUf
  refine le_trans ?_ h1
  refine le_trans ?_ hle
  have e : δ ^ (4 : ℝ) = δ ^ 4 := by exact_mod_cast Real.rpow_natCast δ 4
  rw [e, Real.rpow_one]
  have h3 : 0 < δ ^ 3 := by positivity
  calc δ ^ 4 * (V.card : ℝ) * δ ^ 2 = δ ^ 3 * δ * (δ ^ 2 * V.card) := by ring
    _ ≤ δ ^ 3 * δ * 25 := by gcongr
    _ ≤ δ ^ 3 * 1 := by nlinarith
    _ = _ := by ring

theorem iterate (Q : ℝ → Prop) (h4 : Q 4) (hs : ∀ ε, 0 < ε → Q ε → Q (3 / 4 * ε))
    (hm : ∀ ε ε', ε ≤ ε' → Q ε → Q ε') (ε : ℝ) (hε : 0 < ε) : Q ε := by
  have h : ∀ n : ℕ, Q ((3 / 4) ^ n * 4) := by
    intro n
    induction n with
    | zero => simpa using h4
    | succ n ih =>
      have := hs _ (by positivity) ih
      rwa [← mul_assoc, ← pow_succ'] at this
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by linarith) (show (3 / 4 : ℝ) < 1 by norm_num)
  exact hm _ _ (by linarith) (h n)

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
/-- A sticky family contains half of its tubes in a tree of cells of almost maximal size. -/
theorem to_cells {δ ζ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hζ : 0 < ζ)
    (hlog : δ ^ (ζ / 4) * (4 * (Real.logb 2 (1 / δ) + 1)) ≤ 1)
    (hsm : δ ^ (ζ / 4) * 10 ^ 8 ≤ 1) (V : Finset (EuclideanSpace ℝ (Fin 3))) (a : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
    (hV : ∀ v ∈ V, ∀ j : ℕ, δ ≤ (1 / 2 : ℝ) ^ j → δ ^ (ζ / 4) * ((1 / 2) ^ j / δ) ^ 2 ≤
      ((V.filter fun w => ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j).card : ℝ)) :
    ∃ C ⊆ V, (V.card : ℝ) ≤ 2 * C.card ∧ ∃ c : ℕ → (EuclideanSpace ℝ (Fin 3)) → ((Fin 3 → ℤ) × (Fin 3 → ℤ)),
      (∀ j : ℕ, ∀ v ∈ C, ∀ w ∈ C, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j : ℕ, ∀ v ∈ C, ∀ w ∈ C, c j v = c j w →
        ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j) ∧
      (∀ j : ℕ, ∀ v ∈ C, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤
        ({w | w ∈ C ∧ c j w = c j v}.ncard : ℝ)) := by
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
  let c : ℕ → (EuclideanSpace ℝ (Fin 3)) → ((Fin 3 → ℤ) × (Fin 3 → ℤ)) := fun j => Classical.choose cl_ex a ((1 / 2 : ℝ) ^ j)
  obtain ⟨C, hCW, hCs, hCc⟩ := peel_cells S (fun j v w => c j w = c j v) c
    (fun j _ x y hxy => hxy.symm)
    (fun j => δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2) (fun j => by positivity) V
  refine ⟨C, hCW, ?_, c, ?_, ?_, ?_⟩
  · set p := δ ^ (ζ / 4) with hp
    have hp0 : 0 < p := Real.rpow_pos_of_pos hδ _
    have hpz : δ ^ ζ = p * (p * p * p) := by
      rw [hp, ← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
      congr 1
      ring
    have hN : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
    have hterm : ∀ j ∈ S, ((V.image (c j)).card : ℝ) *
        (δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2) ≤ 15625 * V.card * (p * p * p) := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have h1 := cells_le V a (r := (1 / 2 : ℝ) ^ j) (by positivity) fun v hv => hV v hv j hj'
      calc _ = ((V.image (c j)).card : ℝ) * (p * ((1 / 2) ^ j / δ) ^ 2)
            * (p * p * p) := by rw [hpz]; ring
        _ ≤ _ := by gcongr
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hSp : p * S.card ≤ 1 := by
      have : p * S.card ≤ p * (4 * (Real.logb 2 (1 / δ) + 1)) := by
        gcongr
        linarith
      linarith
    have hp1 : p ≤ 1 := by linarith
    have hfin : (S.card : ℝ) * (15625 * V.card * (p * p * p)) ≤ V.card / 2 := by
      have e : (S.card : ℝ) * (15625 * V.card * (p * p * p)) =
          (p * S.card) * ((p * 10 ^ 8) * (p * V.card)) * (15625 / 10 ^ 8) := by ring
      have h3 : (p * 10 ^ 8) * (p * V.card) ≤ 1 * (1 * V.card) := by gcongr
      have h4 : (p * S.card) * ((p * 10 ^ 8) * (p * V.card)) ≤ 1 * (1 * (1 * V.card)) := by
        gcongr
      rw [e]
      linarith
    have hCc' := hCc.trans (add_le_add_right (hsum.trans hfin) _)
    linarith
  · intro j v _ w _ h
    simp only [c, cl_eq, pow_succ] at h ⊢
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hp : (0 : ℝ) < (1 / 2) ^ j := by positivity
    exact Prod.ext (funext fun i => floor_half hp (congrFun h1 i))
      (funext fun i => floor_half hp (congrFun h2 i))
  · intro j v _ w _ h
    simp only [c, cl_eq] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact ⟨near_of_floor (by positivity) fun i => congrFun h1 i,
      near_of_floor (by positivity) fun i => congrFun h2 i⟩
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
      have h4 : δ ^ ζ ≤ 1 := Real.rpow_le_one hδ.le hδ1 hζ.le
      calc _ ≤ (1 : ℝ) * 1 := by gcongr
        _ = 1 := one_mul 1

open Classical in
/-- The reduction. -/
theorem main : H1 → H2 → H3 → OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 ε hε _ κ _
  have hall := iterate (fun ε => ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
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
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) base (step h1 h2 h3) (by
    rintro ε ε' hle ⟨ζ, hζ, η, hη, d, hd, G⟩
    refine ⟨ζ, hζ, η, hη, min d 1, lt_min hd one_pos, ?_⟩
    intro δ hδ hlt u V a Y c hu hV hsep ha hY hM t1 t2 t3
    exact bnd_mono hδ (hlt.trans_le (min_le_right _ _)).le hle (Nat.cast_nonneg _)
      (G δ hδ (hlt.trans_le (min_le_left _ _)) u V a Y c hu hV hsep ha hY hM t1 t2 t3))
    (ε / 2) (half_pos hε)
  obtain ⟨ζ, hζ, η, hη, d, hd, G⟩ := hall
  obtain ⟨d₃, hd₃, hd₃1, G3⟩ := log_absorb (ζ / 4) (by linarith)
  obtain ⟨d₄, hd₄, G4⟩ := small_pow (c := ζ / 4) (K := 10 ^ 8) (by linarith) (by norm_num)
  obtain ⟨d₅, hd₅, G5⟩ := small_pow (c := ε / 2) (K := 2) (by linarith) (by norm_num)
  refine ⟨ζ / 4, by linarith, η, hη, min (min d d₃) (min d₄ d₅),
    lt_min (lt_min hd hd₃) (lt_min hd₄ hd₅), ?_⟩
  intro δ hδ hlt u V a Y n hu hV hsep ha hY hst _ _ _
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hl1, hl3⟩, hl4, hl5⟩ := hlt
  have hδ1 : δ ≤ 1 := (hl3.trans_le hd₃1).le
  obtain ⟨C, hCV, hCc, c, t1, t2, t3⟩ := to_cells hδ hδ1 hζ (G3 δ hδ hl3) (G4 δ hδ hl4) V a
    (fun v hv j hj => by
      have := hst v hv j hj
      rwa [← Finset.coe_filter, Set.ncard_coe_finset] at this)
  have key := G δ hδ hl1 u C a Y c hu (fun v hv => hV v (hCV hv))
    (fun v hv w hw => hsep v (hCV hv) w (hCV hw)) (fun v hv => ha v (hCV hv))
    (fun v hv => ⟨(hY v (hCV hv)).1, (hY v (hCV hv)).2.1⟩)
    (by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun v hv => (hY v (hCV hv)).2.2)
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      ring) t1 t2 t3
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (key.trans (measure_mono (Set.biUnion_subset_biUnion_left hCV)))
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have e : δ ^ ε = δ ^ (ε / 2) * δ ^ (ε / 2) := by rw [← Real.rpow_add hδ, add_halves]
  have hp : 0 < δ ^ (ε / 2) := Real.rpow_pos_of_pos hδ _
  have q := G5 δ hδ hl5
  rw [e]
  calc δ ^ (ε / 2) * δ ^ (ε / 2) * (V.card : ℝ) ≤ δ ^ (ε / 2) * δ ^ (ε / 2) * (2 * C.card) := by gcongr
    _ = δ ^ (ε / 2) * C.card * (δ ^ (ε / 2) * 2) := by ring
    _ ≤ δ ^ (ε / 2) * C.card * 1 := by gcongr
    _ = _ := mul_one _

end OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
