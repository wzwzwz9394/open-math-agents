import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
Sticky / multiscale / full-cardinality split of the last exponent step (Wang-Zahl, arXiv:2502.17655)

The parent step asks for one exponent gain for Katz-Tao convex families of tubes, for an exponent in
`(0, 1/2]`. This file follows the structure of the proof of Proposition 1.7 of the paper.
`F` says that a family obeys the Katz-Tao convex condition and is dense, with error `ζ`. `B` is the volume
bound. Families in `H1` and `H2` have almost full cardinality `δ ^ (-2 + ζ)`. (Then they also obey the Frostman slab condition with a small error.)
`St` is the Katz-Tao convex condition at every scale (Definition 5.1 of the paper).

- `H1`: sticky Kakeya for tubes that obey the Katz-Tao convex condition at every scale, all exponents
  (the theorem of Section 5 of the paper, which rests on the earlier sticky papers arXiv:2210.09581 and
  arXiv:2401.12337). There is no induction hypothesis on the exponent.
- `H2`: the multiscale dichotomy (Section 6 of the paper): if all exponents above `ε` are known, then a
  family of almost full cardinality has a larger union by a power `δ ^ (-α)`, or a large subfamily is sticky.
  This is the new deep part of the paper.
- `H3`: passage from full cardinality to all families (random translates and subadditivity). Elementary.
- `main`: applies the dichotomy with the error that `H1` accepts, then removes the cardinality condition.
-/

namespace OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open MeasureTheory Metric

/-- Sticky Kakeya for Katz-Tao convex families at every scale, full cardinality. -/
def H1 : Prop :=
  let X := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let U (ρ : ℝ) (t : X) : Set (EuclideanSpace ℝ (Fin 3)) := thickening ρ (affineSegment ℝ t.1 (t.1 + t.2))
  let KT (ζ δ ρ : ℝ) (S : Finset X) : Prop :=
    ∀ (p : EuclideanSpace ℝ (Fin 3)) (K : Set _), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      ENNReal.ofReal (({t | t ∈ S ∧ ∀ x ∈ U ρ t, x - p ∈ K}.ncard : ℝ) * ρ ^ 2)
        ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K
  let F (ζ δ r : ℝ) (T : Finset X) (Y : X → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
    (∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ ∀ t ∈ T, ‖t.2‖ = 1 ∧ t.2 ∈ closedBall u (1 / 10 : ℝ) ∧ t.1 ∈ closedBall 0 r) ∧
    (∀ t ∈ T, MeasurableSet (Y t) ∧ Y t ⊆ U δ t) ∧ KT ζ δ δ T ∧
    ENNReal.ofReal (δ ^ ζ * (T.card : ℝ) * δ ^ 2) ≤ ∑ t ∈ T, volume (Y t)
  let B (ε δ : ℝ) (T : Finset X) (Y : X → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
    ENNReal.ofReal (δ ^ ε * (T.card : ℝ) * δ ^ 2) ≤ volume (⋃ t ∈ T, Y t)
  let St (ζ δ : ℝ) (T : Finset X) : Prop :=
    ∀ r : ℝ, δ ≤ r → r ≤ 1 → ∃ ρ : ℝ, r ≤ ρ ∧ ρ ≤ δ ^ (-ζ) * r ∧
      ∃ (S : Finset X) (c : X → X), KT ζ δ ρ S ∧
        (∀ t ∈ T, c t ∈ S ∧ U δ t ⊆ U ρ (c t)) ∧
        ∀ s ∈ S, ‖s.2‖ = 1 ∧ δ ^ ζ * (T.card : ℝ) ≤ ({t | t ∈ T ∧ c t = s}.ncard : ℝ) * S.card ∧
          ({t | t ∈ T ∧ c t = s}.ncard : ℝ) * S.card ≤ δ ^ (-ζ) * T.card
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ ζ : ℝ, 0 < ζ → ζ ≤ η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ T Y,
      F ζ δ 3 T Y → δ ^ ζ ≤ (T.card : ℝ) * δ ^ 2 → St ζ δ T → B ε δ T Y

/-- Multiscale dichotomy: a power gain or a large sticky subfamily (deep part). -/
def H2 : Prop :=
  let X := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let U (ρ : ℝ) (t : X) : Set (EuclideanSpace ℝ (Fin 3)) := thickening ρ (affineSegment ℝ t.1 (t.1 + t.2))
  let KT (ζ δ ρ : ℝ) (S : Finset X) : Prop :=
    ∀ (p : EuclideanSpace ℝ (Fin 3)) (K : Set _), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      ENNReal.ofReal (({t | t ∈ S ∧ ∀ x ∈ U ρ t, x - p ∈ K}.ncard : ℝ) * ρ ^ 2)
        ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K
  let F (ζ δ r : ℝ) (T : Finset X) (Y : X → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
    (∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ ∀ t ∈ T, ‖t.2‖ = 1 ∧ t.2 ∈ closedBall u (1 / 10 : ℝ) ∧ t.1 ∈ closedBall 0 r) ∧
    (∀ t ∈ T, MeasurableSet (Y t) ∧ Y t ⊆ U δ t) ∧ KT ζ δ δ T ∧
    ENNReal.ofReal (δ ^ ζ * (T.card : ℝ) * δ ^ 2) ≤ ∑ t ∈ T, volume (Y t)
  let B (ε δ : ℝ) (T : Finset X) (Y : X → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
    ENNReal.ofReal (δ ^ ε * (T.card : ℝ) * δ ^ 2) ≤ volume (⋃ t ∈ T, Y t)
  let St (ζ δ : ℝ) (T : Finset X) : Prop :=
    ∀ r : ℝ, δ ≤ r → r ≤ 1 → ∃ ρ : ℝ, r ≤ ρ ∧ ρ ≤ δ ^ (-ζ) * r ∧
      ∃ (S : Finset X) (c : X → X), KT ζ δ ρ S ∧
        (∀ t ∈ T, c t ∈ S ∧ U δ t ⊆ U ρ (c t)) ∧
        ∀ s ∈ S, ‖s.2‖ = 1 ∧ δ ^ ζ * (T.card : ℝ) ≤ ({t | t ∈ T ∧ c t = s}.ncard : ℝ) * S.card ∧
          ({t | t ∈ T ∧ c t = s}.ncard : ℝ) * S.card ≤ δ ^ (-ζ) * T.card
  let P (ε : ℝ) : Prop := ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ T Y, F η δ 2 T Y → B ε δ T Y
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ ε' : ℝ, ε < ε' → P ε') →
    ∀ ζ : ℝ, 0 < ζ → ∃ α : ℝ, 0 < α ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ T Y, F η δ 3 T Y → δ ^ η ≤ (T.card : ℝ) * δ ^ 2 →
      B (ε - α) δ T Y ∨ ∃ T' Y', T' ⊆ T ∧ (∀ t, Y' t ⊆ Y t) ∧ F ζ δ 3 T' Y' ∧
        δ ^ ζ ≤ (T'.card : ℝ) * δ ^ 2 ∧ St ζ δ T' ∧ δ ^ ζ * (T.card : ℝ) ≤ T'.card

/-- Full cardinality is enough: the estimate for almost full families gives the estimate for all. -/
def H3 : Prop :=
  let X := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  let U (ρ : ℝ) (t : X) : Set (EuclideanSpace ℝ (Fin 3)) := thickening ρ (affineSegment ℝ t.1 (t.1 + t.2))
  let KT (ζ δ ρ : ℝ) (S : Finset X) : Prop :=
    ∀ (p : EuclideanSpace ℝ (Fin 3)) (K : Set _), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      ENNReal.ofReal (({t | t ∈ S ∧ ∀ x ∈ U ρ t, x - p ∈ K}.ncard : ℝ) * ρ ^ 2)
        ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K
  let F (ζ δ r : ℝ) (T : Finset X) (Y : X → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
    (∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ ∀ t ∈ T, ‖t.2‖ = 1 ∧ t.2 ∈ closedBall u (1 / 10 : ℝ) ∧ t.1 ∈ closedBall 0 r) ∧
    (∀ t ∈ T, MeasurableSet (Y t) ∧ Y t ⊆ U δ t) ∧ KT ζ δ δ T ∧
    ENNReal.ofReal (δ ^ ζ * (T.card : ℝ) * δ ^ 2) ≤ ∑ t ∈ T, volume (Y t)
  let B (ε δ : ℝ) (T : Finset X) (Y : X → Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
    ENNReal.ofReal (δ ^ ε * (T.card : ℝ) * δ ^ 2) ≤ volume (⋃ t ∈ T, Y t)
  let P (ε : ℝ) : Prop := ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ T Y, F η δ 2 T Y → B ε δ T Y
  ∀ ε : ℝ, 0 < ε → (∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ T Y, F η δ 3 T Y → δ ^ η ≤ (T.card : ℝ) * δ ^ 2 → B ε δ T Y) →
    ∀ ε' : ℝ, ε < ε' → P ε'

theorem main : H1 → H2 → H3 → OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 ε hε hle h
  obtain ⟨η₁, hη₁, A⟩ := h1 (ε / 4) (by linarith)
  have hz : 0 < min η₁ (ε / 4) := lt_min hη₁ (by linarith)
  obtain ⟨d₁, hd₁, A⟩ := A _ hz (min_le_left _ _)
  obtain ⟨α, hα, η, hη, d₂, hd₂, B⟩ := h2 ε hε hle (by
    intro ε' he
    obtain ⟨η, hη, d, hd, G⟩ := h ε' he
    refine ⟨η, hη, d, hd, fun δ hδ hlt T Y hF => ?_⟩
    obtain ⟨⟨u, hu, g1⟩, g2, g3, g4⟩ := hF
    exact G δ hδ hlt u T Y hu g1 g2 g3 g4) _ hz
  have he1 : ε / 2 ≤ max (ε - α) (ε / 2) := le_max_right _ _
  have he2 : ε - α ≤ max (ε - α) (ε / 2) := le_max_left _ _
  have he3 : max (ε - α) (ε / 2) < ε := max_lt (by linarith) (by linarith)
  have hzle : min η₁ (ε / 4) ≤ ε / 4 := min_le_right _ _
  generalize max (ε - α) (ε / 2) = e at he1 he2 he3
  generalize min η₁ (ε / 4) = ζ at hz A B hzle
  obtain ⟨η', hη', d, hd, G⟩ := h3 e (by linarith) (by
    refine ⟨η, hη, min (min d₁ d₂) 1, by positivity, ?_⟩
    intro δ hδ hlt T Y hG hful
    simp only [lt_min_iff] at hlt
    obtain ⟨⟨hl1, hl2⟩, hl3⟩ := hlt
    rcases B δ hδ hl2 T Y hG hful with hA | ⟨T', Y', hT, hY, hG', hful', hS, hc⟩
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hA
      have := Real.rpow_le_rpow_of_exponent_ge hδ hl3.le he2
      gcongr
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((A δ hδ hl1 T' Y' hG' hful' hS).trans (measure_mono ?_))
      · have h4 : δ ^ e ≤ δ ^ (ε / 4) * δ ^ ζ := by
          rw [← Real.rpow_add hδ]
          exact Real.rpow_le_rpow_of_exponent_ge hδ hl3.le (by linarith)
        calc δ ^ e * (T.card : ℝ) * δ ^ 2 ≤ δ ^ (ε / 4) * δ ^ ζ * (T.card : ℝ) * δ ^ 2 := by gcongr
          _ = δ ^ (ε / 4) * (δ ^ ζ * (T.card : ℝ)) * δ ^ 2 := by ring
          _ ≤ δ ^ (ε / 4) * (T'.card : ℝ) * δ ^ 2 := by gcongr
      · exact Set.iUnion₂_subset fun t ht =>
          (hY t).trans (Set.subset_biUnion_of_mem (u := Y) (hT ht))) ((e + ε) / 2) (by linarith)
  exact ⟨(e + ε) / 2, by linarith, by linarith, η', hη', d, hd,
    fun δ hδ hlt u T Y hu g1 g2 g3 g4 => G δ hδ hlt T Y ⟨⟨u, hu, g1⟩, g2, g3, g4⟩⟩

end OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
