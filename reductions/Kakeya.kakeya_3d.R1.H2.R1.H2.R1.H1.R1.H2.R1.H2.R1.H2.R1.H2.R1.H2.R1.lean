import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
Change of the induction class: from direction-separated tubes to Katz-Tao convex families

The parent statement improves an estimate for tubes with `δ`-separated directions. This class is not
stable under the multiscale steps of Wang-Zahl, arXiv:2502.17655: the coarse tubes of a non-sticky
family can repeat a direction many times. The class used in that paper is stable. It is the class of
families of tubes for which a convex set `W` contains at most `δ ^ (-η) * |W| / δ ^ 2` tubes. Here the
convex sets are the translates `p + K` of symmetric convex sets `K`; this is the same condition up to
an absolute constant. A tube is given by the pair (base point, direction).

- `H1`: the classical L2 (Cordoba) estimate for this class, all exponents above `1`.
- `H2`: one step of exponent improvement in this class, for an exponent in `(0, 1]`. This is the
  remaining open core. With `H1` it is equivalent to the tube theorem of Wang-Zahl.
- `H3`: a family with `δ`-separated directions is in the class, with an absolute constant.
- `main`: the infimum of the good exponents is `0` by `H1` and `H2`; `H3` transfers the estimate to
  direction-separated families. The extra hypotheses of the parent step are not necessary.
-/

namespace OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open MeasureTheory Metric

/-- Cordoba estimate for Katz-Tao convex families of tubes: all exponents above `1`. -/
def H1 : Prop :=
  let P (ε : ℝ) : Prop :=
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : (EuclideanSpace ℝ (Fin 3))) (T : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))), ‖u‖ = 1 →
      (∀ t ∈ T, ‖t.2‖ = 1 ∧ t.2 ∈ closedBall u (1 / 10 : ℝ) ∧ t.1 ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2) →
      (∀ t ∈ T, MeasurableSet (Y t) ∧ Y t ⊆ thickening δ (affineSegment ℝ t.1 (t.1 + t.2))) →
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ T ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) * δ ^ 2)
          ≤ ENNReal.ofReal (δ ^ (-η)) * volume K) →
      ENNReal.ofReal (δ ^ η * (T.card : ℝ) * δ ^ 2) ≤ ∑ t ∈ T, volume (Y t) →
      ENNReal.ofReal (δ ^ ε * (T.card : ℝ) * δ ^ 2) ≤ volume (⋃ t ∈ T, Y t)
  ∀ ε : ℝ, 1 < ε → P ε

/-- Exponent improvement for Katz-Tao convex families of tubes (open core). -/
def H2 : Prop :=
  let P (ε : ℝ) : Prop :=
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : (EuclideanSpace ℝ (Fin 3))) (T : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))), ‖u‖ = 1 →
      (∀ t ∈ T, ‖t.2‖ = 1 ∧ t.2 ∈ closedBall u (1 / 10 : ℝ) ∧ t.1 ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2) →
      (∀ t ∈ T, MeasurableSet (Y t) ∧ Y t ⊆ thickening δ (affineSegment ℝ t.1 (t.1 + t.2))) →
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ T ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) * δ ^ 2)
          ≤ ENNReal.ofReal (δ ^ (-η)) * volume K) →
      ENNReal.ofReal (δ ^ η * (T.card : ℝ) * δ ^ 2) ≤ ∑ t ∈ T, volume (Y t) →
      ENNReal.ofReal (δ ^ ε * (T.card : ℝ) * δ ^ 2) ≤ volume (⋃ t ∈ T, Y t)
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∀ ε' : ℝ, ε < ε' → P ε') → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < ε ∧ P ε₁

/-- Tubes with separated directions form a Katz-Tao convex family with an absolute constant. -/
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (V : Finset (EuclideanSpace ℝ (Fin 3))) (a : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))),
    (∀ v ∈ V, ‖v‖ = 1) → (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
    ∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      ENNReal.ofReal (({v | v ∈ V ∧ ∀ x ∈ thickening δ (affineSegment ℝ (a v) (a v + v)), x - p ∈ K}.ncard : ℝ) * δ ^ 2)
        ≤ ENNReal.ofReal C * volume K

/-- If all exponents above `1` are good, and a good open half-line can always be extended, then all
positive exponents are good. -/
theorem all_good (P : ℝ → Prop) (h1 : ∀ ε, 1 < ε → P ε) (hm : ∀ ε ε', ε ≤ ε' → P ε → P ε')
    (h2 : ∀ ε, 0 < ε → ε ≤ 1 → (∀ ε', ε < ε' → P ε') → ∃ ε₁, 0 < ε₁ ∧ ε₁ < ε ∧ P ε₁) :
    ∀ ε, 0 < ε → P ε := by
  intro ε hε
  have hb : BddBelow {e | 0 < e ∧ P e} := ⟨0, fun e he => he.1.le⟩
  have hne : {e | 0 < e ∧ P e}.Nonempty := ⟨2, by norm_num, h1 2 (by norm_num)⟩
  have habove : ∀ e, sInf {e | 0 < e ∧ P e} < e → P e := by
    intro e he
    obtain ⟨e', he', hlt⟩ := exists_lt_of_csInf_lt hne he
    exact hm _ _ hlt.le he'.2
  by_cases hs : 0 < sInf {e | 0 < e ∧ P e}
  · exfalso
    have hs1 : sInf {e | 0 < e ∧ P e} ≤ 1 := by
      refine le_of_forall_gt_imp_ge_of_dense fun e he => ?_
      exact csInf_le hb ⟨by linarith, h1 e he⟩
    obtain ⟨e, he0, he, hP⟩ := h2 _ hs hs1 habove
    exact absurd (csInf_le hb ⟨he0, hP⟩) (not_le.mpr he)
  · exact habove ε (lt_of_le_of_lt (not_lt.mp hs) hε)

theorem small_pow {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d → K ≤ δ ^ (-c) := by
  refine ⟨(1 / K) ^ (1 / c), by positivity, fun δ hδ hlt => ?_⟩
  have h1 : δ ^ c ≤ ((1 / K) ^ (1 / c)) ^ c := Real.rpow_le_rpow hδ.le hlt.le hc.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hc.ne', Real.rpow_one] at h1
  have hp : 0 < δ ^ c := Real.rpow_pos_of_pos hδ _
  rw [Real.rpow_neg hδ.le]
  rw [le_div_iff₀ hK] at h1
  rw [← one_div, le_div_iff₀ hp]
  linarith

theorem main : H1 → H2 → H3 → OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 ε hε _ _ ζ hζ
  have key := all_good _ h1 (by
    rintro e e' hee ⟨η, hη, d, hd, G⟩
    refine ⟨η, hη, min d 1, by positivity, fun δ hδ hlt u T Y g1 g2 g3 g4 g5 => le_trans ?_
      (G δ hδ (hlt.trans_le (min_le_left _ _)) u T Y g1 g2 g3 g4 g5)⟩
    have hδ1 : δ ≤ 1 := (hlt.trans_le (min_le_right _ _)).le
    have := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hee
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr) h2 (ε / 2) (by linarith)
  obtain ⟨C, hC, hKT⟩ := h3
  refine ⟨1 / 2, 1 / 2, ε / 4, ε / 2, by norm_num, by norm_num, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ?_⟩
  intro κ hκ θ hθ
  obtain ⟨η, hη, d, hd, G⟩ := key
  obtain ⟨d2, hd2, G2⟩ := small_pow hη hC
  refine ⟨η, hη, min d (min d2 1), by positivity, ?_⟩
  intro δ hδ hlt u V a Y hu hV hsep ha hY hM _
  simp only [lt_min_iff] at hlt
  obtain ⟨hl1, hl2, hl3⟩ := hlt
  have hinj : Function.Injective fun v : (EuclideanSpace ℝ (Fin 3)) => (a v, v) := fun v w h => (Prod.mk.inj h).2
  have hG := G δ hδ hl1 u (V.map ⟨_, hinj⟩) (fun t => Y t.2) hu
    (by
      intro t ht
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ht
      exact ⟨(hV v hv).1, (hV v hv).2, ha v hv⟩)
    (by
      intro t ht
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ht
      exact hY v hv)
    (by
      intro p K hK hs
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((hKT δ hδ hl3 V a (fun v hv => (hV v hv).1)
        hsep p K hK hs).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (G2 δ hδ hl2)) _))
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
      rw [← Set.ncard_image_of_injective _ hinj]
      refine Set.ncard_le_ncard ?_ ((V.finite_toSet.subset fun v hv => hv.1).image _)
      rintro t ⟨ht, hx⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ht
      exact ⟨v, ⟨hv, hx⟩, rfl⟩)
    (by
      rw [Finset.card_map, Finset.sum_map]
      exact hM)
  rw [Finset.card_map] at hG
  refine hG.trans (measure_mono (Set.iUnion₂_subset fun t ht => ?_))
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ht
  exact Set.subset_biUnion_of_mem (u := Y) hv

end OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
