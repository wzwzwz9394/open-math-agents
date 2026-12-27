import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Direction-separated tubes form a Katz-Tao convex family: many disjoint balls in `2 • K`.

namespace OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3

open MeasureTheory Metric

abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem mem_tube (a v x : E3) {δ t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : ‖x - (a + t • v)‖ < δ) :
    x ∈ thickening δ (affineSegment ℝ a (a + v)) := by
  rw [mem_thickening_iff]
  refine ⟨a + t • v, ⟨t, ⟨h0, h1⟩, ?_⟩, by rwa [dist_eq_norm]⟩
  simp [AffineMap.lineMap_apply, add_comm]

/-- Points at height at least `1 / 2` on two unit rays are far when the directions are far. -/
theorem ray_sep (v w : E3) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) {s t : ℝ} (hs : 1 / 2 ≤ s) (ht : 1 / 2 ≤ t) :
    ‖v - w‖ ≤ 4 * ‖s • v - t • w‖ := by
  have h1 : |s - t| ≤ ‖s • v - t • w‖ := by
    have := abs_norm_sub_norm_le (s • v) (t • w)
    rwa [norm_smul, norm_smul, hv, hw, mul_one, mul_one, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith)] at this
  have h2 : ‖s • (v - w)‖ ≤ ‖s • v - t • w‖ + |s - t| := by
    have e : s • (v - w) = (s • v - t • w) - (s - t) • w := by module
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hw, mul_one, Real.norm_eq_abs]
  rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h2
  nlinarith [norm_nonneg (v - w)]

end OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3

open scoped Pointwise in
open MeasureTheory Metric OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  refine ⟨1024, by norm_num, ?_⟩
  intro δ hδ hδ1 V a hV hsep p K hK hs
  set S := V.filter fun v => ∀ x ∈ thickening δ (affineSegment ℝ (a v) (a v + v)), x - p ∈ K with hS
  have hcard : {v | v ∈ V ∧ ∀ x ∈ thickening δ (affineSegment ℝ (a v) (a v + v)), x - p ∈ K}.ncard = S.card := by
    rw [← Set.ncard_coe_finset, hS, Finset.coe_filter]
  rw [hcard]
  set n : ℕ := ⌊2 / δ⌋₊ with hn
  have hnδ : 1 ≤ n * δ := by
    have h := Nat.lt_floor_add_one (2 / δ)
    rw [div_lt_iff₀ hδ, ← hn] at h
    linarith
  have hnδ2 : (n : ℝ) * δ ≤ 2 := by
    have h := Nat.floor_le (show 0 ≤ 2 / δ by positivity)
    rwa [le_div_iff₀ hδ, ← hn] at h
  let c : E3 × ℕ → E3 := fun q => (1 / 2 + q.2 * (δ / 4)) • q.1
  have hk : ∀ k ∈ Finset.range n, (k : ℝ) * (δ / 4) ≤ 1 / 2 := by
    intro k hk
    have : (k : ℝ) ≤ n := Nat.cast_le.mpr (Finset.mem_range.mp hk).le
    nlinarith
  have hsub : ⋃ q ∈ S ×ˢ Finset.range n, ball (c q) (δ / 8) ⊆ (2 : ℝ) • K := by
    refine Set.iUnion₂_subset fun q hq x hx => ?_
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    obtain ⟨hv, hT⟩ := Finset.mem_filter.mp hq1
    rw [mem_ball, dist_eq_norm] at hx
    have hk0 : 0 ≤ (q.2 : ℝ) * (δ / 4) := by positivity
    have m1 := hT (a q.1 + x) (mem_tube _ _ _ (t := 1 / 2 + q.2 * (δ / 4)) (by linarith)
      (by linarith [hk _ hq2]) (by
        have e : a q.1 + x - (a q.1 + (1 / 2 + q.2 * (δ / 4)) • q.1) = x - c q := by
          simp only [c]; abel
        rw [e]; linarith))
    have m2 := hs _ (hT (a q.1) (mem_tube _ _ _ (t := 0) le_rfl zero_le_one (by simpa using hδ)))
    have m3 := hK m1 m2 (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    refine ⟨_, m3, ?_⟩
    module
  have hdisj : (↑(S ×ˢ Finset.range n) : Set (E3 × ℕ)).PairwiseDisjoint fun q => ball (c q) (δ / 8) := by
    intro q hq r hr hqr
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hq)
    obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hr)
    have hqV := (Finset.mem_filter.mp hq1).1
    have hrV := (Finset.mem_filter.mp hr1).1
    refine ball_disjoint_ball ?_
    rw [dist_eq_norm]
    have hk0 : 0 ≤ (q.2 : ℝ) * (δ / 4) := by positivity
    have hk1 : 0 ≤ (r.2 : ℝ) * (δ / 4) := by positivity
    by_cases h : q.1 = r.1
    · have hne : q.2 ≠ r.2 := fun h' => hqr (Prod.ext h h')
      have h1 : (1 : ℝ) ≤ |(q.2 : ℝ) - r.2| := by
        have : (1 : ℤ) ≤ |(q.2 : ℤ) - r.2| := Int.one_le_abs (by omega)
        exact_mod_cast this
      have e : c q - c r = (((q.2 : ℝ) - r.2) * (δ / 4)) • q.1 := by
        simp only [c, ← h]; module
      rw [e, norm_smul, hV _ hqV, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < δ / 4)]
      nlinarith
    · have := ray_sep q.1 r.1 (hV _ hqV) (hV _ hrV) (s := 1 / 2 + q.2 * (δ / 4))
        (t := 1 / 2 + r.2 * (δ / 4)) (by linarith) (by linarith)
      have h2 := hsep _ hqV _ hrV h
      simp only [c]
      linarith
  have hvol := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball), Measure.addHaar_smul] at hvol
  have hball : ∀ x : E3, ENNReal.ofReal (δ ^ 3 / 128) ≤ volume (ball x (δ / 8)) := by
    intro x
    rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 0 < δ ^ 3 := by positivity
    nlinarith [Real.pi_gt_three]
  have hlow := (Finset.card_nsmul_le_sum (S ×ˢ Finset.range n) (fun q => volume (ball (c q) (δ / 8)))
    _ fun q _ => hball (c q)).trans hvol
  rw [nsmul_eq_mul, Finset.card_product, Finset.card_range, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hlow
  have hfr : ENNReal.ofReal |(2 : ℝ) ^ Module.finrank ℝ E3| = ENNReal.ofReal 8 := by
    simp; norm_num
  rw [hfr] at hlow
  calc ENNReal.ofReal ((S.card : ℝ) * δ ^ 2)
      ≤ ENNReal.ofReal (128 * (((S.card * n : ℕ) : ℝ) * (δ ^ 3 / 128))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        push_cast
        have h0 : 0 ≤ (S.card : ℝ) * δ ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hnδ h0]
    _ = ENNReal.ofReal 128 * ENNReal.ofReal (((S.card * n : ℕ) : ℝ) * (δ ^ 3 / 128)) :=
        ENNReal.ofReal_mul (by norm_num)
    _ ≤ ENNReal.ofReal 128 * (ENNReal.ofReal 8 * volume K) := by gcongr
    _ = ENNReal.ofReal 1024 * volume K := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
