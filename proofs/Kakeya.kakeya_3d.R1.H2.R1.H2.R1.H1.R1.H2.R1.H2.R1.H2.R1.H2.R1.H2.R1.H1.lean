import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- L2 (Cordoba) estimate for Katz-Tao convex families. The number of tubes that meet a given tube at
-- angle less than `r` is bounded by the convex condition in the `5 * r` neighbourhood of a segment.

namespace OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open MeasureTheory Metric Module

abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem mem_tube {a v x : E3} {δ : ℝ} : x ∈ thickening δ (affineSegment ℝ a (a + v)) ↔
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ‖x - (a + t • v)‖ < δ := by
  rw [mem_thickening_iff]
  constructor
  · rintro ⟨_, ⟨t, ⟨h0, h1⟩, rfl⟩, h⟩
    refine ⟨t, h0, h1, ?_⟩
    rw [dist_eq_norm] at h
    simpa [AffineMap.lineMap_apply, add_comm] using h
  · rintro ⟨t, h0, h1, h⟩
    refine ⟨a + t • v, ⟨t, ⟨h0, h1⟩, ?_⟩, by rwa [dist_eq_norm]⟩
    simp [AffineMap.lineMap_apply, add_comm]

theorem vol_ball_le (x : E3) {r : ℝ} (hr : 0 ≤ r) : volume (ball x r) ≤ ENNReal.ofReal (5 * r ^ 3) := by
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 0 ≤ r ^ 3 := by positivity
  nlinarith [Real.pi_lt_d2, mul_le_mul_of_nonneg_left Real.pi_lt_d2.le h3]

/-- Volume of a piece of a tube with parameters in an interval of length `L`. -/
theorem piece (a v : E3) (hv : ‖v‖ = 1) {δ L t0 : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) (S : Set E3)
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

theorem tube_vol (a v : E3) (hv : ‖v‖ = 1) {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    volume (thickening δ (affineSegment ℝ a (a + v))) ≤ ENNReal.ofReal (80 * δ ^ 2) := by
  refine (piece a v hv (L := 1) (t0 := 0) hδ zero_le_one _ ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · intro x hx
    obtain ⟨t, h0, h1, h⟩ := mem_tube.mp hx
    exact ⟨t, h0, by linarith, h⟩
  · have hd2 : 0 ≤ 40 * δ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hd2]

/-- Transversality of two unit vectors at small distance. -/
theorem transv (v w : E3) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hd : ‖v - w‖ ≤ 1) (p q : ℝ) :
    |p| * ‖v - w‖ ≤ 2 * ‖p • v - q • w‖ := by
  have e1 := norm_sub_sq_real v w
  have e2 := norm_sub_sq_real (p • v) (q • w)
  rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, hv, hw, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at e2
  rw [hv, hw] at e1
  set c := inner ℝ v w
  have hd2 : ‖v - w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hd
  have hc0 : 0 ≤ c := by nlinarith
  have hc1 : 0 ≤ 1 - c := by nlinarith [sq_nonneg ‖v - w‖]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, sq_abs, e1, e2]
  have h1 : 0 ≤ p ^ 2 * ((1 - c) * (1 + 2 * c)) := by positivity
  nlinarith [sq_nonneg (q - p * c)]

theorem inter_vol (a b v w : E3) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hd : ‖v - w‖ ≤ 1)
    (hne : v ≠ w) {δ : ℝ} (hδ : 0 < δ) :
    volume (thickening δ (affineSegment ℝ a (a + v)) ∩ thickening δ (affineSegment ℝ b (b + w)))
      ≤ ENNReal.ofReal (680 * δ ^ 3 * (1 / ‖v - w‖)) := by
  have hpos : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set S := thickening δ (affineSegment ℝ a (a + v)) ∩ thickening δ (affineSegment ℝ b (b + w))
    with hSdef
  rcases S.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · rw [h, measure_empty]; exact zero_le
  obtain ⟨t0, _, _, ht0⟩ := mem_tube.mp hx0.1
  obtain ⟨s0, _, _, hs0⟩ := mem_tube.mp hx0.2
  have hone : 1 ≤ 1 / ‖v - w‖ := (one_le_div hpos).mpr hd
  refine (piece a v hv (L := 16 * δ / ‖v - w‖) (t0 := t0 - 8 * δ / ‖v - w‖) hδ (by positivity)
    S ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro x hx
    obtain ⟨t, _, _, ht⟩ := mem_tube.mp hx.1
    obtain ⟨s, _, _, hs⟩ := mem_tube.mp hx.2
    have e : (t - t0) • v - (s - s0) • w =
        ((x0 - (a + t0 • v)) - (x - (a + t • v))) + ((x - (b + s • w)) - (x0 - (b + s0 • w))) := by
      module
    have hn : ‖(t - t0) • v - (s - s0) • w‖ ≤ 4 * δ := by
      rw [e]
      have n1 := norm_add_le ((x0 - (a + t0 • v)) - (x - (a + t • v)))
        ((x - (b + s • w)) - (x0 - (b + s0 • w)))
      have n2 := norm_sub_le (x0 - (a + t0 • v)) (x - (a + t • v))
      have n3 := norm_sub_le (x - (b + s • w)) (x0 - (b + s0 • w))
      linarith
    have hT := transv v w hv hw hd (t - t0) (s - s0)
    have hab : |t - t0| ≤ 8 * δ / ‖v - w‖ := by
      rw [le_div_iff₀ hpos]; linarith
    rw [abs_le] at hab
    refine ⟨t, by linarith [hab.1], ?_, ht⟩
    have : 16 * δ / ‖v - w‖ = 8 * δ / ‖v - w‖ + 8 * δ / ‖v - w‖ := by ring
    rw [this]
    linarith [hab.2]
  · have e : 40 * δ ^ 2 * (16 * δ / ‖v - w‖ + δ) = 640 * δ ^ 3 * (1 / ‖v - w‖) + 40 * δ ^ 3 := by
      ring
    rw [e]
    have h3 : 0 ≤ 40 * δ ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hone h3]

/-- Dyadic summation of inverse distances. -/
theorem dyadic {ι : Type*} (s : Finset ι) (d : ι → ℝ) {δ M : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (hd : ∀ i ∈ s, δ ≤ d i)
    (hc : ∀ r, δ ≤ r → ((s.filter fun i => d i < r).card : ℝ) ≤ M * (r / δ) ^ 2) (J : ℕ) :
    ∑ i ∈ s, (if d i < 2 ^ J * δ then 1 / d i else 0) ≤ 4 * M * 2 ^ J / δ := by
  induction J with
  | zero =>
    rw [Finset.sum_eq_zero]
    · positivity
    · intro i hi
      rw [if_neg]
      have := hd i hi
      simpa using this
  | succ J ih =>
    have hR : 0 < 2 ^ J * δ := by positivity
    have h1 : ∑ i ∈ s, (if d i < 2 ^ (J + 1) * δ then 1 / d i else 0) ≤
        ∑ i ∈ s, ((if d i < 2 ^ J * δ then 1 / d i else 0) +
          (if d i < 2 ^ (J + 1) * δ then 1 / (2 ^ J * δ) else 0)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hdi : 0 < d i := hδ.trans_le (hd i hi)
      by_cases h2 : d i < 2 ^ (J + 1) * δ
      · rw [if_pos h2, if_pos h2]
        by_cases h3 : d i < 2 ^ J * δ
        · rw [if_pos h3]
          have : 0 ≤ 1 / (2 ^ J * δ) := by positivity
          linarith
        · rw [if_neg h3, zero_add]
          exact one_div_le_one_div_of_le hR (not_lt.mp h3)
      · rw [if_neg h2, if_neg h2, add_zero]
        split_ifs
        · positivity
        · exact le_rfl
    refine h1.trans ?_
    have h8 : ∑ i ∈ s, (if d i < 2 ^ (J + 1) * δ then 1 / (2 ^ J * δ) else 0) =
        ((s.filter fun i => d i < 2 ^ (J + 1) * δ).card : ℝ) * (1 / (2 ^ J * δ)) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_add_distrib, h8]
    have hge : δ ≤ 2 ^ (J + 1) * δ :=
      le_mul_of_one_le_left hδ.le (one_le_pow₀ one_le_two)
    have h4 := hc _ hge
    have h5 : ((s.filter fun i => d i < 2 ^ (J + 1) * δ).card : ℝ) * (1 / (2 ^ J * δ)) ≤
        M * (2 ^ (J + 1) * δ / δ) ^ 2 * (1 / (2 ^ J * δ)) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have h6 : M * (2 ^ (J + 1) * δ / δ) ^ 2 * (1 / (2 ^ J * δ)) = 4 * M * 2 ^ J / δ := by
      field_simp
      ring
    have h7 : 4 * M * 2 ^ (J + 1) / δ = 4 * M * 2 ^ J / δ + 4 * M * 2 ^ J / δ := by
      rw [pow_succ]; ring
    rw [h7]
    rw [h6] at h5
    exact add_le_add ih h5

theorem inv_sum {ι : Type*} (s : Finset ι) (d : ι → ℝ) {δ M : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : ∀ i ∈ s, δ ≤ d i) (hd1 : ∀ i ∈ s, d i < 1)
    (hc : ∀ r, δ ≤ r → ((s.filter fun i => d i < r).card : ℝ) ≤ M * (r / δ) ^ 2) :
    ∑ i ∈ s, 1 / d i ≤ 8 * M / δ ^ 2 := by
  obtain ⟨J, hJ1, hJ2⟩ := exists_nat_pow_near (one_le_one_div hδ hδ1) (one_lt_two (α := ℝ))
  have h := dyadic s d hM hδ hd hc (J + 1)
  rw [div_lt_iff₀ hδ] at hJ2
  rw [le_div_iff₀ hδ] at hJ1
  have e : ∑ i ∈ s, (if d i < 2 ^ (J + 1) * δ then 1 / d i else 0) = ∑ i ∈ s, 1 / d i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_pos ((hd1 i hi).trans hJ2)]
  rw [e] at h
  refine h.trans ?_
  rw [div_le_div_iff₀ hδ (by positivity), pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left hJ1 (mul_nonneg hM hδ.le)]

/-- Overlap of two tubes with distance of directions truncated at `δ`. -/
theorem inter_vol' (a b v w : E3) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hd : ‖v - w‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    volume (thickening δ (affineSegment ℝ a (a + v)) ∩ thickening δ (affineSegment ℝ b (b + w)))
      ≤ ENNReal.ofReal (680 * δ ^ 3 * (1 / max ‖v - w‖ δ)) := by
  rcases le_total ‖v - w‖ δ with h | h
  · rw [max_eq_right h]
    refine (measure_mono Set.inter_subset_left).trans ((tube_vol a v hv hδ h1).trans
      (ENNReal.ofReal_le_ofReal ?_))
    have e : 680 * δ ^ 3 * (1 / δ) = 680 * δ ^ 2 := by field_simp
    rw [e]
    nlinarith [sq_nonneg δ]
  · rw [max_eq_left h]
    refine inter_vol a b v w hv hw hd ?_ hδ
    rintro rfl
    rw [sub_self, norm_zero] at h
    linarith

/-- The number of tubes of a Katz-Tao convex family that meet a tube at a small angle. -/
theorem count (T : Finset (E3 × E3)) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hK : ∀ (p : E3) (K : Set E3), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ T ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) * δ ^ 2)
          ≤ ENNReal.ofReal M * volume K)
    (a v : E3) (hv : ‖v‖ = 1) (S : Finset (E3 × E3)) (hS : S ⊆ T) {r : ℝ} (hr : δ ≤ r) (hr1 : r ≤ 1)
    (hmeet : ∀ t ∈ S, ‖v - t.2‖ ≤ r ∧ (thickening δ (affineSegment ℝ a (a + v)) ∩
      thickening δ (affineSegment ℝ t.1 (t.1 + t.2))).Nonempty) :
    (S.card : ℝ) ≤ 9000 * M * (r / δ) ^ 2 := by
  have hr0 : 0 < r := hδ.trans_le hr
  set K : Set E3 := {x | ∃ c : ℝ, -2 ≤ c ∧ c ≤ 2 ∧ ‖x - c • v‖ < 5 * r} with hKdef
  have hconv : Convex ℝ K := by
    rintro x ⟨c, h1, h2, h3⟩ y ⟨d, h4, h5, h6⟩ s t hs ht hst
    refine ⟨s * c + t * d, by nlinarith, by nlinarith, ?_⟩
    have e : s • x + t • y - (s * c + t * d) • v = s • (x - c • v) + t • (y - d • v) := by module
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    rcases hs.eq_or_lt with h | h
    · have ht1 : t = 1 := by linarith
      rw [← h, ht1]; linarith
    · nlinarith [mul_lt_mul_of_pos_left h3 h, mul_le_mul_of_nonneg_left h6.le ht]
  have hsymm : ∀ x ∈ K, -x ∈ K := by
    rintro x ⟨c, h1, h2, h3⟩
    refine ⟨-c, by linarith, by linarith, ?_⟩
    have e : -x - (-c) • v = -(x - c • v) := by module
    rwa [e, norm_neg]
  have hvol : volume K ≤ ENNReal.ofReal (9000 * r ^ 2) := by
    refine (piece 0 v hv (δ := 5 * r) (L := 4) (t0 := -2) (by positivity) (by norm_num) K ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · rintro x ⟨c, h1, h2, h3⟩
      exact ⟨c, h1, by linarith, by rwa [zero_add]⟩
    · nlinarith [mul_le_mul_of_nonneg_left hr1 (sq_nonneg r)]
  have hsub : (S.card : ℝ) ≤
      ({t | t ∈ T ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - a ∈ K}.ncard : ℝ) := by
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.mpr (Set.ncard_le_ncard (fun t ht => ⟨hS ht, fun y hy => ?_⟩)
      (T.finite_toSet.subset fun t ht => ht.1))
    obtain ⟨hang, x0, hx1, hx2⟩ := hmeet t ht
    obtain ⟨p, hp0, hp1, hp⟩ := mem_tube.mp hx1
    obtain ⟨s, hs0, hs1, hs⟩ := mem_tube.mp hx2
    obtain ⟨q, hq0, hq1, hq⟩ := mem_tube.mp hy
    refine ⟨p + q - s, by linarith, by linarith, ?_⟩
    have e : y - a - (p + q - s) • v = (y - (t.1 + q • t.2)) + ((x0 - (a + p • v)) -
        (x0 - (t.1 + s • t.2))) - (q - s) • (v - t.2) := by module
    rw [e]
    have n1 := norm_sub_le ((y - (t.1 + q • t.2)) + ((x0 - (a + p • v)) - (x0 - (t.1 + s • t.2))))
      ((q - s) • (v - t.2))
    have n2 := norm_add_le (y - (t.1 + q • t.2)) ((x0 - (a + p • v)) - (x0 - (t.1 + s • t.2)))
    have n3 := norm_sub_le (x0 - (a + p • v)) (x0 - (t.1 + s • t.2))
    have n4 : ‖(q - s) • (v - t.2)‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs]
      have : |q - s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [norm_nonneg (v - t.2), abs_nonneg (q - s)]
    linarith
  have h := (hK a K hconv hsymm).trans (mul_le_mul_right hvol _)
  rw [← ENNReal.ofReal_mul hM, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have h2 := (mul_le_mul_of_nonneg_right hsub (sq_nonneg δ)).trans h
  rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
  linarith

/-- The L2 inequality with a free parameter. -/
theorem l2 {ι : Type*} (V : Finset ι) (Y : ι → Set E3) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (l : ℝ) :
    2 * l * ∑ v ∈ V, volume.real (Y v) ≤
      ∑ v ∈ V, ∑ w ∈ V, volume.real (Y v ∩ Y w) + l ^ 2 * volume.real (⋃ v ∈ V, Y v) := by
  classical
  have hUm : MeasurableSet (⋃ v ∈ V, Y v) := Finset.measurableSet_biUnion V hm
  have hUf : volume (⋃ v ∈ V, Y v) ≠ ⊤ :=
    ((measure_biUnion_finset_le V Y).trans_lt (ENNReal.sum_lt_top.mpr fun v hv =>
      (hf v hv).lt_top)).ne
  have hint : ∀ s : Set E3, MeasurableSet s → volume s ≠ ⊤ →
      Integrable (s.indicator (1 : E3 → ℝ)) volume := fun s hs hs' =>
    (integrable_indicator_iff hs).mpr (integrableOn_const hs')
  have hI : ∀ v ∈ V, Integrable ((Y v).indicator (1 : E3 → ℝ)) volume := fun v hv =>
    hint _ (hm v hv) (hf v hv)
  have hII : ∀ v ∈ V, ∀ w ∈ V, Integrable ((Y v ∩ Y w).indicator (1 : E3 → ℝ)) volume :=
    fun v hv w hw => hint _ ((hm v hv).inter (hm w hw))
      (measure_ne_top_of_subset Set.inter_subset_left (hf v hv))
  have hUI := hint _ hUm hUf
  have key : ∫ x, 2 * l * ∑ v ∈ V, (Y v).indicator (1 : E3 → ℝ) x ≤
      ∫ x, (∑ v ∈ V, ∑ w ∈ V, (Y v ∩ Y w).indicator (1 : E3 → ℝ) x +
        l ^ 2 * (⋃ v ∈ V, Y v).indicator (1 : E3 → ℝ) x) := by
    refine integral_mono ((integrable_finsetSum V hI).const_mul _)
      ((integrable_finsetSum V fun v hv => integrable_finsetSum V (hII v hv)).add
        (hUI.const_mul _)) fun x => ?_
    have hsq : ∑ v ∈ V, ∑ w ∈ V, (Y v ∩ Y w).indicator (1 : E3 → ℝ) x =
        (∑ v ∈ V, (Y v).indicator (1 : E3 → ℝ) x) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      rw [Set.inter_indicator_one]
      rfl
    show 2 * l * ∑ v ∈ V, (Y v).indicator (1 : E3 → ℝ) x ≤
      ∑ v ∈ V, ∑ w ∈ V, (Y v ∩ Y w).indicator (1 : E3 → ℝ) x +
        l ^ 2 * (⋃ v ∈ V, Y v).indicator (1 : E3 → ℝ) x
    rw [hsq]
    by_cases hx : x ∈ ⋃ v ∈ V, Y v
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      nlinarith [sq_nonneg (∑ v ∈ V, (Y v).indicator (1 : E3 → ℝ) x - l)]
    · have h0 : ∑ v ∈ V, (Y v).indicator (1 : E3 → ℝ) x = 0 := by
        refine Finset.sum_eq_zero fun v hv => Set.indicator_of_notMem (fun h => hx ?_) _
        exact Set.mem_iUnion₂.mpr ⟨v, hv, h⟩
      rw [h0, Set.indicator_of_notMem hx]
      simp
  rw [integral_const_mul, integral_finsetSum V hI,
    integral_add (integrable_finsetSum V fun v hv => integrable_finsetSum V (hII v hv))
      (hUI.const_mul _), integral_const_mul, integral_indicator_one hUm,
    integral_finsetSum V fun v hv => integrable_finsetSum V (hII v hv)] at key
  have e1 : ∑ v ∈ V, ∫ x, (Y v).indicator (1 : E3 → ℝ) x = ∑ v ∈ V, volume.real (Y v) :=
    Finset.sum_congr rfl fun v hv => integral_indicator_one (hm v hv)
  have e2 : ∑ v ∈ V, ∫ x, ∑ w ∈ V, (Y v ∩ Y w).indicator (1 : E3 → ℝ) x =
      ∑ v ∈ V, ∑ w ∈ V, volume.real (Y v ∩ Y w) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [integral_finsetSum V (hII v hv)]
    exact Finset.sum_congr rfl fun w hw => integral_indicator_one ((hm v hv).inter (hm w hw))
  rw [e1, e2] at key
  exact key

/-- Choice of the parameter: abstract arithmetic. -/
theorem arith {n U A B C P δ : ℝ} (hδ : 0 < δ) (hP : 0 < P) (hC : 0 < C)
    (hl2 : ∀ l : ℝ, 2 * l * A ≤ B + l ^ 2 * U) (hA : n * (P * δ ^ 2) ≤ A) (hB : B ≤ C * n * δ) :
    n * (P ^ 2 * δ ^ 3) ≤ C * U := by
  have h := hl2 (C / (P * δ))
  have hl : 0 < C / (P * δ) := by positivity
  have h1 : 2 * (C / (P * δ)) * (n * (P * δ ^ 2)) ≤ 2 * (C / (P * δ)) * A :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have e1 : 2 * (C / (P * δ)) * (n * (P * δ ^ 2)) = 2 * (C * n * δ) := by field_simp
  have h2 : C * n * δ ≤ (C / (P * δ)) ^ 2 * U := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (P * δ) ^ 2 / C by positivity)
  have e2 : (P * δ) ^ 2 / C * (C * n * δ) = n * (P ^ 2 * δ ^ 3) := by field_simp
  have e3 : (P * δ) ^ 2 / C * ((C / (P * δ)) ^ 2 * U) = C * U := by field_simp
  rwa [e2, e3] at h3

end OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open MeasureTheory Metric OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro ε hε
  obtain ⟨η, hηe⟩ : ∃ η, η = (ε - 1) / 4 := ⟨_, rfl⟩
  have hη : 0 < η := by linarith
  have hC : (0 : ℝ) < 48960080 := by norm_num
  refine ⟨η, hη, min 1 ((1 / 48960080 : ℝ) ^ (1 / η)), lt_min one_pos (by positivity), ?_⟩
  intro δ hδ hlt u T Y hu hT hY hK hM
  have hδ1 : δ < 1 := hlt.trans_le (min_le_left _ _)
  have hsmall : δ ^ η ≤ 1 / 48960080 := by
    calc δ ^ η ≤ ((1 / 48960080 : ℝ) ^ (1 / η)) ^ η :=
          Real.rpow_le_rpow hδ.le (hlt.trans_le (min_le_right _ _)).le hη.le
      _ = 1 / 48960080 := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη.ne', Real.rpow_one]
  set Q : ℝ := δ ^ η with hQdef
  have hQ : 0 < Q := Real.rpow_pos_of_pos hδ _
  have hQ1 : Q ≤ 1 := hsmall.trans (by norm_num)
  obtain ⟨M, hMdef⟩ : ∃ M, M = δ ^ (-η) := ⟨_, rfl⟩
  have hMQ : M * Q = 1 := by
    rw [hMdef, hQdef, ← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
  have hMpos : 0 < M := hMdef ▸ Real.rpow_pos_of_pos hδ _
  have hM1 : 1 ≤ M := by nlinarith
  rw [← hMdef] at hK
  have hm : ∀ t ∈ T, MeasurableSet (Y t) := fun t ht => (hY t ht).1
  have hYle : ∀ t ∈ T, volume (Y t) ≤ ENNReal.ofReal (80 * δ ^ 2) := fun t ht =>
    (measure_mono (hY t ht).2).trans (tube_vol t.1 t.2 (hT t ht).1 hδ hδ1.le)
  have hf : ∀ t ∈ T, volume (Y t) ≠ ⊤ := fun t ht =>
    ((hYle t ht).trans_lt ENNReal.ofReal_lt_top).ne
  have hdist : ∀ t ∈ T, ∀ s ∈ T, ‖t.2 - s.2‖ ≤ 1 / 5 := by
    intro t ht s hs
    have h1 := (hT t ht).2.1
    have h2 := (hT s hs).2.1
    rw [mem_closedBall, dist_eq_norm] at h1 h2
    have e : t.2 - s.2 = (t.2 - u) - (s.2 - u) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  have hA : (T.card : ℝ) * (Q * δ ^ 2) ≤ ∑ t ∈ T, volume.real (Y t) := by
    rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.sum_ne_top.mpr hf), ENNReal.toReal_sum hf] at hM
    refine le_trans (le_of_eq ?_) hM
    ring
  have hrow : ∀ t ∈ T, ∑ s ∈ T, volume.real (Y t ∩ Y s) ≤ 48960080 * M * δ := by
    intro t ht
    set S := T.filter fun s => (thickening δ (affineSegment ℝ t.1 (t.1 + t.2)) ∩
      thickening δ (affineSegment ℝ s.1 (s.1 + s.2))).Nonempty with hS
    have h0 : ∑ s ∈ T, volume.real (Y t ∩ Y s) = ∑ s ∈ S, volume.real (Y t ∩ Y s) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun s hs hns => ?_).symm
      have : Y t ∩ Y s = ∅ := by
        by_contra hne
        exact hns (Finset.mem_filter.mpr ⟨hs, (Set.nonempty_iff_ne_empty.mpr hne).mono
          (Set.inter_subset_inter (hY t ht).2 (hY s hs).2)⟩)
      rw [this, measureReal_empty]
    have h2 : ∑ s ∈ S, volume.real (Y t ∩ Y s) ≤
        ∑ s ∈ S, 680 * δ ^ 3 * (1 / max ‖t.2 - s.2‖ δ) := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hsT := (Finset.mem_filter.mp hs).1
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      exact (measure_mono (Set.inter_subset_inter (hY t ht).2 (hY s hsT).2)).trans
        (inter_vol' t.1 s.1 t.2 s.2 (hT t ht).1 (hT s hsT).1
          ((hdist t ht s hsT).trans (by norm_num)) hδ hδ1.le)
    by_cases hbig : 1 / 5 < δ
    · -- coarse scale: every term is small and the count at radius 1 is enough
      have hcnt := count T hδ hMpos.le hK t.1 t.2 (hT t ht).1 S (Finset.filter_subset _ _)
        (r := 1) hδ1.le le_rfl fun s hs =>
          ⟨(hdist t ht s (Finset.mem_filter.mp hs).1).trans (by norm_num), (Finset.mem_filter.mp hs).2⟩
      have h3 : ∑ s ∈ S, 680 * δ ^ 3 * (1 / max ‖t.2 - s.2‖ δ) ≤ S.card * (680 * δ ^ 2) := by
        rw [← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun s _ => ?_
        have : 1 / max ‖t.2 - s.2‖ δ ≤ 1 / δ := one_div_le_one_div_of_le hδ (le_max_right _ _)
        calc 680 * δ ^ 3 * (1 / max ‖t.2 - s.2‖ δ) ≤ 680 * δ ^ 3 * (1 / δ) := by gcongr
          _ = 680 * δ ^ 2 := by field_simp
      have h4 : (S.card : ℝ) * (680 * δ ^ 2) ≤ 9000 * M * (1 / δ) ^ 2 * (680 * δ ^ 2) := by gcongr
      have h5 : 9000 * M * (1 / δ) ^ 2 * (680 * δ ^ 2) = 6120000 * M := by field_simp; ring
      rw [h0]
      nlinarith
    · have h3 : ∑ s ∈ S, 1 / max ‖t.2 - s.2‖ δ ≤ 8 * (9000 * M) / δ ^ 2 := by
        refine inv_sum S (fun s => max ‖t.2 - s.2‖ δ) (by positivity) hδ hδ1.le
          (fun s _ => le_max_right _ _) (fun s hs => max_lt ((hdist t ht s
            (Finset.mem_filter.mp hs).1).trans_lt (by norm_num)) hδ1) ?_
        intro r hr
        refine (count T hδ hMpos.le hK t.1 t.2 (hT t ht).1 _
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) (r := min r 1)
          (le_min hr hδ1.le) (min_le_right _ _) ?_).trans ?_
        · intro s hs
          obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
          exact ⟨le_min ((le_max_left _ _).trans hs2.le) ((hdist t ht s
            (Finset.mem_filter.mp hs1).1).trans (by norm_num)), (Finset.mem_filter.mp hs1).2⟩
        · have : min r 1 ≤ r := min_le_left _ _
          have h00 : 0 ≤ min r 1 := le_min (hδ.le.trans hr) zero_le_one
          gcongr
      rw [← Finset.mul_sum] at h2
      have h4 : 680 * δ ^ 3 * ∑ s ∈ S, 1 / max ‖t.2 - s.2‖ δ ≤
          680 * δ ^ 3 * (8 * (9000 * M) / δ ^ 2) := by gcongr
      have h5 : 680 * δ ^ 3 * (8 * (9000 * M) / δ ^ 2) = 48960000 * M * δ := by field_simp; ring
      rw [h0]
      have : 0 ≤ 80 * M * δ := by positivity
      linarith
  have hB : ∑ t ∈ T, ∑ s ∈ T, volume.real (Y t ∩ Y s) ≤ 48960080 * M * (T.card : ℝ) * δ := by
    refine (Finset.sum_le_card_nsmul T _ _ hrow).trans (le_of_eq ?_)
    rw [nsmul_eq_mul]
    ring
  have hfin := arith hδ hQ (by positivity : (0 : ℝ) < 48960080 * M) (l2 T Y hm hf) hA hB
  have hUf : volume (⋃ t ∈ T, Y t) ≠ ⊤ :=
    ((measure_biUnion_finset_le T Y).trans_lt (ENNReal.sum_lt_top.mpr fun t ht =>
      (hf t ht).lt_top)).ne
  rw [ENNReal.ofReal_le_iff_le_toReal hUf]
  change _ ≤ volume.real (⋃ t ∈ T, Y t)
  have hexp : δ ^ ε = Q ^ 4 * δ := by
    rw [hQdef, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    nth_rewrite 3 [← Real.rpow_one δ]
    rw [← Real.rpow_add hδ]
    congr 1
    push_cast
    linarith
  have h7 := mul_le_mul_of_nonneg_left hfin (show 0 ≤ Q * Q by positivity)
  have hU0 : 0 ≤ volume.real (⋃ t ∈ T, Y t) := measureReal_nonneg
  have e1 : Q * Q * (48960080 * M * volume.real (⋃ t ∈ T, Y t)) =
      48960080 * Q * volume.real (⋃ t ∈ T, Y t) := by
    calc _ = 48960080 * Q * (M * Q) * volume.real (⋃ t ∈ T, Y t) := by ring
      _ = _ := by rw [hMQ, mul_one]
  rw [e1] at h7
  rw [hexp]
  have e2 : Q ^ 4 * δ * (T.card : ℝ) * δ ^ 2 = Q * Q * ((T.card : ℝ) * (Q ^ 2 * δ ^ 3)) := by ring
  rw [e2]
  refine h7.trans ?_
  have h8 : 48960080 * Q ≤ 1 := by linarith
  exact mul_le_of_le_one_left hU0 h8
