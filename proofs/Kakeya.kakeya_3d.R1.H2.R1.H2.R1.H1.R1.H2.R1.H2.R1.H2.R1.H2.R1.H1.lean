import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Proof of Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @bigdegenenergy

/-!
Sparse case of the direction split. Pass to a `δ ^ (1 - τ)`-separated subfamily (`indep`), fatten the
shadings to that scale (`fatten`), and compare the multiplicity of the fat family with the thin one.
-/

namespace OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open MeasureTheory Metric Module
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1 (mem_tube)
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1 (piece small_pow mass_real
  fin_facts tube_vol lower_mass)
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1 (fin_sep)

open Classical in
/-- A sparse family contains a separated subfamily with a `1 / K` share of the tubes. -/
theorem indep (K : ℝ) {s : ℝ} (hs : 0 ≤ s) (V : Finset (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ U ⊆ V, U.Nonempty → ∃ v ∈ U, ({w | w ∈ U ∧ ‖w - v‖ ≤ s}.ncard : ℝ) ≤ K) :
    ∃ S ⊆ V, (∀ v ∈ S, ∀ w ∈ S, v ≠ w → s ≤ ‖v - w‖) ∧ (V.card : ℝ) ≤ K * S.card := by
  induction V using Finset.strongInduction with
  | H V ih =>
    rcases V.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨v, hv, hvK⟩ := h V subset_rfl hne
    have hsub : V.filter (fun w => ¬ ‖w - v‖ ≤ s) ⊂ V := by
      refine Finset.filter_ssubset.mpr ⟨v, hv, ?_⟩
      rw [sub_self, norm_zero, not_not]; exact hs
    obtain ⟨S, hS, hsep, hcard⟩ := ih _ hsub fun U hU => h U (hU.trans hsub.subset)
    have hfar : ∀ w ∈ S, s < ‖w - v‖ := fun w hw => not_le.mp (Finset.mem_filter.mp (hS hw)).2
    have hvS : v ∉ S := fun hvS => by
      have := hfar v hvS
      rw [sub_self, norm_zero] at this
      linarith
    refine ⟨insert v S, Finset.insert_subset hv (hS.trans hsub.subset), ?_, ?_⟩
    · intro x hx z hz hxz
      rw [Finset.mem_insert] at hx hz
      rcases hx with rfl | hx <;> rcases hz with rfl | hz
      · exact absurd rfl hxz
      · rw [norm_sub_rev]; exact (hfar z hz).le
      · exact (hfar x hx).le
      · exact hsep x hx z hz hxz
    · have e : {w | w ∈ V ∧ ‖w - v‖ ≤ s} = ↑(V.filter fun w => ‖w - v‖ ≤ s) := by
        ext w; simp
      rw [e, Set.ncard_coe_finset] at hvK
      have e2 := Finset.card_filter_add_card_filter_not (s := V) (fun w => ‖w - v‖ ≤ s)
      have e3 : (V.card : ℝ) = ((V.filter fun w => ‖w - v‖ ≤ s).card : ℝ) +
          ((V.filter fun w => ¬ ‖w - v‖ ≤ s).card : ℝ) := by exact_mod_cast e2.symm
      rw [Finset.card_insert_of_notMem hvS, e3]
      push_cast
      linarith

/-- Double count of the incidences. -/
theorem sum_eq (V : Finset (EuclideanSpace ℝ (Fin 3))) (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v)) :
    ∑ v ∈ V, volume (Y v) = ∫⁻ x, ENNReal.ofReal ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) := by
  classical
  have e : ∀ x, ENNReal.ofReal ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) =
      ∑ v ∈ V, (Y v).indicator (fun _ => (1 : ENNReal)) x := by
    intro x
    have h : {w | w ∈ V ∧ x ∈ Y w} = ↑(V.filter fun w => x ∈ Y w) := by ext w; simp
    rw [h, Set.ncard_coe_finset, ENNReal.ofReal_natCast]
    simp only [Set.indicator_apply]
    rw [Finset.sum_boole]
  simp_rw [e]
  rw [lintegral_finset_sum' _ fun v hv => (measurable_const.indicator (hm v hv)).aemeasurable]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [lintegral_indicator_const (hm v hv), one_mul]

theorem low_mult (V : Finset (EuclideanSpace ℝ (Fin 3))) (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v)) {μ : ℝ}
    (h : ∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ)) :
    ENNReal.ofReal μ * volume (⋃ v ∈ V, Y v) ≤ ∑ v ∈ V, volume (Y v) := by
  rw [sum_eq V Y hm, ← lintegral_indicator_const (V.measurableSet_biUnion hm)]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ ⋃ v ∈ V, Y v
  · rw [Set.indicator_of_mem hx]
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    exact ENNReal.ofReal_le_ofReal (h v hv x hxv)
  · rw [Set.indicator_of_notMem hx]; exact zero_le

theorem up_mult (V : Finset (EuclideanSpace ℝ (Fin 3))) (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v)) {μ : ℝ}
    (h : ∀ v ∈ V, ∀ x ∈ Y v, ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ μ) :
    ∑ v ∈ V, volume (Y v) ≤ ENNReal.ofReal μ * volume (⋃ v ∈ V, Y v) := by
  rw [sum_eq V Y hm, ← lintegral_indicator_const (V.measurableSet_biUnion hm)]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ ⋃ v ∈ V, Y v
  · rw [Set.indicator_of_mem hx]
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    exact ENNReal.ofReal_le_ofReal (h v hv x hxv)
  · rw [Set.indicator_of_notMem hx]
    have : {w | w ∈ V ∧ x ∈ Y w} = ∅ :=
      Set.eq_empty_of_forall_notMem fun w hw => hx (Set.mem_iUnion₂.mpr ⟨w, hw.1, hw.2⟩)
    rw [this, Set.ncard_empty, Nat.cast_zero, ENNReal.ofReal_zero]

/-- The `ρ`-neighbourhood of a subset of a `δ`-tube has at least the expected volume. -/
theorem fatten {a v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : δ ≤ ρ) {Z : Set (EuclideanSpace ℝ (Fin 3))}
    (hm : MeasurableSet Z) (hZ : Z ⊆ thickening δ (affineSegment ℝ a (a + v))) :
    ENNReal.ofReal (ρ ^ 2) * volume Z ≤ ENNReal.ofReal (50 * δ ^ 2) * volume (thickening ρ Z) := by
  have hρ0 : 0 < ρ := hδ.trans_le hρ
  have hS : MeasurableSet {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | dist p.2 p.1 < ρ} :=
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hS2 : MeasurableSet {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | p.2 ∈ Z ∧ dist p.2 p.1 < ρ} :=
    (measurable_snd hm).inter hS
  have k1 := Measure.prod_apply (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (ν := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) hS2
  have k2 := Measure.prod_apply_symm (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (ν := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) hS2
  rw [k1] at k2
  have low : ENNReal.ofReal (4 * ρ ^ 3) * volume Z ≤
      ∫⁻ x, volume ((fun y => (y, x)) ⁻¹' {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | p.2 ∈ Z ∧ dist p.2 p.1 < ρ}) := by
    rw [← lintegral_indicator_const hm]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Z
    · rw [Set.indicator_of_mem hx]
      have e : ((fun y => (y, x)) ⁻¹' {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | p.2 ∈ Z ∧ dist p.2 p.1 < ρ}) = ball x ρ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_ball, hx, true_and, dist_comm]
      rw [e, EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hρ0.le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : 0 ≤ ρ ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left Real.pi_gt_three.le h3]
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  have up : ∫⁻ y, volume (Prod.mk y ⁻¹' {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | p.2 ∈ Z ∧ dist p.2 p.1 < ρ}) ≤
      ENNReal.ofReal (200 * δ ^ 2 * ρ) * volume (thickening ρ Z) := by
    rw [← lintegral_indicator_const isOpen_thickening.measurableSet]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ thickening ρ Z
    · rw [Set.indicator_of_mem hy]
      refine (piece a v hv (L := 2 * (ρ + δ)) (t0 := inner ℝ (y - a) v - (ρ + δ)) hδ (by positivity)
        _ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
      · rintro x ⟨hxZ, hxy⟩
        obtain ⟨t, _, _, ht⟩ := mem_tube.mp (hZ hxZ)
        have hxy' : ‖x - y‖ < ρ := by rwa [← dist_eq_norm]
        have b : |inner ℝ ((y - a) - t • v) v| ≤ ρ + δ := by
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [hv, mul_one]
          have : (y - a) - t • v = (x - (a + t • v)) - (x - y) := by module
          rw [this]
          exact (norm_sub_le _ _).trans (by linarith)
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv] at b
        rw [abs_le] at b
        exact ⟨t, by linarith [b.2], by linarith [b.1], ht⟩
      · have hd2 : 0 ≤ 40 * δ ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hρ hd2]
    · rw [Set.indicator_of_notMem hy]
      have : (Prod.mk y ⁻¹' {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | p.2 ∈ Z ∧ dist p.2 p.1 < ρ}) = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => hy ?_
        exact mem_thickening_iff.mpr ⟨x, hx.1, by rw [dist_comm]; exact hx.2⟩
      rw [this, measure_empty]
  have h := (low.trans (le_of_eq k2.symm)).trans up
  have e1 : ENNReal.ofReal (4 * ρ ^ 3) = ENNReal.ofReal (4 * ρ) * ENNReal.ofReal (ρ ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have e2 : ENNReal.ofReal (200 * δ ^ 2 * ρ) = ENNReal.ofReal (4 * ρ) * ENNReal.ofReal (50 * δ ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [e1, e2, mul_assoc, mul_assoc] at h
  exact (ENNReal.mul_le_mul_iff_right (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)
    ENNReal.ofReal_ne_top).mp h

/-- Final arithmetic. -/
theorem arith {N S D μ B F M d s2 W p q r : ℝ} (hN : 0 < N) (hS : 0 ≤ S) (hd : 0 < d) (hs2 : 0 < s2)
    (hμ : 0 < μ) (hW : 0 < W) (hp : 0 < p) (hq : 0 < q)
    (h1 : p * N * d ≤ M) (h2 : M ≤ 2 * μ * B) (h3 : μ * F ≤ N * (80 * s2)) (h4 : W * S * s2 ≤ F)
    (h5 : p * N ≤ 160 * D) (h6 : D * q ≤ S) (h7 : r ≤ W * q * p * (p * p)) (h8 : p * 25600 ≤ 1) :
    r * N * d ≤ B := by
  have hS0 : 0 < S := by
    have : 0 < D := by nlinarith [mul_pos hp hN]
    exact (mul_pos this hq).trans_le h6
  have k1 : μ * (W * S) ≤ 80 * N := by
    refine le_of_mul_le_mul_right ?_ hs2
    have := mul_le_mul_of_nonneg_left h4 hμ.le
    linarith
  have k2 : p * q * N ≤ 160 * S := by
    have := mul_le_mul_of_nonneg_right h5 hq.le
    linarith
  have k3 : μ * W * p * q ≤ 12800 := by
    refine le_of_mul_le_mul_right ?_ hS0
    have := mul_le_mul_of_nonneg_left k1 (mul_pos hp hq).le
    linarith
  have k4 : 2 * μ * r ≤ p := by
    have a1 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 2 * μ)
    have a2 := mul_le_mul_of_nonneg_right k3 (by positivity : 0 ≤ 2 * (p * p))
    have a3 := mul_le_mul_of_nonneg_left h8 hp.le
    linarith
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * μ)
  have a4 := mul_le_mul_of_nonneg_right k4 (mul_pos hN hd).le
  linarith

end OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open MeasureTheory Metric Module in
open OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1 (small_pow mass_real
  fin_facts tube_vol lower_mass) in
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1 (fin_sep) in
open Classical in
theorem OMA.solution : OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro ε hε hall τ hτ hτ1 ξ hξ ε₂ hε₂
  obtain ⟨g, hg⟩ : ∃ g, g = (ε₂ - ((1 - τ) * ε + ξ)) / 2 := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; linarith
  have h1τ : 0 < 1 - τ := by linarith
  obtain ⟨η₀, hη₀, d₀, hd₀, G⟩ := hall (ε + g) (by linarith)
  obtain ⟨η, hη, hηa, hηb⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ (1 - τ) * η₀ / 2 ∧ η ≤ g / 3 :=
    ⟨min ((1 - τ) * η₀ / 2) (g / 3), lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨d1, hd1, G1⟩ := small_pow (c := η) (K := 25600) hη (by norm_num)
  obtain ⟨d2, hd2, G2⟩ := small_pow (c := τ) (K := 2) hτ (by norm_num)
  obtain ⟨d3, hd3, G3⟩ := small_pow (c := 1 - τ) (K := 2 / d₀) h1τ (by positivity)
  refine ⟨η, hη, min 1 (min d1 (min d2 d3)), by positivity, ?_⟩
  intro δ hδ hlt u V a Y hu hV hsep ha hY hM ⟨hsparse, μ, hμ, hc⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨hδ1, hl1, hl2, hl3⟩ := hlt
  have g1 := G1 δ hδ hl1
  have g2 := G2 δ hδ hl2
  have g3 := G3 δ hδ hl3
  obtain ⟨s, hs⟩ : ∃ s, s = δ ^ (1 - τ) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ Real.rpow_pos_of_pos hδ _
  have hs1 : s ≤ 1 := hs ▸ Real.rpow_le_one hδ.le hδ1.le h1τ.le
  have hsd : s < d₀ := by
    rw [← hs, mul_div_assoc', div_le_one hd₀] at g3
    linarith
  have hδs : δ ≤ s / 2 := by
    have e : δ = s * δ ^ τ := by
      rw [hs, ← Real.rpow_add hδ, sub_add_cancel, Real.rpow_one]
    nlinarith
  rw [← hs] at hsparse
  obtain ⟨hf, hfU⟩ := fin_facts hδ hδ1.le (fun v hv => (hV v hv).1) hY
  have hm : ∀ v ∈ V, MeasurableSet (Y v) := fun v hv => (hY v hv).1
  have hM' := (mass_real hf _).mp hM
  have hηp : 0 < δ ^ η := Real.rpow_pos_of_pos hδ _
  have hd2 : 0 < δ ^ 2 := by positivity
  rcases V.eq_empty_or_nonempty with rfl | hne
  · simp
  have hN : (0 : ℝ) < V.card := Nat.cast_pos.mpr hne.card_pos
  have h5 := lower_mass hηp.le hd2 hM' fun v hv =>
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono (hY v hv).2).trans (tube_vol _ _ (hV v hv).1 hδ hδ1.le))
  set D := V.filter fun v => δ ^ η / 2 * δ ^ 2 ≤ volume.real (Y v)
  have hDV : D ⊆ V := Finset.filter_subset _ _
  obtain ⟨S, hSD, hSsep, hScard⟩ := indep (δ ^ (-ξ)) hs0.le D fun U hU => hsparse U (hU.trans hDV)
  have hSV := hSD.trans hDV
  -- fat shadings
  have hT : ∀ v ∈ V, thickening (s / 2) (Y v) ⊆ thickening s (affineSegment ℝ (a v) (a v + v)) := by
    intro v hv
    refine ((thickening_subset_of_subset _ (hY v hv).2).trans
      (thickening_thickening_subset _ _ _)).trans (thickening_mono (by linarith) _)
  have hTm : ∀ v ∈ V, MeasurableSet (thickening (s / 2) (Y v)) := fun v _ => isOpen_thickening.measurableSet
  obtain ⟨hTf, hTfU⟩ := fin_facts (Y := fun v => thickening (s / 2) (Y v)) hs0 hs1
    (fun v hv => (hV v hv).1) (fun v hv => ⟨hTm v hv, hT v hv⟩)
  have hTv : ∀ v ∈ V, volume.real (thickening (s / 2) (Y v)) ≤ 80 * s ^ 2 := fun v hv =>
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono (hT v hv)).trans (tube_vol _ _ (hV v hv).1 hs0 hs1))
  have key := G s hs0 hsd u S a (fun v => thickening (s / 2) (Y v)) hu (fun v hv => hV v (hSV hv)) hSsep
    (fun v hv => ha v (hSV hv)) (fun v hv => ⟨hTm v (hSV hv), hT v (hSV hv)⟩)
    ((mass_real (fun v hv => hTf v (hSV hv)) _).mpr (by
      rw [mul_assoc, mul_comm, mul_assoc, ← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun v hv => ?_
      have b1 := (Finset.mem_filter.mp (hSD hv)).2
      have b2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hTf v (hSV hv)))
        (fatten (hV v (hSV hv)).1 hδ hδs (hm v (hSV hv)) (hY v (hSV hv)).2)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)] at b2
      change (s / 2) ^ 2 * volume.real (Y v) ≤ 50 * δ ^ 2 * volume.real (thickening (s / 2) (Y v)) at b2
      have b3 : s ^ η₀ ≤ δ ^ η * δ ^ η := by
        rw [hs, ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
        exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
      have b4 : s ^ η₀ * 400 ≤ δ ^ η := by nlinarith
      have b5 : s ^ 2 * (δ ^ η) ≤ 400 * volume.real (thickening (s / 2) (Y v)) := by
        refine le_of_mul_le_mul_right ?_ hd2
        have := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ s ^ 2)
        linarith
      have := mul_le_mul_of_nonneg_left b4 (by positivity : 0 ≤ s ^ 2)
      linarith)) trivial
  have h4 : s ^ (ε + g) * (S.card : ℝ) * s ^ 2 ≤ volume.real (⋃ v ∈ V, thickening (s / 2) (Y v)) :=
    (ENNReal.ofReal_le_iff_le_toReal hTfU).mp (key.trans (measure_mono
      (Set.biUnion_subset_biUnion_left fun v hv => hSV hv)))
  have h3 := low_mult V (fun v => thickening (s / 2) (Y v)) hTm (μ := μ) (by
    intro v hv y hy
    obtain ⟨x, hx, hxy⟩ := mem_thickening_iff.mp hy
    refine (hc v hv x hx).1.trans (Nat.cast_le.mpr (Set.ncard_le_ncard (fun w hw => ?_) (fin_sep _ _)))
    exact ⟨hw.1, mem_thickening_iff.mpr ⟨x, hw.2, hxy⟩⟩)
  have h3' : μ * volume.real (⋃ v ∈ V, thickening (s / 2) (Y v)) ≤ V.card * (80 * s ^ 2) := by
    have b := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hTf) h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hμ.le, ENNReal.toReal_sum hTf] at b
    refine b.trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hTv
  have h2 := up_mult V Y hm fun v hv x hx => (hc v hv x hx).2
  have h2' : ∑ v ∈ V, volume.real (Y v) ≤ 2 * μ * volume.real (⋃ v ∈ V, Y v) := by
    have b := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfU) h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sum hf] at b
  refine (ENNReal.ofReal_le_iff_le_toReal hfU).mpr ?_
  refine arith hN (Nat.cast_nonneg S.card) hd2 (by positivity : 0 < s ^ 2) hμ
    (Real.rpow_pos_of_pos hs0 (ε + g)) hηp (Real.rpow_pos_of_pos hδ ξ) hM' h2' h3' h4 h5 ?_ ?_ g1
  · have b : δ ^ (-ξ) * δ ^ ξ = 1 := by rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
    have := mul_le_mul_of_nonneg_right hScard (Real.rpow_pos_of_pos hδ ξ).le
    calc _ ≤ _ := this
      _ = (δ ^ (-ξ) * δ ^ ξ) * S.card := by ring
      _ = _ := by rw [b, one_mul]
  · rw [hs, ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ,
      ← Real.rpow_add hδ]
    refine Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le ?_
    nlinarith [mul_pos hτ hg0]
