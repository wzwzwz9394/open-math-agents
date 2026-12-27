import OMAReductions.R_finance_two_unit_fixed_price_trade_R1

-- Credit: @bigdegenenergy
open MeasureTheory Set
open OMA.S_finance_two_unit_fixed_price_trade

private lemma gain_nonneg (b s z : ℝ) : 0 ≤ unitGain b s z := by
  unfold unitGain
  split_ifs with h
  · exact sub_nonneg.mpr (h.1.trans h.2)
  · exact le_rfl

private lemma gain_le_surplus (b s z : ℝ) : unitGain b s z ≤ max b s - s := by
  unfold unitGain
  split_ifs
  · exact sub_le_sub_right (le_max_left _ _) _
  · exact sub_nonneg.mpr (le_max_right _ _)

private lemma gain_at_cost (b s : ℝ) : unitGain b s s = max b s - s := by
  by_cases h : s ≤ b
  · simp [unitGain, h]
  · simp [unitGain, h, max_eq_right (le_of_not_ge h)]

private lemma two_prices (b s : ℝ × ℝ) (hs : 0 < s.1) (hs' : s.1 ≤ s.2)
    (hb : b.2 ≤ b.1) :
    3 * (max b.1 s.1 + max b.2 s.2) ≤ 4 * (s.1 + s.2) +
      2 * (unitGain b.1 s.1 s.1 + unitGain b.2 s.2 s.1) +
      2 * (unitGain b.1 s.1 s.2 + unitGain b.2 s.2 s.2) := by
  rw [gain_at_cost b.1 s.1, gain_at_cost b.2 s.2]
  have hn := gain_nonneg b.2 s.2 s.1
  by_cases h : s.2 ≤ b.1
  · rw [max_eq_left (hs'.trans h)]
    have he : unitGain b.1 s.1 s.2 = b.1 - s.1 := by simp [unitGain, hs', h]
    have hm : max b.2 s.2 ≤ b.1 := max_le hb h
    rw [he]
    linarith
  · have hm : max b.1 s.1 ≤ s.2 := max_le (le_of_not_ge h) hs'
    have he : unitGain b.1 s.1 s.2 = 0 := by simp [unitGain, h]
    rw [he, max_eq_right (hb.trans (le_of_not_ge h))]
    linarith

private lemma integrable_gain {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (hm : Measurable f)
    (s z : ℝ) : Integrable (fun x => unitGain (f x) s z) μ := by
  by_cases h : s ≤ z
  · have hs : MeasurableSet {x : α | z ≤ f x} := measurableSet_le measurable_const hm
    have hi : Integrable (fun x => if z ≤ f x then f x - s else 0) μ :=
      (hf.sub (integrable_const s)).indicator hs
    simpa [unitGain, h] using hi
  · simp [unitGain, h]

private lemma integrable_welfare {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (s : ℝ) :
    Integrable (fun x => max (f x) s) μ := by
  have he (b : ℝ) : s + max (b - s) 0 = max b s := by
    by_cases h : s ≤ b
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_right (le_of_not_ge h), max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), add_zero]
  have hi : Integrable (fun x => s + max (f x - s) 0) μ :=
    (integrable_const s).add (hf.sub (integrable_const s)).pos_part
  simpa only [he] using hi

theorem OMA.solution : OMA.R_finance_two_unit_fixed_price_trade_R1.H1 := by
  intro I s hv hs
  rcases hv with ⟨hp, _, hb, hc, hb1, hb2, _, _⟩
  let : IsProbabilityMeasure I.buyer := hp
  rw [hs] at hc
  have hsc : 0 < s.1 ∧ s.1 ≤ s.2 :=
    (ae_dirac_iff (p := fun q : ℝ × ℝ => 0 < q.1 ∧ q.1 ≤ q.2)
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_snd))).mp hc
  let C : ℝ := s.1 + s.2
  let W : ℝ × ℝ → ℝ := fun b => max b.1 s.1 + max b.2 s.2
  let F (z : ℝ) : ℝ × ℝ → ℝ := fun b => unitGain b.1 s.1 z + unitGain b.2 s.2 z
  have hj : I.joint = Measure.map (fun b => (b, s)) I.buyer := by
    rw [Instance.joint, hs, Measure.prod_dirac]
  have hC : I.sellerWelfare = C := by
    rw [Instance.sellerWelfare, hs, integral_dirac]
  have hW : I.optimalWelfare = ∫ b, W b ∂I.buyer := by
    rw [Instance.optimalWelfare, hj, (measurableEmbedding_prod_mk_right s).integral_map]
  have hF (z : ℝ) : I.priceGain z = ∫ b, F z b ∂I.buyer := by
    rw [Instance.priceGain, hj, (measurableEmbedding_prod_mk_right s).integral_map]
  have iW : Integrable W I.buyer :=
    (integrable_welfare hb1 s.1).add (integrable_welfare hb2 s.2)
  have iF (z : ℝ) : Integrable (F z) I.buyer :=
    (integrable_gain hb1 measurable_fst s.1 z).add (integrable_gain hb2 measurable_snd s.2 z)
  have hCW : C ≤ I.optimalWelfare := by
    have h := integral_mono (integrable_const C) iW (fun b =>
      add_le_add (le_max_right b.1 s.1) (le_max_right b.2 s.2))
    simpa [hW] using h
  have hCp : 0 < C := add_pos hsc.1 (hsc.1.trans_le hsc.2)
  have hbound : BddAbove (I.priceGain '' Ici 0) := by
    refine ⟨I.optimalWelfare, ?_⟩
    rintro y ⟨z, _, rfl⟩
    rw [hF, hW]
    apply integral_mono (iF z) iW
    intro b
    change unitGain b.1 s.1 z + unitGain b.2 s.2 z ≤ W b
    have h := add_le_add (gain_le_surplus b.1 s.1 z) (gain_le_surplus b.2 s.2 z)
    dsimp [W]
    dsimp [C] at hCp
    linarith
  have hbest (z : ℝ) (hz : 0 ≤ z) : I.priceGain z ≤ I.bestGain :=
    le_csSup hbound ⟨z, hz, rfl⟩
  have h1 := hbest s.1 hsc.1.le
  have h2 := hbest s.2 (hsc.1.le.trans hsc.2)
  have h := integral_mono_ae (iW.const_mul 3)
    (((integrable_const (4 * C)).add ((iF s.1).const_mul 2)).add ((iF s.2).const_mul 2))
    (by
      filter_upwards [hb] with b hb'
      exact two_prices b s hsc.1 hsc.2 hb'.2)
  have houter :
      (∫ b, (4 * C + 2 * F s.1 b) + 2 * F s.2 b ∂I.buyer) =
        (∫ b, 4 * C + 2 * F s.1 b ∂I.buyer) + (∫ b, 2 * F s.2 b ∂I.buyer) :=
    integral_add ((integrable_const (4 * C)).add ((iF s.1).const_mul 2)) ((iF s.2).const_mul 2)
  have hinner : (∫ b, 4 * C + 2 * F s.1 b ∂I.buyer) =
      (∫ _ : ℝ × ℝ, 4 * C ∂I.buyer) + (∫ b, 2 * F s.1 b ∂I.buyer) :=
    integral_add (integrable_const (4 * C)) ((iF s.1).const_mul 2)
  change (∫ b, 3 * W b ∂I.buyer) ≤ (∫ b, 4 * C + 2 * F s.1 b + 2 * F s.2 b ∂I.buyer) at h
  rw [houter, hinner, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul, ← hW, ← hF, ← hF] at h
  rw [Instance.bestRatio, le_div_iff₀ (hCp.trans_le hCW), hC]
  linarith
