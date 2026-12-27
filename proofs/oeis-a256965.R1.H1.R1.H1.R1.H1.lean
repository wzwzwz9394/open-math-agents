import OMAReductions.R_oeis_a256965_R1_H1_R1_H1_R1

-- Proof of oeis-a256965.R1.H1.R1.H1.R1.H1
-- Credit: @zebramaster

/-!
Uniform polygonal-chord approximation of compact subsets of countable unions of
Lipschitz curves in the plane.

Given a compact set `K` of finite 1-dimensional Hausdorff measure covered by
countably many Lipschitz images of `[0, 1]`, we:
1. Disjointify and exhaust `K` up to arbitrarily small 1-dimensional Hausdorff
   measure by finitely many compact pieces `C_m`, each contained in a single
   Lipschitz curve `f_m '' [0, 1]`.
2. Construct a Borel first-hitting selector `S ⊆ [0, 1]` on which `f` is
   injective and `f '' S = C`, approximate `S` from within by a compact `S₀`
   and from without by an open `U`, and cover `S₀` by fine grid intervals inside `U`.
3. Bound the sum of `eVariationOn f` over those grid intervals by `μH[1] C + δ / 2`,
   using an elementary lower bound `edist (f t) (f s) ≤ μH[1] (f '' [t, s))`
   and disjointness on `S₀`.
4. Subdivide each grid interval into chords whose lengths approximate the total
   variation, and bound the directional projection overhang uniformly in all unit
   vectors `w` via an elementary 3-segment Euclidean inequality and Cauchy-Schwarz.
-/

namespace OeisA256965H1Proof

open Filter Finset MeasureTheory OMA.S_oeis_a256965 OMA.R_oeis_a256965_R1_H1_R1
open scoped Topology ENNReal NNReal

private lemma hausdorffMeasure_singleton_zero (x : P) : μH[1] ({x} : Set P) = 0 := by
  have hlip : LipschitzWith 0 (fun _ : ℝ => x) := LipschitzWith.const x
  have hle := hlip.hausdorffMeasure_image_le (show (0 : ℝ) ≤ 1 by norm_num) ({0} : Set ℝ)
  have himg : (fun _ : ℝ => x) '' ({0} : Set ℝ) = {x} := by simp
  rw [himg, ENNReal.coe_zero, ENNReal.zero_rpow_of_pos zero_lt_one, zero_mul] at hle
  exact nonpos_iff_eq_zero.mp hle

private lemma edist_le_hausdorffMeasure_image_Ico
    {f : ℝ → P} (hf : Continuous f) {t s : ℝ} (hts : t ≤ s) :
    edist (f t) (f s) ≤ μH[1] (f '' Set.Ico t s) := by
  rcases hts.eq_or_lt with rfl | hlt
  · simp
  let g : P → ℝ := fun x => dist (f t) x
  have hglip : LipschitzWith 1 g := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    dsimp only [g]
    rw [dist_comm (f t) x, dist_comm (f t) y]
    exact abs_dist_sub_le x y (f t)
  have hmeas : volume (g '' (f '' Set.Icc t s)) ≤ μH[1] (f '' Set.Icc t s) := by
    simpa only [hausdorffMeasure_real, ENNReal.coe_one, ENNReal.one_rpow, one_mul] using
      hglip.hausdorffMeasure_image_le (show (0 : ℝ) ≤ 1 by norm_num) (f '' Set.Icc t s)
  have hivt : Set.Icc (0 : ℝ) (dist (f t) (f s)) ⊆ g '' (f '' Set.Icc t s) := by
    have hcont : ContinuousOn (g ∘ f) (Set.Icc t s) :=
      (hglip.continuous.comp hf).continuousOn
    have h0 : (g ∘ f) t = 0 := by simp [g]
    have h1 : (g ∘ f) s = dist (f t) (f s) := rfl
    rw [← Set.image_comp, ← h0, ← h1]
    exact intermediate_value_Icc hts hcont
  have hIcc : edist (f t) (f s) ≤ μH[1] (f '' Set.Icc t s) := by
    calc
      edist (f t) (f s) = ENNReal.ofReal (dist (f t) (f s)) := edist_dist _ _
      _ = volume (Set.Icc (0 : ℝ) (dist (f t) (f s))) := by
        rw [Real.volume_Icc, sub_zero]
      _ ≤ volume (g '' (f '' Set.Icc t s)) := measure_mono hivt
      _ ≤ μH[1] (f '' Set.Icc t s) := hmeas
  have hsplit : f '' Set.Icc t s ⊆ f '' Set.Ico t s ∪ {f s} := by
    rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩
    rcases hr2.eq_or_lt with rfl | hrl
    · exact Or.inr rfl
    · exact Or.inl ⟨r, ⟨hr1, hrl⟩, rfl⟩
  calc
    edist (f t) (f s) ≤ μH[1] (f '' Set.Icc t s) := hIcc
    _ ≤ μH[1] (f '' Set.Ico t s ∪ {f s}) := measure_mono hsplit
    _ ≤ μH[1] (f '' Set.Ico t s) + μH[1] {f s} := measure_union_le _ _
    _ = μH[1] (f '' Set.Ico t s) := by rw [hausdorffMeasure_singleton_zero, add_zero]

private lemma measurableSet_image_Ico_inter_compact
    {f : ℝ → P} (hf : Continuous f) {S₀ : Set ℝ} (hS₀ : IsCompact S₀) (a b : ℝ) :
    MeasurableSet (f '' (Set.Ico a b ∩ S₀)) := by
  have hIco : Set.Ico a b = ⋃ m : ℕ, Set.Icc a (b - 1 / ((m : ℝ) + 1)) := by
    ext x
    simp only [Set.mem_Ico, Set.mem_iUnion, Set.mem_Icc]
    constructor
    · rintro ⟨hax, hxb⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hxb)
      exact ⟨m, hax, by linarith⟩
    · rintro ⟨m, hax, hxm⟩
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact ⟨hax, by linarith⟩
  have heq : f '' (Set.Ico a b ∩ S₀) =
      ⋃ m : ℕ, f '' (Set.Icc a (b - 1 / ((m : ℝ) + 1)) ∩ S₀) := by
    rw [hIco, Set.iUnion_inter, Set.image_iUnion]
  rw [heq]
  refine MeasurableSet.iUnion fun m => ?_
  exact ((hS₀.inter_left isClosed_Icc).image hf).measurableSet

private lemma exists_borel_injective_selector
    {C : Set P} (hC : IsCompact C) {f : ℝ → P} (hf : Continuous f)
    (hsub : C ⊆ f '' Set.Icc 0 1) :
    ∃ S : Set ℝ, S ⊆ Set.Icc 0 1 ∧ MeasurableSet S ∧ f '' S = C ∧ Set.InjOn f S := by
  let T : Set ℝ := Set.Icc 0 1 ∩ f ⁻¹' C
  have hTcomp : IsCompact T := isCompact_Icc.inter_right (hC.isClosed.preimage hf)
  let S : Set ℝ := {t ∈ T | ∀ s ∈ Set.Icc (0 : ℝ) 1, s < t → f s ≠ f t}
  refine ⟨S, fun t ht => ht.1.1, ?_, ?_, ?_⟩
  · let B : ℕ → Set ℝ := fun k =>
      Prod.fst '' {p : ℝ × ℝ | p ∈ T ×ˢ Set.Icc (0 : ℝ) 1 ∧
        p.2 + 1 / ((k : ℝ) + 1) ≤ p.1 ∧ f p.2 = f p.1}
    have hBclosed : ∀ k, IsClosed (B k) := by
      intro k
      have hcomp : IsCompact {p : ℝ × ℝ | p ∈ T ×ˢ Set.Icc (0 : ℝ) 1 ∧
          p.2 + 1 / ((k : ℝ) + 1) ≤ p.1 ∧ f p.2 = f p.1} := by
        have h1 : IsClosed {p : ℝ × ℝ | p.2 + 1 / ((k : ℝ) + 1) ≤ p.1} :=
          isClosed_le (continuous_snd.add continuous_const) continuous_fst
        have h2 : IsClosed {p : ℝ × ℝ | f p.2 = f p.1} :=
          isClosed_eq (hf.comp continuous_snd) (hf.comp continuous_fst)
        exact (hTcomp.prod isCompact_Icc).inter_right (h1.inter h2)
      exact (hcomp.image continuous_fst).isClosed
    have hSdiff : S = T \ ⋃ k : ℕ, B k := by
      ext t
      simp only [S, B, Set.mem_sdiff, Set.mem_iUnion, Set.mem_image, Set.mem_prod,
        Prod.exists, exists_and_right, exists_eq_right, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨htT, hmin⟩
        refine ⟨htT, ?_⟩
        rintro ⟨k, s, ⟨_, hs⟩, hle, hfeq⟩
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        exact hmin s hs (by linarith) hfeq
      · rintro ⟨htT, hnot⟩
        refine ⟨htT, fun s hs hst hfeq => ?_⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hst)
        exact hnot ⟨k, s, ⟨htT, hs⟩, by linarith, hfeq⟩
    rw [hSdiff]
    exact hTcomp.measurableSet.diff (MeasurableSet.iUnion fun k => (hBclosed k).measurableSet)
  · apply Set.Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ht.1.2
    · intro x hx
      let F : Set ℝ := Set.Icc 0 1 ∩ f ⁻¹' {x}
      have hFcomp : IsCompact F :=
        isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
      have hFne : F.Nonempty := by
        obtain ⟨t, ht, hft⟩ := hsub hx
        exact ⟨t, ht, hft⟩
      obtain ⟨t, htF, htmin⟩ := hFcomp.exists_isMinOn hFne continuousOn_id
      refine ⟨t, ⟨⟨htF.1, ?_⟩, ?_⟩, htF.2⟩
      · have hft : f t = x := htF.2
        rw [Set.mem_preimage, hft]
        exact hx
      · intro s hs hst hfeq
        have hsF : s ∈ F := ⟨hs, hfeq.trans htF.2⟩
        have hle : t ≤ s := htmin hsF
        linarith
  · intro t₁ ht₁ t₂ ht₂ hfeq
    rcases lt_trichotomy t₁ t₂ with h | rfl | h
    · exact False.elim (ht₂.2 t₁ ht₁.1.1 h hfeq)
    · rfl
    · exact False.elim (ht₁.2 t₂ ht₂.1.1 h hfeq.symm)

private lemma eVariationOn_Icc_le_of_injOn
    {f : ℝ → P} {M : ℝ≥0} (hf : LipschitzWith M f)
    {S₀ : Set ℝ} (hS₀ : IsCompact S₀) (hinj : Set.InjOn f S₀)
    {a b : ℝ} :
    eVariationOn f (Set.Icc a b) ≤
      μH[1] (f '' (Set.Ico a b ∩ S₀)) + (M : ℝ≥0∞) * volume (Set.Ico a b \ S₀) := by
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨n, ⟨u, hu_strict, hu_mem⟩⟩ => ?_
  have hstep : ∀ k ∈ Finset.range n,
      edist (f (u (k + 1))) (f (u k)) ≤
        μH[1] (f '' (Set.Ico (u k) (u (k + 1)) ∩ S₀)) +
          (M : ℝ≥0∞) * volume (Set.Ico (u k) (u (k + 1)) \ S₀) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hlt : u k < u (k + 1) :=
      hu_strict (by simp; omega) (by simp; omega) (Nat.lt_succ_self k)
    have h1 : edist (f (u (k + 1))) (f (u k)) ≤ μH[1] (f '' Set.Ico (u k) (u (k + 1))) := by
      rw [edist_comm]
      exact edist_le_hausdorffMeasure_image_Ico hf.continuous hlt.le
    have hcov : f '' Set.Ico (u k) (u (k + 1)) ⊆
        f '' (Set.Ico (u k) (u (k + 1)) ∩ S₀) ∪ f '' (Set.Ico (u k) (u (k + 1)) \ S₀) := by
      rintro _ ⟨r, hr, rfl⟩
      by_cases hrS : r ∈ S₀
      · exact Or.inl ⟨r, ⟨hr, hrS⟩, rfl⟩
      · exact Or.inr ⟨r, ⟨hr, hrS⟩, rfl⟩
    have hlip_bound :
        μH[1] (f '' (Set.Ico (u k) (u (k + 1)) \ S₀)) ≤
          (M : ℝ≥0∞) * volume (Set.Ico (u k) (u (k + 1)) \ S₀) := by
      simpa only [hausdorffMeasure_real, ENNReal.rpow_one] using
        hf.hausdorffMeasure_image_le (show (0 : ℝ) ≤ 1 by norm_num)
          (Set.Ico (u k) (u (k + 1)) \ S₀)
    exact h1.trans ((measure_mono hcov).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl hlip_bound)))
  have hsum_le :
      (∑ k ∈ Finset.range n, edist (f (u (k + 1))) (f (u k))) ≤
        (∑ k ∈ Finset.range n, μH[1] (f '' (Set.Ico (u k) (u (k + 1)) ∩ S₀))) +
          (M : ℝ≥0∞) * ∑ k ∈ Finset.range n, volume (Set.Ico (u k) (u (k + 1)) \ S₀) := by
    calc
      _ ≤ ∑ k ∈ Finset.range n,
            (μH[1] (f '' (Set.Ico (u k) (u (k + 1)) ∩ S₀)) +
              (M : ℝ≥0∞) * volume (Set.Ico (u k) (u (k + 1)) \ S₀)) :=
        Finset.sum_le_sum hstep
      _ = (∑ k ∈ Finset.range n, μH[1] (f '' (Set.Ico (u k) (u (k + 1)) ∩ S₀))) +
            (M : ℝ≥0∞) * ∑ k ∈ Finset.range n, volume (Set.Ico (u k) (u (k + 1)) \ S₀) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hdisj_Ico : Set.Pairwise (Finset.range n : Set ℕ) fun i j =>
      Disjoint (Set.Ico (u i) (u (i + 1))) (Set.Ico (u j) (u (j + 1))) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · have hle : u (i + 1) ≤ u j := by
        rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with heq | hlt'
        · rw [heq]
        · exact (hu_strict (by simp; omega) (by simp; omega) hlt').le
      linarith [hxi.2, hxj.1]
    · have hle : u (j + 1) ≤ u i := by
        rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with heq | hlt'
        · rw [heq]
        · exact (hu_strict (by simp; omega) (by simp; omega) hlt').le
      linarith [hxj.2, hxi.1]
  have hsub_Ico : ∀ k ∈ Finset.range n, Set.Ico (u k) (u (k + 1)) ⊆ Set.Ico a b := by
    intro k hk x hx
    rw [Finset.mem_range] at hk
    have ha : a ≤ u k := (hu_mem k (by simp; omega)).1
    have hb : u (k + 1) ≤ b := (hu_mem (k + 1) (by simp; omega)).2
    exact ⟨ha.trans hx.1, hx.2.trans_le hb⟩
  have hfirst :
      (∑ k ∈ Finset.range n, μH[1] (f '' (Set.Ico (u k) (u (k + 1)) ∩ S₀))) ≤
        μH[1] (f '' (Set.Ico a b ∩ S₀)) := by
    have hdisj : Set.Pairwise (Finset.range n : Set ℕ) fun i j =>
        Disjoint (f '' (Set.Ico (u i) (u (i + 1)) ∩ S₀))
          (f '' (Set.Ico (u j) (u (j + 1)) ∩ S₀)) := by
      intro i hi j hj hij
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨r₁, ⟨hr₁, hr₁S⟩, rfl⟩ ⟨r₂, ⟨hr₂, hr₂S⟩, hfeq⟩
      have hr : r₁ = r₂ := hinj hr₁S hr₂S hfeq.symm
      subst hr
      exact Set.disjoint_left.mp (hdisj_Ico hi hj hij) hr₁ hr₂
    rw [← measure_biUnion_finset hdisj (fun k _ =>
      measurableSet_image_Ico_inter_compact hf.continuous hS₀ _ _)]
    refine measure_mono ?_
    refine Set.iUnion₂_subset fun k hk => ?_
    exact Set.image_mono (Set.inter_subset_inter_left S₀ (hsub_Ico k hk))
  have hsecond :
      (∑ k ∈ Finset.range n, volume (Set.Ico (u k) (u (k + 1)) \ S₀)) ≤
        volume (Set.Ico a b \ S₀) := by
    have hdisj : Set.Pairwise (Finset.range n : Set ℕ) fun i j =>
        Disjoint (Set.Ico (u i) (u (i + 1)) \ S₀) (Set.Ico (u j) (u (j + 1)) \ S₀) := by
      intro i hi j hj hij
      exact (hdisj_Ico hi hj hij).mono Set.sdiff_subset Set.sdiff_subset
    rw [← measure_biUnion_finset hdisj (fun k _ =>
      measurableSet_Ico.diff hS₀.measurableSet)]
    refine measure_mono ?_
    refine Set.iUnion₂_subset fun k hk => ?_
    exact Set.sdiff_subset_sdiff_left (hsub_Ico k hk)
  exact hsum_le.trans (add_le_add hfirst (by gcongr))

private lemma vector_proj_overhang
    (v₁ v₂ v₃ w : P) (L : ℝ) (hw : ‖w‖ = 1)
    (hL : ‖v₁‖ + ‖v₂‖ + ‖v₃‖ ≤ L) (hA : 0 ≤ inner ℝ w v₂) :
    inner ℝ w v₂ - |inner ℝ w (v₁ + v₂ + v₃)| ≤
      Real.sqrt (L ^ 2 - ‖v₁ + v₂ + v₃‖ ^ 2) := by
  let A : ℝ := inner ℝ w v₂
  let X : ℝ := inner ℝ w (v₁ + v₂ + v₃)
  let B : ℝ := |X|
  let d : ℝ := ‖v₁ + v₂ + v₃‖
  change A - B ≤ Real.sqrt (L ^ 2 - d ^ 2)
  by_cases hAB : A ≤ B
  · exact (sub_nonpos.mpr hAB).trans (Real.sqrt_nonneg _)
  push Not at hAB
  have hsub_nonneg : 0 ≤ A - B := by linarith
  have hB_nonneg : 0 ≤ B := abs_nonneg X
  rw [← Real.sqrt_sq hsub_nonneg]
  refine Real.sqrt_le_sqrt ?_
  have pyth : ∀ v : P, (inner ℝ w v) ^ 2 + ‖v - (inner ℝ w v) • w‖ ^ 2 = ‖v‖ ^ 2 := by
    intro v
    have h1 : ‖v - (inner ℝ w v) • w‖ ^ 2 =
        ‖v‖ ^ 2 - 2 * inner ℝ v ((inner ℝ w v) • w) + ‖(inner ℝ w v) • w‖ ^ 2 :=
      norm_sub_sq_real v ((inner ℝ w v) • w)
    have h2 : inner ℝ v ((inner ℝ w v) • w) = (inner ℝ w v) ^ 2 := by
      rw [real_inner_smul_right, real_inner_comm, sq]
    have h3 : ‖(inner ℝ w v) • w‖ ^ 2 = (inner ℝ w v) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs]
    linarith
  let x₁ : ℝ := inner ℝ w v₁
  let x₂ : ℝ := inner ℝ w v₂
  let x₃ : ℝ := inner ℝ w v₃
  let y₁ : P := v₁ - x₁ • w
  let y₂ : P := v₂ - x₂ • w
  let y₃ : P := v₃ - x₃ • w
  have hX : X = x₁ + x₂ + x₃ := by
    simp [X, x₁, x₂, x₃, inner_add_right]
  have hy_sum : (v₁ + v₂ + v₃) - X • w = y₁ + y₂ + y₃ := by
    simp only [y₁, y₂, y₃, hX, add_smul]
    abel
  have hd_sq : d ^ 2 = B ^ 2 + ‖y₁ + y₂ + y₃‖ ^ 2 := by
    have hp := pyth (v₁ + v₂ + v₃)
    change X ^ 2 + ‖(v₁ + v₂ + v₃) - X • w‖ ^ 2 = d ^ 2 at hp
    rw [hy_sum, ← sq_abs X] at hp
    linarith
  have hp1 : x₁ ^ 2 + ‖y₁‖ ^ 2 = ‖v₁‖ ^ 2 := pyth v₁
  have hp2 : x₂ ^ 2 + ‖y₂‖ ^ 2 = ‖v₂‖ ^ 2 := pyth v₂
  have hp3 : x₃ ^ 2 + ‖y₃‖ ^ 2 = ‖v₃‖ ^ 2 := pyth v₃
  have hx_bound : 2 * A - B ≤ |x₁| + |x₂| + |x₃| := by
    have hXleB : X ≤ B := le_abs_self X
    have h13 : A - X ≤ |x₁ + x₃| := by
      have : A - X = -(x₁ + x₃) := by
        change x₂ - X = -(x₁ + x₃)
        linarith
      rw [this]
      exact neg_le_abs _
    have htri : |x₁ + x₃| ≤ |x₁| + |x₃| := abs_add_le x₁ x₃
    have hx2 : |x₂| = A := abs_of_nonneg hA
    linarith
  have hx_sq : B ^ 2 + (A - B) ^ 2 ≤ (|x₁| + |x₂| + |x₃|) ^ 2 := by
    have h1 : (2 * A - B) ^ 2 ≤ (|x₁| + |x₂| + |x₃|) ^ 2 := by
      nlinarith only [hx_bound, hAB, hB_nonneg]
    have h2 : B ^ 2 + (A - B) ^ 2 ≤ (2 * A - B) ^ 2 := by
      nlinarith only [hAB, hB_nonneg]
    linarith
  have hy_sq : ‖y₁ + y₂ + y₃‖ ^ 2 ≤ (‖y₁‖ + ‖y₂‖ + ‖y₃‖) ^ 2 := by
    have htri : ‖y₁ + y₂ + y₃‖ ≤ ‖y₁‖ + ‖y₂‖ + ‖y₃‖ :=
      (norm_add_le (y₁ + y₂) y₃).trans (add_le_add (norm_add_le y₁ y₂) le_rfl)
    have hnn : 0 ≤ ‖y₁ + y₂ + y₃‖ := norm_nonneg _
    nlinarith only [htri, hnn]
  have hcs2 : ∀ (a₁ b₁ r₁ a₂ b₂ r₂ : ℝ),
      0 ≤ a₁ → 0 ≤ b₁ → 0 ≤ r₁ → 0 ≤ a₂ → 0 ≤ b₂ → 0 ≤ r₂ →
      a₁ ^ 2 + b₁ ^ 2 = r₁ ^ 2 → a₂ ^ 2 + b₂ ^ 2 = r₂ ^ 2 →
      a₁ * a₂ + b₁ * b₂ ≤ r₁ * r₂ := by
    intro a₁ b₁ r₁ a₂ b₂ r₂ ha₁ hb₁ hr₁ ha₂ hb₂ hr₂ h1 h2
    have hsq : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (r₁ * r₂) ^ 2 := by
      have hid : (a₁ * a₂ + b₁ * b₂) ^ 2 + (a₁ * b₂ - b₁ * a₂) ^ 2 =
          (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by ring
      rw [h1, h2] at hid
      nlinarith only [hid, sq_nonneg (a₁ * b₂ - b₁ * a₂)]
    have hnn1 : 0 ≤ a₁ * a₂ + b₁ * b₂ := add_nonneg (mul_nonneg ha₁ ha₂) (mul_nonneg hb₁ hb₂)
    have hnn2 : 0 ≤ r₁ * r₂ := mul_nonneg hr₁ hr₂
    nlinarith only [hsq, hnn1, hnn2]
  have h12 := hcs2 |x₁| ‖y₁‖ ‖v₁‖ |x₂| ‖y₂‖ ‖v₂‖
    (abs_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (abs_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (by rwa [sq_abs]) (by rwa [sq_abs])
  have h13 := hcs2 |x₁| ‖y₁‖ ‖v₁‖ |x₃| ‖y₃‖ ‖v₃‖
    (abs_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (abs_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (by rwa [sq_abs]) (by rwa [sq_abs])
  have h23 := hcs2 |x₂| ‖y₂‖ ‖v₂‖ |x₃| ‖y₃‖ ‖v₃‖
    (abs_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (abs_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (by rwa [sq_abs]) (by rwa [sq_abs])
  have hsum_sq : (|x₁| + |x₂| + |x₃|) ^ 2 + (‖y₁‖ + ‖y₂‖ + ‖y₃‖) ^ 2 ≤
      (‖v₁‖ + ‖v₂‖ + ‖v₃‖) ^ 2 := by
    have hexp : (|x₁| + |x₂| + |x₃|) ^ 2 + (‖y₁‖ + ‖y₂‖ + ‖y₃‖) ^ 2 =
        (x₁ ^ 2 + ‖y₁‖ ^ 2) + (x₂ ^ 2 + ‖y₂‖ ^ 2) + (x₃ ^ 2 + ‖y₃‖ ^ 2) +
          2 * (|x₁| * |x₂| + ‖y₁‖ * ‖y₂‖) +
          2 * (|x₁| * |x₃| + ‖y₁‖ * ‖y₃‖) +
          2 * (|x₂| * |x₃| + ‖y₂‖ * ‖y₃‖) := by
      rw [← sq_abs x₁, ← sq_abs x₂, ← sq_abs x₃]
      ring
    have hrhs : (‖v₁‖ + ‖v₂‖ + ‖v₃‖) ^ 2 =
        ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + ‖v₃‖ ^ 2 +
          2 * (‖v₁‖ * ‖v₂‖) + 2 * (‖v₁‖ * ‖v₃‖) + 2 * (‖v₂‖ * ‖v₃‖) := by
      ring
    linarith
  have hL_sq : (‖v₁‖ + ‖v₂‖ + ‖v₃‖) ^ 2 ≤ L ^ 2 := by
    have hnn : 0 ≤ ‖v₁‖ + ‖v₂‖ + ‖v₃‖ := by positivity
    nlinarith
  linarith

private lemma chord_proj_overhang
    {f : ℝ → P} (hf : Continuous f) {t s : ℝ} (hts : t ≤ s)
    (hbv : BoundedVariationOn f (Set.Icc t s))
    (w : P) (hw : ‖w‖ = 1) :
    volume (((fun x : P => inner ℝ w x) '' (f '' Set.Icc t s)) \
      Set.uIcc (inner ℝ w (f t)) (inner ℝ w (f s))) ≤
      ENNReal.ofReal (Real.sqrt ((eVariationOn f (Set.Icc t s)).toReal ^ 2 -
        dist (f t) (f s) ^ 2)) := by
  let φ : ℝ → ℝ := fun r => inner ℝ w (f r)
  have hφ : ContinuousOn φ (Set.Icc t s) :=
    ((innerSL ℝ w).continuous.comp hf).continuousOn
  have hne : (Set.Icc t s).Nonempty := ⟨t, Set.left_mem_Icc.mpr hts⟩
  obtain ⟨u_min, hmin_mem, hmin⟩ := isCompact_Icc.exists_isMinOn hne hφ
  obtain ⟨u_max, hmax_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hφ
  let m₁ : ℝ := min (φ t) (φ s)
  let m₂ : ℝ := max (φ t) (φ s)
  have ht_mem : t ∈ Set.Icc t s := Set.left_mem_Icc.mpr hts
  have hs_mem : s ∈ Set.Icc t s := Set.right_mem_Icc.mpr hts
  have hmin_le : φ u_min ≤ m₁ := le_min (hmin ht_mem) (hmin hs_mem)
  have hle_max : m₂ ≤ φ u_max := max_le (hmax ht_mem) (hmax hs_mem)
  have hsub : ((fun x : P => inner ℝ w x) '' (f '' Set.Icc t s)) \
      Set.uIcc (φ t) (φ s) ⊆
      Set.Icc (φ u_min) m₁ ∪ Set.Icc m₂ (φ u_max) := by
    rintro y ⟨⟨_, ⟨r, hr, rfl⟩, rfl⟩, hnot⟩
    have hy1 : φ u_min ≤ φ r := hmin hr
    have hy2 : φ r ≤ φ u_max := hmax hr
    change φ r ∉ Set.Icc m₁ m₂ at hnot
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with hlt | hgt
    · exact Or.inl ⟨hy1, hlt.le⟩
    · exact Or.inr ⟨hgt.le, hy2⟩
  have hvol :
      volume (((fun x : P => inner ℝ w x) '' (f '' Set.Icc t s)) \
        Set.uIcc (φ t) (φ s)) ≤
        ENNReal.ofReal ((φ u_max - φ u_min) - |φ s - φ t|) := by
    calc
      _ ≤ volume (Set.Icc (φ u_min) m₁ ∪ Set.Icc m₂ (φ u_max)) := measure_mono hsub
      _ ≤ volume (Set.Icc (φ u_min) m₁) + volume (Set.Icc m₂ (φ u_max)) :=
        measure_union_le _ _
      _ = ENNReal.ofReal (m₁ - φ u_min) + ENNReal.ofReal (φ u_max - m₂) := by
        rw [Real.volume_Icc, Real.volume_Icc]
      _ = ENNReal.ofReal ((m₁ - φ u_min) + (φ u_max - m₂)) := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hmin_le) (sub_nonneg.mpr hle_max)]
      _ = ENNReal.ofReal ((φ u_max - φ u_min) - |φ s - φ t|) := by
        congr 1
        have hgap : m₂ - m₁ = |φ s - φ t| := by
          simp only [m₁, m₂]
          rcases le_total (φ t) (φ s) with h | h
          · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
          · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
            ring
        linarith
  refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
  have h3seg : ∀ p q : ℝ, t ≤ p → p ≤ q → q ≤ s →
      ‖f p - f t‖ + ‖f q - f p‖ + ‖f s - f q‖ ≤ (eVariationOn f (Set.Icc t s)).toReal := by
    intro p q htp hpq hqs
    let u : ℕ → ℝ := fun i =>
      if i = 0 then t else if i = 1 then p else if i = 2 then q else s
    have hu_mono : Monotone u := by
      intro i j hij
      dsimp only [u]
      split_ifs <;> first | omega | linarith
    have hu_mem : ∀ i, u i ∈ Set.Icc t s := by
      intro i
      dsimp only [u]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hsum := eVariationOn.sum_le (f := f) (n := 3) hu_mono hu_mem
    have h3 : (∑ i ∈ Finset.range 3, edist (f (u (i + 1))) (f (u i))) =
        ENNReal.ofReal (‖f p - f t‖ + ‖f q - f p‖ + ‖f s - f q‖) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add]
      simp only [u, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff,
        edist_dist, dist_eq_norm]
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (norm_nonneg _)]
    rw [h3] at hsum
    have hreal := ENNReal.toReal_mono hbv hsum
    rwa [ENNReal.toReal_ofReal (by positivity)] at hreal
  have hdist_eq : ‖f s - f t‖ = dist (f t) (f s) := by
    rw [dist_comm, dist_eq_norm]
  rcases le_total u_min u_max with hord | hord
  · have hL := h3seg u_min u_max hmin_mem.1 hord hmax_mem.2
    have hv := vector_proj_overhang (f u_min - f t) (f u_max - f u_min) (f s - f u_max)
      w (eVariationOn f (Set.Icc t s)).toReal hw hL (by
        rw [inner_sub_right]
        exact sub_nonneg.mpr (hmin hmax_mem))
    have hsum_v : (f u_min - f t) + (f u_max - f u_min) + (f s - f u_max) = f s - f t := by abel
    rw [hsum_v, hdist_eq, inner_sub_right, inner_sub_right] at hv
    exact hv
  · have hL := h3seg u_max u_min hmax_mem.1 hord hmin_mem.2
    have hnw : ‖-w‖ = 1 := by rwa [norm_neg]
    have hv := vector_proj_overhang (f u_max - f t) (f u_min - f u_max) (f s - f u_min)
      (-w) (eVariationOn f (Set.Icc t s)).toReal hnw hL (by
        have hle : inner ℝ w (f u_min) ≤ inner ℝ w (f u_max) := hmin hmax_mem
        rw [inner_neg_left, inner_sub_right]
        linarith)
    have hsum_v : (f u_max - f t) + (f u_min - f u_max) + (f s - f u_min) = f s - f t := by abel
    rw [hsum_v, hdist_eq, inner_neg_left, inner_neg_left, inner_sub_right, inner_sub_right,
      abs_neg] at hv
    linarith

private lemma exists_subdivision_Icc
    {f : ℝ → P} {M : ℝ≥0} (hf : LipschitzWith M f)
    {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η) :
    ∃ (m : ℕ) (u : ℕ → ℝ),
      Monotone u ∧ u 0 = a ∧ u m = b ∧
      (eVariationOn f (Set.Icc a b)).toReal -
        (∑ k ∈ Finset.range m, dist (f (u k)) (f (u (k + 1)))) ≤ η := by
  have hbv : BoundedVariationOn f (Set.Icc a b) := by
    have hle : eVariationOn f (Set.Icc a b) ≤ (M : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
      refine iSup_le fun ⟨n, ⟨v, hv_mono, hv_mem⟩⟩ => ?_
      calc
        ∑ i ∈ Finset.range n, edist (f (v (i + 1))) (f (v i))
            ≤ ∑ i ∈ Finset.range n, (M : ℝ≥0∞) * edist (v (i + 1)) (v i) :=
          Finset.sum_le_sum fun i _ => hf (v (i + 1)) (v i)
        _ = (M : ℝ≥0∞) * ∑ i ∈ Finset.range n, ENNReal.ofReal (v (i + 1) - v i) := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hv_mono (Nat.le_succ i)))]
        _ = (M : ℝ≥0∞) * ENNReal.ofReal (v n - v 0) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hv_mono (Nat.le_succ i))),
            Finset.sum_range_sub v n]
        _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
          gcongr
          · exact (hv_mem n).2
          · exact (hv_mem 0).1
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hle
  have hex : ∃ (n : ℕ) (v : ℕ → ℝ), Monotone v ∧ (∀ i, v i ∈ Set.Icc a b) ∧
      eVariationOn f (Set.Icc a b) ≤
        (∑ i ∈ Finset.range n, edist (f (v (i + 1))) (f (v i))) + ENNReal.ofReal η := by
    by_cases h0 : eVariationOn f (Set.Icc a b) = 0
    · refine ⟨0, fun _ => a, monotone_const, fun _ => Set.left_mem_Icc.mpr hab, ?_⟩
      simp [h0]
    · have hlt : eVariationOn f (Set.Icc a b) - ENNReal.ofReal η <
          eVariationOn f (Set.Icc a b) :=
        ENNReal.sub_lt_self hbv h0 (ENNReal.ofReal_pos.mpr hη).ne'
      rw [eVariationOn] at hlt
      obtain ⟨⟨n, v, hv_mono, hv_mem⟩, hgt⟩ := lt_iSup_iff.mp hlt
      refine ⟨n, v, hv_mono, hv_mem, ?_⟩
      exact tsub_le_iff_right.mp hgt.le
  obtain ⟨n, v, hv_mono, hv_mem, happrox⟩ := hex
  let u : ℕ → ℝ := fun i =>
    if i = 0 then a else if i ≤ n + 1 then v (i - 1) else b
  have hu_mono : Monotone u := by
    intro i j hij
    dsimp only [u]
    split_ifs with hi0 hj0 hj1 hi1 hj1'
    · exact le_rfl
    · exact (hv_mem (j - 1)).1
    · exact hab
    · omega
    · exact hv_mono (by omega)
    · exact (hv_mem (i - 1)).2
    · omega
    · omega
    · exact le_rfl
  have hu0 : u 0 = a := by simp [u]
  have hum : u (n + 2) = b := by simp [u]
  have hsum_ge :
      (∑ i ∈ Finset.range n, edist (f (v (i + 1))) (f (v i))) ≤
        ∑ k ∈ Finset.range (n + 2), edist (f (u (k + 1))) (f (u k)) := by
    have hshift :
        (∑ i ∈ Finset.range n, edist (f (v (i + 1))) (f (v i))) =
          ∑ k ∈ Finset.Ico 1 (n + 1), edist (f (u (k + 1))) (f (u k)) := by
      rw [Finset.range_eq_Ico]
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ico] at hi ⊢
        omega
      · intro i₁ _ i₂ _ h
        omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        exact ⟨k - 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        have h1 : u (i + 1) = v i := by
          simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [if_pos (by omega)]
          simp
        have h2 : u (i + 1 + 1) = v (i + 1) := by
          simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [if_pos (by omega)]
          simp
        rw [h1, h2]
    rw [hshift]
    refine Finset.sum_le_sum_of_subset ?_
    intro k hk
    simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
    omega
  have hle_enn :
      eVariationOn f (Set.Icc a b) ≤
        (∑ k ∈ Finset.range (n + 2), edist (f (u (k + 1))) (f (u k))) + ENNReal.ofReal η :=
    happrox.trans (add_le_add hsum_ge le_rfl)
  have hsum_eq :
      (∑ k ∈ Finset.range (n + 2), edist (f (u (k + 1))) (f (u k))) =
        ENNReal.ofReal (∑ k ∈ Finset.range (n + 2), dist (f (u k)) (f (u (k + 1)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [edist_comm, edist_dist]
  rw [hsum_eq, ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => dist_nonneg) hη.le] at hle_enn
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [ENNReal.toReal_ofReal (add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) hη.le)] at hreal
  exact ⟨n + 2, u, hu_mono, hu0, hum, by linarith⟩

private lemma Icc_subset_biUnion_subdivision_pos
    {u : ℕ → ℝ} {m : ℕ} (hpos : 0 < m)
    {a b : ℝ} (h0 : u 0 = a) (hm : u m = b) :
    Set.Icc a b ⊆ ⋃ k ∈ Finset.range m, Set.Icc (u k) (u (k + 1)) := by
  induction m generalizing b with
  | zero => omega
  | succ m ih =>
    intro x ⟨hax, hxb⟩
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
    · refine Set.mem_biUnion (Finset.mem_range.mpr Nat.zero_lt_one) ?_
      exact ⟨h0.symm ▸ hax, hm.symm ▸ hxb⟩
    · rcases le_total x (u m) with hle | hge
      · have hmem := ih hmpos rfl ⟨hax, hle⟩
        simp only [Set.mem_iUnion, Finset.mem_range] at hmem ⊢
        obtain ⟨k, hk, hxk⟩ := hmem
        exact ⟨k, Nat.lt_succ_of_lt hk, hxk⟩
      · simp only [Set.mem_iUnion, Finset.mem_range]
        exact ⟨m, Nat.lt_succ_self m, hge, hm.symm ▸ hxb⟩

private lemma sum_sqrt_sq_sub_sq_le
    {ι : Type*} (s : Finset ι) (L d : ι → ℝ)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hL : ∀ i ∈ s, d i ≤ L i) :
    (∑ i ∈ s, Real.sqrt (L i ^ 2 - d i ^ 2)) ≤
      Real.sqrt ((∑ i ∈ s, (L i - d i)) * (∑ i ∈ s, (L i + d i))) := by
  have hsum_nn : 0 ≤ ∑ i ∈ s, Real.sqrt (L i ^ 2 - d i ^ 2) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hsum_nn]
  refine Real.sqrt_le_sqrt ?_
  have hrew : (∑ i ∈ s, Real.sqrt (L i ^ 2 - d i ^ 2)) =
      ∑ i ∈ s, Real.sqrt (L i - d i) * Real.sqrt (L i + d i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : 0 ≤ L i - d i := sub_nonneg.mpr (hL i hi)
    rw [show L i ^ 2 - d i ^ 2 = (L i - d i) * (L i + d i) by ring, Real.sqrt_mul h1]
  rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (L i - d i)) (fun i => Real.sqrt (L i + d i))
  refine hcs.trans_eq ?_
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    exact Real.sq_sqrt (sub_nonneg.mpr (hL i hi))
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := hd i hi
    have := hL i hi
    exact Real.sq_sqrt (by linarith)

private lemma single_curve_approx
    (C : Set P) (hC : IsCompact C) (hCfin : μH[1] C ≠ ∞)
    (f : ℝ → P) (M : ℝ≥0) (hf : LipschitzWith M f) (hsub : C ⊆ f '' Set.Icc 0 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ l : List (P × P),
      (l.map (fun p => dist p.1 p.2)).sum ≤ (μH[1] C).toReal + δ ∧
      ∀ w : P, ‖w‖ = 1 →
        volume (((fun x : P => inner ℝ w x) '' C) \
          ⋃ p ∈ l, Set.uIcc (inner ℝ w p.1) (inner ℝ w p.2)) ≤ ENNReal.ofReal δ := by
  classical
  by_cases hM0 : M = 0
  · refine ⟨[], by simp [ENNReal.toReal_nonneg.trans (le_add_of_nonneg_right hδ.le)], ?_⟩
    intro w _
    have hconst : ∀ t : ℝ, f t = f 0 := by
      intro t
      have := hf.dist_le_mul t 0
      simp only [hM0, NNReal.coe_zero, zero_mul] at this
      exact dist_le_zero.mp this
    have hsub1 : ((fun x : P => inner ℝ w x) '' C) \
        ⋃ p ∈ ([] : List (P × P)), Set.uIcc (inner ℝ w p.1) (inner ℝ w p.2) ⊆
        {inner ℝ w (f 0)} := by
      rintro _ ⟨⟨x, hx, rfl⟩, _⟩
      obtain ⟨t, _, rfl⟩ := hsub hx
      simp [hconst t]
    exact (measure_mono hsub1).trans (by simp)
  have hMpos : (0 : ℝ) < (M : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hM0)
  obtain ⟨S, hSsub, hSmeas, hSimg, hSinj⟩ := exists_borel_injective_selector hC hf.continuous hsub
  have hSfin : volume S ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hSsub)
  have htol_pos : 0 < δ / (2 * (M : ℝ)) := by positivity
  obtain ⟨S₀, hS₀sub, hS₀comp, hS₀small⟩ :=
    hSmeas.exists_isCompact_sdiff_lt hSfin (ENNReal.ofReal_pos.mpr htol_pos).ne'
  have hS₀fin : volume S₀ ≠ ∞ := ne_top_of_le_ne_top hSfin (measure_mono hS₀sub)
  obtain ⟨U, hS₀U, hUopen, _, hUsmall⟩ :=
    hS₀comp.measurableSet.exists_isOpen_sdiff_lt hS₀fin (ENNReal.ofReal_pos.mpr htol_pos).ne'
  obtain ⟨ρ, hρpos, hthick⟩ := hS₀comp.exists_thickening_subset_open hUopen hS₀U
  obtain ⟨G, hG⟩ := exists_nat_one_div_lt hρpos
  let N : ℕ := G + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hinvN : 1 / (N : ℝ) < ρ := by simpa [N] using hG
  let aG : Fin N → ℝ := fun j => (j : ℝ) / (N : ℝ)
  let bG : Fin N → ℝ := fun j => ((j : ℝ) + 1) / (N : ℝ)
  have habG : ∀ j : Fin N, aG j ≤ bG j := fun j => by
    dsimp only [aG, bG]
    gcongr
    linarith
  let J : Finset (Fin N) :=
    Finset.univ.filter fun j => (Set.Icc (aG j) (bG j) ∩ S₀).Nonempty
  have hJsubU : ∀ j ∈ J, Set.Icc (aG j) (bG j) ⊆ U := by
    intro j hj x hx
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨t, htIcc, htS₀⟩ := hj
    refine hthick (Metric.mem_thickening_iff.mpr ⟨t, htS₀, ?_⟩)
    rw [Real.dist_eq, abs_lt]
    have hlen : bG j - aG j = 1 / (N : ℝ) := by
      dsimp only [aG, bG]; ring
    constructor <;> linarith [hx.1, hx.2, htIcc.1, htIcc.2]
  have hS₀cov : S₀ ⊆ ⋃ j ∈ J, Set.Icc (aG j) (bG j) := by
    intro t ht
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := hSsub (hS₀sub ht)
    have hex_j : ∃ j : Fin N, t ∈ Set.Icc (aG j) (bG j) := by
      by_cases ht1 : t = 1
      · refine ⟨⟨G, Nat.lt_succ_self G⟩, ?_⟩
        dsimp only [aG, bG]
        have hNcast : (N : ℝ) = (G : ℝ) + 1 := by simp [N]
        subst ht1
        constructor
        · rw [div_le_iff₀ hNpos]
          linarith
        · rw [le_div_iff₀ hNpos]
          linarith
      · have htlt : t < 1 := lt_of_le_of_ne ht01.2 ht1
        let k : ℕ := ⌊t * (N : ℝ)⌋₊
        have hklt : k < N := by
          rw [Nat.floor_lt (mul_nonneg ht01.1 hNpos.le)]
          nlinarith
        refine ⟨⟨k, hklt⟩, ?_⟩
        dsimp only [aG, bG]
        constructor
        · rw [div_le_iff₀ hNpos]
          exact Nat.floor_le (mul_nonneg ht01.1 hNpos.le)
        · rw [le_div_iff₀ hNpos]
          exact (Nat.lt_floor_add_one (t * (N : ℝ))).le
    obtain ⟨j, hj⟩ := hex_j
    have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, t, hj, ht⟩
    exact Set.mem_biUnion hjJ hj
  have hdisjG : Set.Pairwise (J : Set (Fin N)) fun i j =>
      Disjoint (Set.Ico (aG i) (bG i)) (Set.Ico (aG j) (bG j)) := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · have hle : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      have : bG i ≤ aG j := by dsimp only [aG, bG]; gcongr
      linarith [hxi.2, hxj.1]
    · have hle : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      have : bG j ≤ aG i := by dsimp only [aG, bG]; gcongr
      linarith [hxj.2, hxi.1]
  have hvar_sum :
      (∑ j ∈ J, eVariationOn f (Set.Icc (aG j) (bG j))) ≤
        μH[1] C + ENNReal.ofReal (δ / 2) := by
    have hper : ∀ j ∈ J,
        eVariationOn f (Set.Icc (aG j) (bG j)) ≤
          μH[1] (f '' (Set.Ico (aG j) (bG j) ∩ S₀)) +
            (M : ℝ≥0∞) * volume (Set.Ico (aG j) (bG j) \ S₀) :=
      fun j _ => eVariationOn_Icc_le_of_injOn hf hS₀comp (hSinj.mono hS₀sub)
    have hsum1 :
        (∑ j ∈ J, μH[1] (f '' (Set.Ico (aG j) (bG j) ∩ S₀))) ≤ μH[1] C := by
      have hdisj : Set.Pairwise (J : Set (Fin N)) fun i j =>
          Disjoint (f '' (Set.Ico (aG i) (bG i) ∩ S₀))
            (f '' (Set.Ico (aG j) (bG j) ∩ S₀)) := by
        intro i hi j hj hij
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨r₁, ⟨hr₁, hr₁S⟩, rfl⟩ ⟨r₂, ⟨hr₂, hr₂S⟩, hfeq⟩
        have hr : r₁ = r₂ := hSinj (hS₀sub hr₁S) (hS₀sub hr₂S) hfeq.symm
        subst hr
        exact Set.disjoint_left.mp (hdisjG hi hj hij) hr₁ hr₂
      rw [← measure_biUnion_finset hdisj (fun j _ =>
        measurableSet_image_Ico_inter_compact hf.continuous hS₀comp _ _)]
      refine measure_mono ?_
      refine Set.iUnion₂_subset fun j _ => ?_
      rw [← hSimg]
      exact Set.image_mono (Set.inter_subset_right.trans hS₀sub)
    have hsum2 :
        (M : ℝ≥0∞) * (∑ j ∈ J, volume (Set.Ico (aG j) (bG j) \ S₀)) ≤
          ENNReal.ofReal (δ / 2) := by
      have hdisj : Set.Pairwise (J : Set (Fin N)) fun i j =>
          Disjoint (Set.Ico (aG i) (bG i) \ S₀) (Set.Ico (aG j) (bG j) \ S₀) := by
        intro i hi j hj hij
        exact (hdisjG hi hj hij).mono Set.sdiff_subset Set.sdiff_subset
      have hleU : (∑ j ∈ J, volume (Set.Ico (aG j) (bG j) \ S₀)) ≤ volume (U \ S₀) := by
        rw [← measure_biUnion_finset hdisj (fun j _ =>
          measurableSet_Ico.diff hS₀comp.measurableSet)]
        refine measure_mono ?_
        refine Set.iUnion₂_subset fun j hj => ?_
        exact Set.sdiff_subset_sdiff_left (Set.Ico_subset_Icc_self.trans (hJsubU j hj))
      calc
        (M : ℝ≥0∞) * (∑ j ∈ J, volume (Set.Ico (aG j) (bG j) \ S₀))
            ≤ (M : ℝ≥0∞) * volume (U \ S₀) := by gcongr
        _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal (δ / (2 * (M : ℝ))) := by gcongr
        _ = ENNReal.ofReal (δ / 2) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg M)]
          congr 1
          field_simp [hMpos.ne']
    calc
      (∑ j ∈ J, eVariationOn f (Set.Icc (aG j) (bG j)))
          ≤ ∑ j ∈ J, (μH[1] (f '' (Set.Ico (aG j) (bG j) ∩ S₀)) +
              (M : ℝ≥0∞) * volume (Set.Ico (aG j) (bG j) \ S₀)) :=
        Finset.sum_le_sum hper
      _ = (∑ j ∈ J, μH[1] (f '' (Set.Ico (aG j) (bG j) ∩ S₀))) +
            (M : ℝ≥0∞) * ∑ j ∈ J, volume (Set.Ico (aG j) (bG j) \ S₀) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ μH[1] C + ENNReal.ofReal (δ / 2) := add_le_add hsum1 hsum2
  have hbv_j : ∀ j ∈ J, BoundedVariationOn f (Set.Icc (aG j) (bG j)) := by
    intro j hj
    have hfin_sum : (∑ i ∈ J, eVariationOn f (Set.Icc (aG i) (bG i))) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hCfin, ENNReal.ofReal_ne_top⟩) hvar_sum
    exact ne_top_of_le_ne_top hfin_sum
      (Finset.single_le_sum (f := fun i => eVariationOn f (Set.Icc (aG i) (bG i)))
        (fun _ _ => bot_le) hj)
  let Ltot : ℝ := ∑ j ∈ J, (eVariationOn f (Set.Icc (aG j) (bG j))).toReal
  have hLtot_nn : 0 ≤ Ltot := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hLtot_le : Ltot ≤ (μH[1] C).toReal + δ / 2 := by
    have hsum_eq : Ltot = (∑ j ∈ J, eVariationOn f (Set.Icc (aG j) (bG j))).toReal :=
      (ENNReal.toReal_sum hbv_j).symm
    rw [hsum_eq]
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hCfin, ENNReal.ofReal_ne_top⟩) hvar_sum
    rwa [ENNReal.toReal_add hCfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at h
  let η : ℝ := (δ / 2) ^ 2 / (2 * (Ltot + 1) * ((J.card : ℝ) + 1))
  have hη : 0 < η := by positivity
  have hsub_all : ∀ j : Fin N, ∃ (m : ℕ) (u : ℕ → ℝ),
      0 < m ∧ Monotone u ∧ u 0 = aG j ∧ u m = bG j ∧
      (eVariationOn f (Set.Icc (aG j) (bG j))).toReal -
        (∑ k ∈ Finset.range m, dist (f (u k)) (f (u (k + 1)))) ≤ η := by
    intro j
    obtain ⟨m, u, hu_mono, hu0, hum, hgap⟩ := exists_subdivision_Icc hf (habG j) hη
    by_cases hm0 : m = 0
    · refine ⟨1, fun i => if i = 0 then aG j else bG j, Nat.zero_lt_one, ?_, by simp, by simp, ?_⟩
      · intro p q hpq
        dsimp only
        split_ifs
        · exact le_rfl
        · exact habG j
        · omega
        · exact le_rfl
      · subst hm0
        simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at hgap
        simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, zero_add, one_ne_zero]
        linarith [dist_nonneg (x := f (aG j)) (y := f (bG j))]
    · exact ⟨m, u, Nat.pos_of_ne_zero hm0, hu_mono, hu0, hum, hgap⟩
  choose m u hm_pos hu_mono hu0 hum hgap using hsub_all
  let Sidx : Finset ((j : Fin N) × ℕ) := J.sigma fun j => Finset.range (m j)
  let seg : ((j : Fin N) × ℕ) → P × P := fun p => (f (u p.1 p.2), f (u p.1 (p.2 + 1)))
  let l : List (P × P) := Sidx.toList.map seg
  refine ⟨l, ?_, ?_⟩
  · have hsum_list :
        (l.map (fun p => dist p.1 p.2)).sum =
          ∑ p ∈ Sidx, dist (f (u p.1 p.2)) (f (u p.1 (p.2 + 1))) := by
      simp only [l, List.map_map, Function.comp_def, seg]
      change ((Sidx.toList.map fun p => dist (f (u p.1 p.2)) (f (u p.1 (p.2 + 1))) :
        List ℝ) : Multiset ℝ).sum = _
      rw [← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hsum_list, Finset.sum_sigma]
    have hle_Ltot :
        (∑ j ∈ J, ∑ k ∈ Finset.range (m j), dist (f (u j k)) (f (u j (k + 1)))) ≤ Ltot := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hsum_ed :
          (∑ k ∈ Finset.range (m j), edist (f (u j (k + 1))) (f (u j k))) ≤
            eVariationOn f (Set.Icc (aG j) (bG j)) := by
        refine eVariationOn.sum_le_of_monotoneOn_Iic ((hu_mono j).monotoneOn _) fun k hk => ?_
        exact ⟨hu0 j ▸ hu_mono j (Nat.zero_le k), hum j ▸ hu_mono j hk⟩
      have heq :
          (∑ k ∈ Finset.range (m j), edist (f (u j (k + 1))) (f (u j k))) =
            ENNReal.ofReal (∑ k ∈ Finset.range (m j), dist (f (u j k)) (f (u j (k + 1)))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [edist_comm, edist_dist]
      rw [heq] at hsum_ed
      have hr := ENNReal.toReal_mono (hbv_j j hj) hsum_ed
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => dist_nonneg)] at hr
    linarith
  · intro w hw
    let proj : P → ℝ := fun x => inner ℝ w x
    let Ulist : Set ℝ := ⋃ p ∈ l, Set.uIcc (proj p.1) (proj p.2)
    have hUlist_eq : Ulist = ⋃ p ∈ Sidx, Set.uIcc (proj (seg p).1) (proj (seg p).2) := by
      ext y
      simp only [Ulist, l, Set.mem_iUnion, List.mem_map, Finset.mem_toList]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, hy⟩
        exact ⟨p, hp, hy⟩
      · rintro ⟨p, hp, hy⟩
        exact ⟨seg p, ⟨p, hp, rfl⟩, hy⟩
    have hcov_proj : proj '' C \ Ulist ⊆
        proj '' (f '' (S \ S₀)) ∪
          ⋃ p ∈ Sidx, (proj '' (f '' Set.Icc (u p.1 p.2) (u p.1 (p.2 + 1))) \
            Set.uIcc (proj (seg p).1) (proj (seg p).2)) := by
      rintro y ⟨⟨x, hxC, rfl⟩, hyU⟩
      rw [← hSimg] at hxC
      obtain ⟨t, htS, rfl⟩ := hxC
      by_cases htS₀ : t ∈ S₀
      · right
        have htJ := hS₀cov htS₀
        simp only [Set.mem_iUnion] at htJ
        obtain ⟨j, hj, htIcc⟩ := htJ
        have htk := Icc_subset_biUnion_subdivision_pos (hm_pos j)
          (hu0 j) (hum j) htIcc
        simp only [Set.mem_iUnion, Finset.mem_range] at htk
        obtain ⟨k, hk, htk_mem⟩ := htk
        have hp_mem : (⟨j, k⟩ : (j : Fin N) × ℕ) ∈ Sidx :=
          Finset.mem_sigma.mpr ⟨hj, Finset.mem_range.mpr hk⟩
        refine Set.mem_biUnion hp_mem ⟨⟨f t, ⟨t, htk_mem, rfl⟩, rfl⟩, ?_⟩
        intro hmem
        apply hyU
        rw [hUlist_eq]
        exact Set.mem_biUnion hp_mem hmem
      · exact Or.inl ⟨f t, ⟨t, ⟨htS, htS₀⟩, rfl⟩, rfl⟩
    have hdrop : volume (proj '' (f '' (S \ S₀))) ≤ ENNReal.ofReal (δ / 2) := by
      calc
        volume (proj '' (f '' (S \ S₀))) ≤ μH[1] (f '' (S \ S₀)) := projBound _ w hw
        _ ≤ (M : ℝ≥0∞) * volume (S \ S₀) := by
          simpa only [hausdorffMeasure_real, ENNReal.rpow_one] using
            hf.hausdorffMeasure_image_le (show (0 : ℝ) ≤ 1 by norm_num) (S \ S₀)
        _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal (δ / (2 * (M : ℝ))) := by gcongr
        _ = ENNReal.ofReal (δ / 2) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg M)]
          congr 1
          field_simp [hMpos.ne']
    let Lseg : ((j : Fin N) × ℕ) → ℝ := fun p =>
      (eVariationOn f (Set.Icc (u p.1 p.2) (u p.1 (p.2 + 1)))).toReal
    let dseg : ((j : Fin N) × ℕ) → ℝ := fun p =>
      dist (f (u p.1 p.2)) (f (u p.1 (p.2 + 1)))
    have hbv_seg : ∀ p ∈ Sidx, BoundedVariationOn f (Set.Icc (u p.1 p.2) (u p.1 (p.2 + 1))) := by
      intro p hp
      obtain ⟨hj, hk⟩ := Finset.mem_sigma.mp hp
      rw [Finset.mem_range] at hk
      refine ne_top_of_le_ne_top (hbv_j p.1 hj) (eVariationOn.mono f ?_)
      intro r hr
      exact ⟨(hu0 p.1 ▸ hu_mono p.1 (Nat.zero_le p.2)).trans hr.1,
        hr.2.trans (hum p.1 ▸ hu_mono p.1 (Nat.succ_le_of_lt hk))⟩
    have hover_each : ∀ p ∈ Sidx,
        volume (proj '' (f '' Set.Icc (u p.1 p.2) (u p.1 (p.2 + 1))) \
          Set.uIcc (proj (seg p).1) (proj (seg p).2)) ≤
          ENNReal.ofReal (Real.sqrt (Lseg p ^ 2 - dseg p ^ 2)) := by
      intro p hp
      exact chord_proj_overhang hf.continuous (hu_mono p.1 (Nat.le_succ p.2))
        (hbv_seg p hp) w hw
    have hd_le_L : ∀ p ∈ Sidx, dseg p ≤ Lseg p := by
      intro p hp
      have hts := hu_mono p.1 (Nat.le_succ p.2)
      exact (hbv_seg p hp).dist_le (Set.left_mem_Icc.mpr hts) (Set.right_mem_Icc.mpr hts)
    have hsum_L : ∑ p ∈ Sidx, Lseg p = Ltot := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hbv_k : ∀ k ∈ Finset.range (m j),
          eVariationOn f (Set.Icc (u j k) (u j (k + 1))) ≠ ∞ := fun k hk =>
        hbv_seg ⟨j, k⟩ (Finset.mem_sigma.mpr ⟨hj, hk⟩)
      rw [← ENNReal.toReal_sum hbv_k, eVariationOn.sum' f (hu_mono j), hu0 j, hum j]
    have hsum_diff : ∑ p ∈ Sidx, (Lseg p - dseg p) ≤ (J.card : ℝ) * η := by
      rw [Finset.sum_sigma]
      calc
        ∑ j ∈ J, ∑ k ∈ Finset.range (m j), (Lseg ⟨j, k⟩ - dseg ⟨j, k⟩)
            = ∑ j ∈ J, ((∑ k ∈ Finset.range (m j), Lseg ⟨j, k⟩) -
                ∑ k ∈ Finset.range (m j), dseg ⟨j, k⟩) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_sub_distrib _ _
        _ = ∑ j ∈ J, ((eVariationOn f (Set.Icc (aG j) (bG j))).toReal -
              ∑ k ∈ Finset.range (m j), dist (f (u j k)) (f (u j (k + 1)))) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          congr 1
          have hbv_k : ∀ k ∈ Finset.range (m j),
              eVariationOn f (Set.Icc (u j k) (u j (k + 1))) ≠ ∞ := fun k hk =>
            hbv_seg ⟨j, k⟩ (Finset.mem_sigma.mpr ⟨hj, hk⟩)
          rw [← ENNReal.toReal_sum hbv_k, eVariationOn.sum' f (hu_mono j), hu0 j, hum j]
        _ ≤ ∑ _j ∈ J, η := Finset.sum_le_sum fun j _ => hgap j
        _ = (J.card : ℝ) * η := by simp
    have hsum_plus : ∑ p ∈ Sidx, (Lseg p + dseg p) ≤ 2 * Ltot := by
      calc
        ∑ p ∈ Sidx, (Lseg p + dseg p)
            ≤ ∑ p ∈ Sidx, (Lseg p + Lseg p) :=
          Finset.sum_le_sum fun p hp => add_le_add le_rfl (hd_le_L p hp)
        _ = (∑ p ∈ Sidx, Lseg p) + ∑ p ∈ Sidx, Lseg p := Finset.sum_add_distrib
        _ = 2 * Ltot := by rw [hsum_L]; ring
    have hcs_bound : ∑ p ∈ Sidx, Real.sqrt (Lseg p ^ 2 - dseg p ^ 2) ≤ δ / 2 := by
      have h1 := sum_sqrt_sq_sub_sq_le Sidx Lseg dseg (fun _ _ => dist_nonneg) hd_le_L
      have hprod :
          (∑ p ∈ Sidx, (Lseg p - dseg p)) * (∑ p ∈ Sidx, (Lseg p + dseg p)) ≤
            (δ / 2) ^ 2 := by
        have hnn1 : 0 ≤ ∑ p ∈ Sidx, (Lseg p - dseg p) :=
          Finset.sum_nonneg fun p hp => sub_nonneg.mpr (hd_le_L p hp)
        have hnn2 : 0 ≤ ∑ p ∈ Sidx, (Lseg p + dseg p) :=
          Finset.sum_nonneg fun p hp => add_nonneg (dist_nonneg.trans (hd_le_L p hp)) dist_nonneg
        have hmul : (∑ p ∈ Sidx, (Lseg p - dseg p)) * (∑ p ∈ Sidx, (Lseg p + dseg p)) ≤
            ((J.card : ℝ) * η) * (2 * Ltot) :=
          mul_le_mul hsum_diff hsum_plus hnn2 (by positivity)
        have hkey : ((J.card : ℝ) * η) * (2 * Ltot) ≤ (δ / 2) ^ 2 := by
          have hden : 0 < 2 * (Ltot + 1) * ((J.card : ℝ) + 1) := by positivity
          have hnum : (J.card : ℝ) * (2 * Ltot) ≤ 2 * (Ltot + 1) * ((J.card : ℝ) + 1) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) J.card]
          have hcalc : ((J.card : ℝ) * η) * (2 * Ltot) =
              (δ / 2) ^ 2 * (((J.card : ℝ) * (2 * Ltot)) /
                (2 * (Ltot + 1) * ((J.card : ℝ) + 1))) := by
            dsimp only [η]; ring
          rw [hcalc]
          have hfrac : ((J.card : ℝ) * (2 * Ltot)) /
              (2 * (Ltot + 1) * ((J.card : ℝ) + 1)) ≤ 1 :=
            (div_le_one hden).mpr hnum
          nlinarith [sq_nonneg (δ / 2)]
        exact hmul.trans hkey
      exact h1.trans ((Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity)))
    have hover_tot :
        volume (⋃ p ∈ Sidx, (proj '' (f '' Set.Icc (u p.1 p.2) (u p.1 (p.2 + 1))) \
          Set.uIcc (proj (seg p).1) (proj (seg p).2))) ≤ ENNReal.ofReal (δ / 2) := by
      calc
        _ ≤ ∑ p ∈ Sidx, volume (proj '' (f '' Set.Icc (u p.1 p.2) (u p.1 (p.2 + 1))) \
              Set.uIcc (proj (seg p).1) (proj (seg p).2)) :=
          measure_biUnion_finset_le Sidx _
        _ ≤ ∑ p ∈ Sidx, ENNReal.ofReal (Real.sqrt (Lseg p ^ 2 - dseg p ^ 2)) :=
          Finset.sum_le_sum hover_each
        _ = ENNReal.ofReal (∑ p ∈ Sidx, Real.sqrt (Lseg p ^ 2 - dseg p ^ 2)) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ => Real.sqrt_nonneg _).symm
        _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal hcs_bound
    calc
      volume (proj '' C \ Ulist)
          ≤ volume (proj '' (f '' (S \ S₀))) +
              volume (⋃ p ∈ Sidx, (proj '' (f '' Set.Icc (u p.1 p.2) (u p.1 (p.2 + 1))) \
                Set.uIcc (proj (seg p).1) (proj (seg p).2))) :=
        (measure_mono hcov_proj).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
        add_le_add hdrop hover_tot
      _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

theorem main : OMA.R_oeis_a256965_R1_H1_R1_H1_R1.H1 := by
  intro K hK hKfin hA ε hε
  obtain ⟨A, hAct, hAlip, hKA⟩ := hA
  by_cases hAne : A.Nonempty
  · obtain ⟨S, rfl⟩ := hAct.exists_eq_range hAne
    have hSlip : ∀ m : ℕ, ∃ (f : ℝ → P) (M : ℝ≥0), LipschitzWith M f ∧ S m = f '' Set.Icc 0 1 :=
      fun m => hAlip (S m) (Set.mem_range_self m)
    choose f M hf hSeq using hSlip
    have hSmeas : ∀ m : ℕ, MeasurableSet (S m) := fun m => by
      rw [hSeq m]
      exact (isCompact_Icc.image (hf m).continuous).measurableSet
    let E : ℕ → Set P := disjointed fun m => K ∩ S m
    have hEmeas : ∀ m : ℕ, MeasurableSet (E m) :=
      MeasurableSet.disjointed fun m => hK.measurableSet.inter (hSmeas m)
    have hEdisj : Pairwise (Function.onFun Disjoint E) := disjoint_disjointed _
    have hEsub : ∀ m : ℕ, E m ⊆ K ∩ S m := fun m => disjointed_subset _ m
    have hEunion : (⋃ m : ℕ, E m) = K := by
      rw [iUnion_disjointed]
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨m, hxK, _⟩
        exact hxK
      · intro hxK
        have hx := hKA hxK
        simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and] at hx
        obtain ⟨m, hxm⟩ := hx
        exact ⟨m, hxK, hxm⟩
    have htsum : (∑' m : ℕ, μH[1] (E m)) = μH[1] K := by
      rw [← measure_iUnion hEdisj hEmeas, hEunion]
    have htend : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, μH[1] (E m)) atTop (𝓝 (μH[1] K)) := by
      rw [← htsum]
      exact ENNReal.summable.hasSum.tendsto_sum_nat
    have htail_exists : ∃ N : ℕ,
        μH[1] (K \ ⋃ m ∈ Finset.range N, E m) ≤ ENNReal.ofReal (ε / 4) := by
      by_cases hK0 : μH[1] K = 0
      · refine ⟨0, ?_⟩
        exact (measure_mono Set.sdiff_subset).trans (by simp [hK0])
      · have hlt : μH[1] K - ENNReal.ofReal (ε / 4) < μH[1] K :=
          ENNReal.sub_lt_self hKfin hK0 (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        have hev := (tendsto_order.mp htend).1 _ hlt
        obtain ⟨N, hN⟩ := eventually_atTop.mp hev
        refine ⟨N, ?_⟩
        have hpart : μH[1] K =
            (∑ m ∈ Finset.range N, μH[1] (E m)) + μH[1] (K \ ⋃ m ∈ Finset.range N, E m) := by
          have hmeas_u : MeasurableSet (⋃ m ∈ Finset.range N, E m) :=
            Finset.measurableSet_biUnion _ fun m _ => hEmeas m
          have hsub_u : (⋃ m ∈ Finset.range N, E m) ⊆ K :=
            Set.iUnion₂_subset fun m _ => (hEsub m).trans Set.inter_subset_left
          have hdisj_u : Disjoint (⋃ m ∈ Finset.range N, E m) (K \ ⋃ m ∈ Finset.range N, E m) :=
            disjoint_sdiff_self_right
          have hunion_u : (⋃ m ∈ Finset.range N, E m) ∪ (K \ ⋃ m ∈ Finset.range N, E m) = K :=
            Set.union_sdiff_cancel hsub_u
          conv_lhs => rw [← hunion_u]
          rw [measure_union hdisj_u (hK.measurableSet.diff hmeas_u),
            measure_biUnion_finset (fun i _ j _ hij => hEdisj hij) (fun m _ => hEmeas m)]
        have hfin_sum : (∑ m ∈ Finset.range N, μH[1] (E m)) ≠ ∞ := by
          intro htop
          rw [htop, top_add] at hpart
          exact hKfin hpart
        have hNle := (hN N le_rfl).le
        rw [tsub_le_iff_right] at hNle
        rw [hpart] at hNle
        exact (ENNReal.add_le_add_iff_left hfin_sum).mp hNle
    obtain ⟨N, hNtail⟩ := htail_exists
    by_cases hN0 : N = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, ?_, ?_⟩
      · simp only [Finset.univ_eq_empty, Finset.sum_empty]
        linarith [ENNReal.toReal_nonneg (a := μH[1] K)]
      · intro w hw
        subst hN0
        simp only [Finset.range_zero, Finset.notMem_empty, Set.iUnion_of_empty,
          Set.iUnion_empty, Set.sdiff_empty] at hNtail
        calc
          volume (((fun x : P => inner ℝ w x) '' K) \
              ⋃ i : Fin 0, Set.uIcc (inner ℝ w (Fin.elim0 i)) (inner ℝ w (Fin.elim0 i)))
              ≤ volume ((fun x : P => inner ℝ w x) '' K) := measure_mono Set.sdiff_subset
          _ ≤ μH[1] K := projBound K w hw
          _ ≤ ENNReal.ofReal (ε / 4) := hNtail
          _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    let η₁ : ℝ := ε / (4 * (N : ℝ))
    let η₂ : ℝ := ε / (2 * (N : ℝ))
    have hη₁ : 0 < η₁ := by positivity
    have hη₂ : 0 < η₂ := by positivity
    have hpiece : ∀ m : ℕ, ∃ (C : Set P) (l : List (P × P)),
        C ⊆ E m ∧ IsCompact C ∧ μH[1] (E m \ C) ≤ ENNReal.ofReal η₁ ∧
        (l.map (fun p => dist p.1 p.2)).sum ≤ (μH[1] C).toReal + η₂ ∧
        ∀ w : P, ‖w‖ = 1 →
          volume (((fun x : P => inner ℝ w x) '' C) \
            ⋃ p ∈ l, Set.uIcc (inner ℝ w p.1) (inner ℝ w p.2)) ≤ ENNReal.ofReal η₂ := by
      intro m
      have hEmfin : μH[1] (E m) ≠ ∞ :=
        ne_top_of_le_ne_top hKfin (measure_mono ((hEsub m).trans Set.inter_subset_left))
      obtain ⟨C, hCE, hCcomp, hCsmall⟩ :=
        (hEmeas m).exists_isCompact_sdiff_lt hEmfin (ENNReal.ofReal_pos.mpr hη₁).ne'
      have hCfin : μH[1] C ≠ ∞ := ne_top_of_le_ne_top hEmfin (measure_mono hCE)
      have hCsub : C ⊆ f m '' Set.Icc 0 1 := by
        rw [← hSeq m]
        exact hCE.trans ((hEsub m).trans Set.inter_subset_right)
      obtain ⟨l, hl_len, hl_proj⟩ :=
        single_curve_approx C hCcomp hCfin (f m) (M m) (hf m) hCsub η₂ hη₂
      exact ⟨C, l, hCE, hCcomp, hCsmall.le, hl_len, hl_proj⟩
    choose C l hCE hCcomp hCdiff hl_len hl_proj using hpiece
    let L : List (P × P) := (List.range N).flatMap l
    refine ⟨L.length, fun i => (L.get i).1, fun i => (L.get i).2, ?_, ?_⟩
    · have hsum_fin :
          (∑ i : Fin L.length, dist (L.get i).1 (L.get i).2) =
            (L.map (fun p => dist p.1 p.2)).sum := by
        rw [← List.sum_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
        simp
      rw [hsum_fin]
      have hflat :
          (L.map (fun p => dist p.1 p.2)).sum =
            ∑ m ∈ Finset.range N, ((l m).map (fun p => dist p.1 p.2)).sum := by
        have hstep : ∀ xs : List ℕ,
            ((xs.flatMap l).map (fun p => dist p.1 p.2)).sum =
              (xs.map (fun m => ((l m).map (fun p => dist p.1 p.2)).sum)).sum := by
          intro xs
          induction xs with
          | nil => simp
          | cons a tl ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
        have hrange : ∀ (k : ℕ) (g : ℕ → ℝ),
            ((List.range k).map g).sum = ∑ m ∈ Finset.range k, g m := by
          intro k g
          induction k with
          | zero => simp
          | succ k ih =>
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton, Finset.sum_range_succ, ih]
        dsimp only [L]
        rw [hstep, hrange]
      rw [hflat]
      have hCsum : (∑ m ∈ Finset.range N, (μH[1] (C m)).toReal) ≤ (μH[1] K).toReal := by
        have hCfin_all : ∀ m ∈ Finset.range N, μH[1] (C m) ≠ ∞ := fun m _ =>
          ne_top_of_le_ne_top hKfin (measure_mono ((hCE m).trans
            ((hEsub m).trans Set.inter_subset_left)))
        rw [← ENNReal.toReal_sum hCfin_all]
        refine ENNReal.toReal_mono hKfin ?_
        have hCdisj : Set.Pairwise (Finset.range N : Set ℕ) fun i j => Disjoint (C i) (C j) :=
          fun i _ j _ hij => (hEdisj hij).mono (hCE i) (hCE j)
        rw [← measure_biUnion_finset hCdisj (fun m _ => (hCcomp m).measurableSet)]
        exact measure_mono (Set.iUnion₂_subset fun m _ =>
          (hCE m).trans ((hEsub m).trans Set.inter_subset_left))
      calc
        ∑ m ∈ Finset.range N, ((l m).map (fun p => dist p.1 p.2)).sum
            ≤ ∑ m ∈ Finset.range N, ((μH[1] (C m)).toReal + η₂) :=
          Finset.sum_le_sum fun m _ => hl_len m
        _ = (∑ m ∈ Finset.range N, (μH[1] (C m)).toReal) + (N : ℝ) * η₂ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (μH[1] K).toReal + ε := by
          have hNη₂ : (N : ℝ) * η₂ = ε / 2 := by
            dsimp only [η₂]; field_simp [hNpos.ne']
          linarith
    · intro w hw
      let proj : P → ℝ := fun x => inner ℝ w x
      let Ufin : Set ℝ :=
        ⋃ i : Fin L.length, Set.uIcc (proj (L.get i).1) (proj (L.get i).2)
      have hUfin_eq : Ufin = ⋃ p ∈ L, Set.uIcc (proj p.1) (proj p.2) := by
        ext y
        simp only [Ufin, Set.mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨L.get i, List.get_mem L i, hi⟩
        · rintro ⟨p, hp, hy⟩
          obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
          exact ⟨i, hy⟩
      have hsub_tot : proj '' K \ Ufin ⊆
          proj '' (K \ ⋃ m ∈ Finset.range N, E m) ∪
            (⋃ m ∈ Finset.range N, proj '' (E m \ C m)) ∪
            (⋃ m ∈ Finset.range N, (proj '' (C m) \
              ⋃ p ∈ l m, Set.uIcc (proj p.1) (proj p.2))) := by
        rintro y ⟨⟨x, hxK, rfl⟩, hyU⟩
        by_cases hxE : x ∈ ⋃ m ∈ Finset.range N, E m
        · simp only [Set.mem_iUnion, Finset.mem_range] at hxE
          obtain ⟨m, hmN, hxm⟩ := hxE
          by_cases hxC : x ∈ C m
          · right
            refine Set.mem_biUnion (Finset.mem_range.mpr hmN) ⟨⟨x, hxC, rfl⟩, ?_⟩
            intro hmem
            apply hyU
            rw [hUfin_eq]
            simp only [Set.mem_iUnion] at hmem ⊢
            obtain ⟨p, hpm, hyp⟩ := hmem
            refine ⟨p, ?_, hyp⟩
            exact List.mem_flatMap.mpr ⟨m, List.mem_range.mpr hmN, hpm⟩
          · exact Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hmN)
              ⟨x, ⟨hxm, hxC⟩, rfl⟩))
        · exact Or.inl (Or.inl ⟨x, ⟨hxK, hxE⟩, rfl⟩)
      have h1 : volume (proj '' (K \ ⋃ m ∈ Finset.range N, E m)) ≤ ENNReal.ofReal (ε / 4) :=
        (projBound _ w hw).trans hNtail
      have h2 : volume (⋃ m ∈ Finset.range N, proj '' (E m \ C m)) ≤ ENNReal.ofReal (ε / 4) := by
        calc
          _ ≤ ∑ m ∈ Finset.range N, volume (proj '' (E m \ C m)) :=
            measure_biUnion_finset_le _ _
          _ ≤ ∑ m ∈ Finset.range N, μH[1] (E m \ C m) :=
            Finset.sum_le_sum fun m _ => projBound _ w hw
          _ ≤ ∑ _m ∈ Finset.range N, ENNReal.ofReal η₁ :=
            Finset.sum_le_sum fun m _ => hCdiff m
          _ = ENNReal.ofReal ((N : ℝ) * η₁) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          _ = ENNReal.ofReal (ε / 4) := by
            congr 1; dsimp only [η₁]; field_simp [hNpos.ne']
      have h3 :
          volume (⋃ m ∈ Finset.range N, (proj '' (C m) \
            ⋃ p ∈ l m, Set.uIcc (proj p.1) (proj p.2))) ≤ ENNReal.ofReal (ε / 2) := by
        calc
          _ ≤ ∑ m ∈ Finset.range N, volume (proj '' (C m) \
                ⋃ p ∈ l m, Set.uIcc (proj p.1) (proj p.2)) :=
            measure_biUnion_finset_le _ _
          _ ≤ ∑ _m ∈ Finset.range N, ENNReal.ofReal η₂ :=
            Finset.sum_le_sum fun m _ => hl_proj m w hw
          _ = ENNReal.ofReal ((N : ℝ) * η₂) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          _ = ENNReal.ofReal (ε / 2) := by
            congr 1; dsimp only [η₂]; field_simp [hNpos.ne']
      calc
        volume (proj '' K \ Ufin)
            ≤ volume (proj '' (K \ ⋃ m ∈ Finset.range N, E m)) +
                volume (⋃ m ∈ Finset.range N, proj '' (E m \ C m)) +
                volume (⋃ m ∈ Finset.range N, (proj '' (C m) \
                  ⋃ p ∈ l m, Set.uIcc (proj p.1) (proj p.2))) :=
          (measure_mono hsub_tot).trans ((measure_union_le _ _).trans
            (add_le_add (measure_union_le _ _) le_rfl))
        _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 2) :=
          add_le_add (add_le_add h1 h2) h3
        _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  · have hAempty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
    subst hAempty
    simp only [Set.sUnion_empty, Set.subset_empty_iff] at hKA
    subst hKA
    refine ⟨0, Fin.elim0, Fin.elim0, ?_, ?_⟩
    · simp [hε.le]
    · intro _ _
      simp

end OeisA256965H1Proof

theorem OMA.solution : OMA.R_oeis_a256965_R1_H1_R1_H1_R1.H1 :=
  OeisA256965H1Proof.main
