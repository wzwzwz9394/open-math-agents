import OMAReductions.R_arxiv_1809_10759_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of `OMA.R_arxiv_1809_10759_R1.H1`

Complete proof of the sharp `c = 1 / 2` regime of Jerison's two hyperplane conjecture
(Conjecture 6.4(b), arXiv:1809.10759) for:

1. Every minimizing bisection `E` that agrees almost everywhere with an open half-space cut
   through the origin in any dimension `n ≥ 1`: the open half-spaces lie outside the measure
   supports of the complementary phases, and central symmetry plus vanishing Lebesgue measure of
   the separating hyperplane yields exact half volume.
2. Every minimizing bisection `E` in dimension `n = 1` (unconditionally): identifying `Space 1`
   isometrically and measure-preservingly with `ℝ` turns `Ω` into `(-R, R)`, the reference
   half-interval bisection `(0, R)` bounds `relativePerimeter Ω E ≤ 1`, and a lower Minkowski
   content contradiction forces `E` to agree almost everywhere with `(0, R)` or `(-R, 0)`.
-/

open OMA.S_arxiv_1809_10759 OMA.R_arxiv_1809_10759_R1 MeasureTheory Filter
open scoped ENNReal Topology

namespace OMA.P_arxiv_1809_10759_R1_H1

/-! ### Part 1: Almost-everywhere hyperplane bisections in all dimensions -/

private noncomputable def negIso (n : ℕ) : Space n ≃ₗᵢ[ℝ] Space n where
  toFun x := -x
  map_add' x y := neg_add x y
  map_smul' c x := by simp
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg
  norm_map' := norm_neg

private lemma volume_preimage_neg {n : ℕ} (S : Set (Space n)) :
    volume ((fun x : Space n => -x) ⁻¹' S) = volume S := by
  have hmp : MeasurePreserving (negIso n).toMeasurableEquiv volume volume :=
    (negIso n).measurePreserving
  exact hmp.measure_preimage_equiv S

private lemma volume_inner_eq_zero {n : ℕ} {a : Space n} (ha : a ≠ 0) :
    volume {x : Space n | inner ℝ a x = 0} = 0 := by
  let W : Submodule ℝ (Space n) := LinearMap.ker (innerSL ℝ a).toLinearMap
  have hset : ({x : Space n | inner ℝ a x = 0} : Set (Space n)) = (W : Set (Space n)) := by
    ext x
    simp [W]
  have hW : W ≠ ⊤ := by
    intro htop
    have haW : a ∈ W := by
      rw [htop]
      trivial
    have h0 : inner ℝ a a = 0 := by simpa [W] using haW
    exact ha (inner_self_eq_zero.mp h0)
  rw [hset]
  exact Measure.addHaar_submodule volume W hW

private lemma open_subset_openPhase {n : ℕ} {Ω E U : Set (Space n)}
    (hUopen : IsOpen U) (hUsub : U ⊆ Ω) (hnull : volume (U \ E) = 0) :
    U ⊆ openPhase Ω E := by
  intro x hx
  refine ⟨hUsub hx, ?_⟩
  rw [Measure.notMem_support_iff_exists]
  refine ⟨U, hUopen.mem_nhds hx, ?_⟩
  rw [Measure.restrict_apply hUopen.measurableSet]
  have hEq : U ∩ (Ω \ E) = U \ E := by
    ext y
    exact ⟨fun ⟨hyU, _, hyE⟩ => ⟨hyU, hyE⟩, fun ⟨hyU, hyE⟩ => ⟨hyU, hUsub hyU, hyE⟩⟩
  rw [hEq]
  exact hnull

private lemma case_halfspace {n : ℕ} {Ω E : Set (Space n)}
    (hopen : IsOpen Ω) (hsym : ∀ x, x ∈ Ω ↔ -x ∈ Ω)
    (a : Space n) (ha : a ≠ 0)
    (hpos_null : volume ((Ω ∩ {x | 0 < inner ℝ a x}) \ E) = 0)
    (hneg_null : volume ((Ω ∩ {x | inner ℝ a x < 0}) ∩ E) = 0) :
    ∃ (a : Space n) (t : ℝ), a ≠ 0 ∧ 0 ≤ t ∧
      (Ω ∩ {x | t < inner ℝ a x}) ⊆ openPhase Ω E ∧
      (Ω ∩ {x | inner ℝ a x < -t}) ⊆ openPhase Ω (Ω \ E) ∧
      ENNReal.ofReal ((1 : ℝ) / 2) * volume Ω ≤ volume (Ω ∩ {x | t < inner ℝ a x}) := by
  refine ⟨a, 0, ha, le_rfl, ?_, ?_, ?_⟩
  · have hUopen : IsOpen (Ω ∩ {x : Space n | 0 < inner ℝ a x}) :=
      hopen.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id))
    exact open_subset_openPhase hUopen Set.inter_subset_left hpos_null
  · have hUopen : IsOpen (Ω ∩ {x : Space n | inner ℝ a x < -0}) :=
      hopen.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
    refine open_subset_openPhase hUopen Set.inter_subset_left ?_
    have hsub : (Ω ∩ {x : Space n | inner ℝ a x < -0}) \ (Ω \ E) ⊆
        (Ω ∩ {x : Space n | inner ℝ a x < 0}) ∩ E := by
      intro x hx
      rcases hx with ⟨⟨hxΩ, hxneg⟩, hxnot⟩
      rw [neg_zero] at hxneg
      refine ⟨⟨hxΩ, hxneg⟩, ?_⟩
      by_contra hxE
      exact hxnot ⟨hxΩ, hxE⟩
    exact measure_mono_null hsub hneg_null
  · set Upos : Set (Space n) := Ω ∩ {x | 0 < inner ℝ a x}
    set Uneg : Set (Space n) := Ω ∩ {x | inner ℝ a x < 0}
    have hUneg_eq : Uneg = (fun x : Space n => -x) ⁻¹' Upos := by
      ext x
      simp only [Uneg, Upos, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        inner_neg_right, Left.neg_pos_iff]
      exact and_congr (hsym x) Iff.rfl
    have hvol_eq : volume Uneg = volume Upos := by
      rw [hUneg_eq, volume_preimage_neg]
    have hcov : Ω ⊆ Upos ∪ Uneg ∪ {x : Space n | inner ℝ a x = 0} := by
      intro x hx
      rcases lt_trichotomy (inner ℝ a x) 0 with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hx, hlt⟩)
      · exact Or.inr heq
      · exact Or.inl (Or.inl ⟨hx, hgt⟩)
    have hvol_le : volume Ω ≤ 2 * volume Upos := by
      calc
        volume Ω ≤ volume (Upos ∪ Uneg ∪ {x : Space n | inner ℝ a x = 0}) := measure_mono hcov
        _ ≤ volume (Upos ∪ Uneg) + volume {x : Space n | inner ℝ a x = 0} :=
          measure_union_le _ _
        _ ≤ (volume Upos + volume Uneg) + 0 := by
          rw [volume_inner_eq_zero ha]
          gcongr
          exact measure_union_le _ _
        _ = 2 * volume Upos := by
          rw [add_zero, hvol_eq, two_mul]
    have hhalf : ENNReal.ofReal ((1 : ℝ) / 2) = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat, one_div]
    calc
      ENNReal.ofReal ((1 : ℝ) / 2) * volume Ω = (2 : ℝ≥0∞)⁻¹ * volume Ω := by rw [hhalf]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * volume Upos) := by gcongr
      _ = volume Upos := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-! ### Part 2: Isometric and measure-preserving identification `Space 1 ≃ₗᵢ[ℝ] ℝ` -/

private noncomputable def coord1 : Space 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 => t)
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  norm_map' x := by
    change |x 0| = ‖x‖
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]

private lemma volume_image_coord1 (S : Set (Space 1)) :
    volume (coord1 '' S) = volume S := by
  have hmp : MeasurePreserving coord1.symm.toMeasurableEquiv volume volume :=
    coord1.symm.measurePreserving
  have hEq : coord1 '' S = coord1.symm.toMeasurableEquiv ⁻¹' S := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨coord1.symm y, hy, coord1.apply_symm_apply y⟩
  rw [hEq]
  exact hmp.measure_preimage_equiv S

private lemma volume_preimage_coord1 (T : Set ℝ) :
    volume (coord1 ⁻¹' T) = volume T := by
  have hmp : MeasurePreserving coord1.toMeasurableEquiv volume volume :=
    coord1.measurePreserving
  simpa using hmp.measure_preimage_equiv T

private lemma image_coord1_thickening (ε : ℝ) (S : Set (Space 1)) :
    coord1 '' Metric.thickening ε S = Metric.thickening ε (coord1 '' S) := by
  ext y
  simp only [Set.mem_image, Metric.mem_thickening_iff]
  constructor
  · rintro ⟨x, ⟨z, hz, hxz⟩, rfl⟩
    exact ⟨coord1 z, ⟨z, hz, rfl⟩, by simpa [coord1.isometry.dist_eq] using hxz⟩
  · rintro ⟨w, ⟨z, hz, rfl⟩, hyz⟩
    refine ⟨coord1.symm y, ⟨z, hz, ?_⟩, coord1.apply_symm_apply y⟩
    rw [← coord1.isometry.dist_eq, coord1.apply_symm_apply]
    exact hyz

private lemma inner_coord1_symm (t : ℝ) (x : Space 1) :
    inner ℝ (coord1.symm t) x = t * coord1 x := by
  have h := coord1.inner_map_map (coord1.symm t) x
  rw [coord1.apply_symm_apply] at h
  rw [← h, Real.inner_apply]

private lemma symmetric_open_bdd_convex_real_eq_Ioo {Ω₁ : Set ℝ}
    (hne : Ω₁.Nonempty) (hopen : IsOpen Ω₁) (hbdd : Bornology.IsBounded Ω₁)
    (hconv : Convex ℝ Ω₁) (hsym : ∀ t, t ∈ Ω₁ ↔ -t ∈ Ω₁) :
    ∃ R : ℝ, 0 < R ∧ Ω₁ = Set.Ioo (-R) R := by
  have h0 : (0 : ℝ) ∈ Ω₁ := by
    rcases hne with ⟨x₀, hx₀⟩
    have hx₀' : -x₀ ∈ Ω₁ := (hsym x₀).mp hx₀
    have hmid := hconv hx₀ hx₀' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_eq_mul, mul_neg] using hmid
  have hbddA : BddAbove Ω₁ := hbdd.bddAbove
  set R : ℝ := sSup Ω₁
  have hRpos : 0 < R := by
    rcases Metric.isOpen_iff.mp hopen 0 h0 with ⟨δ, hδpos, hball⟩
    have hmem : δ / 2 ∈ Ω₁ := by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]
      linarith
    exact lt_of_lt_of_le (half_pos hδpos) (le_csSup hbddA hmem)
  refine ⟨R, hRpos, ?_⟩
  ext x
  constructor
  · intro hx
    have hx_lt : x < R := by
      rcases Metric.isOpen_iff.mp hopen x hx with ⟨δ, hδpos, hball⟩
      have hmem : x + δ / 2 ∈ Ω₁ := by
        refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq]
        have hsub : x + δ / 2 - x = δ / 2 := by ring
        rw [hsub, abs_of_pos (half_pos hδpos)]
        linarith
      exact lt_of_lt_of_le (by linarith) (le_csSup hbddA hmem)
    have hnx_lt : -x < R := by
      have hnx : -x ∈ Ω₁ := (hsym x).mp hx
      rcases Metric.isOpen_iff.mp hopen (-x) hnx with ⟨δ, hδpos, hball⟩
      have hmem : -x + δ / 2 ∈ Ω₁ := by
        refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq]
        have hsub : -x + δ / 2 - -x = δ / 2 := by ring
        rw [hsub, abs_of_pos (half_pos hδpos)]
        linarith
      exact lt_of_lt_of_le (by linarith) (le_csSup hbddA hmem)
    exact ⟨by linarith, hx_lt⟩
  · rintro ⟨hlow, hhigh⟩
    have hnonneg : ∀ y : ℝ, 0 ≤ y → y < R → y ∈ Ω₁ := by
      intro y hy0 hyR
      rcases exists_lt_of_lt_csSup hne hyR with ⟨z, hz, hyz⟩
      exact hconv.ordConnected.out h0 hz ⟨hy0, hyz.le⟩
    by_cases hx0 : 0 ≤ x
    · exact hnonneg x hx0 hhigh
    · exact (hsym x).mpr (hnonneg (-x) (by linarith) (by linarith))

/-! ### Part 3: One-dimensional lower Minkowski content and classification -/

private noncomputable def perim1 (R : ℝ) (E₁ : Set ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun ε : ℝ =>
    (volume (Metric.thickening ε E₁ ∩ Set.Ioo (-R) R) - volume E₁) / ENNReal.ofReal ε)
    (𝓝[>] 0)

private lemma relativePerimeter_eq_perim1 {Ω E : Set (Space 1)} {R : ℝ}
    (hΩ : coord1 '' Ω = Set.Ioo (-R) R) :
    relativePerimeter Ω E = perim1 R (coord1 '' E) := by
  unfold relativePerimeter perim1
  congr 1
  funext ε
  have h1 : volume (Metric.thickening ε E ∩ Ω) =
      volume (Metric.thickening ε (coord1 '' E) ∩ Set.Ioo (-R) R) := by
    rw [← volume_image_coord1 (Metric.thickening ε E ∩ Ω),
      Set.image_inter coord1.injective, image_coord1_thickening, hΩ]
  rw [h1, ← volume_image_coord1 E]

private lemma perim1_Ioo_zero_le_one {R : ℝ} (hR : 0 < R) :
    perim1 R (Set.Ioo (0 : ℝ) R) ≤ 1 := by
  unfold perim1
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (volume (Metric.thickening ε (Set.Ioo (0 : ℝ) R) ∩ Set.Ioo (-R) R) -
        volume (Set.Ioo (0 : ℝ) R)) / ENNReal.ofReal ε ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    rcases hε with ⟨hε0, hεR⟩
    have hsub : Metric.thickening ε (Set.Ioo (0 : ℝ) R) ∩ Set.Ioo (-R) R ⊆ Set.Ioo (-ε) R := by
      intro x hx
      rcases hx with ⟨hxth, hxΩ⟩
      rw [Metric.mem_thickening_iff] at hxth
      rcases hxth with ⟨y, hy, hdist⟩
      rw [Real.dist_eq, abs_lt] at hdist
      exact ⟨by linarith [hy.1, hdist.1], hxΩ.2⟩
    have hvol_le : volume (Metric.thickening ε (Set.Ioo (0 : ℝ) R) ∩ Set.Ioo (-R) R) ≤
        ENNReal.ofReal R + ENNReal.ofReal ε := by
      calc
        volume (Metric.thickening ε (Set.Ioo (0 : ℝ) R) ∩ Set.Ioo (-R) R)
            ≤ volume (Set.Ioo (-ε) R) := measure_mono hsub
        _ = ENNReal.ofReal (R - -ε) := Real.volume_Ioo
        _ = ENNReal.ofReal (R + ε) := by ring_nf
        _ = ENNReal.ofReal R + ENNReal.ofReal ε := ENNReal.ofReal_add hR.le hε0.le
    have hvolF : volume (Set.Ioo (0 : ℝ) R) = ENNReal.ofReal R := by
      rw [Real.volume_Ioo, sub_zero]
    rw [hvolF]
    have hdiff : volume (Metric.thickening ε (Set.Ioo (0 : ℝ) R) ∩ Set.Ioo (-R) R) -
        ENNReal.ofReal R ≤ ENNReal.ofReal ε := by
      calc
        volume (Metric.thickening ε (Set.Ioo (0 : ℝ) R) ∩ Set.Ioo (-R) R) - ENNReal.ofReal R
            ≤ (ENNReal.ofReal R + ENNReal.ofReal ε) - ENNReal.ofReal R :=
          tsub_le_tsub_right hvol_le _
        _ = ENNReal.ofReal ε := by
          rw [add_comm, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
    have hεpos : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε0).ne'
    calc
      (volume (Metric.thickening ε (Set.Ioo (0 : ℝ) R) ∩ Set.Ioo (-R) R) -
          ENNReal.ofReal R) / ENNReal.ofReal ε
          ≤ ENNReal.ofReal ε / ENNReal.ofReal ε :=
        ENNReal.div_le_div_right hdiff _
      _ = 1 := ENNReal.div_self hεpos ENNReal.ofReal_ne_top
  exact Filter.liminf_le_of_frequently_le' hev.frequently

private lemma two_le_liminf_contradiction {R : ℝ} {E₁ : Set ℝ}
    (hperim : perim1 R E₁ ≤ 1) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hbound : ∀ ε ∈ Set.Ioo 0 ε₀,
      (2 : ℝ≥0∞) ≤ (volume (Metric.thickening ε E₁ ∩ Set.Ioo (-R) R) - volume E₁) /
        ENNReal.ofReal ε) : False := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (2 : ℝ≥0∞) ≤ (volume (Metric.thickening ε E₁ ∩ Set.Ioo (-R) R) - volume E₁) /
        ENNReal.ofReal ε := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact hbound ε hε
  have h2le : (2 : ℝ≥0∞) ≤ perim1 R E₁ := Filter.le_liminf_of_le (h := hev)
  have h2le1 : (2 : ℝ≥0∞) ≤ 1 := h2le.trans hperim
  exact not_lt_of_ge h2le1 (by norm_num : (1 : ℝ≥0∞) < 2)

private lemma two_disjoint_intervals_contradiction {R : ℝ} {E₁ : Set ℝ}
    (hE₁_sub : E₁ ⊆ Set.Ioo (-R) R) (hE₁_fin : volume E₁ ≠ ⊤)
    (hperim : perim1 R E₁ ≤ 1) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hint : ∀ ε ∈ Set.Ioo 0 ε₀,
      ∃ a₁ b₁ a₂ b₂ : ℝ,
        b₁ - a₁ = ε ∧ b₂ - a₂ = ε ∧
        Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) ∧
        Set.Ioo a₁ b₁ ⊆ (Metric.thickening ε E₁ ∩ Set.Ioo (-R) R) \ E₁ ∧
        Set.Ioo a₂ b₂ ⊆ (Metric.thickening ε E₁ ∩ Set.Ioo (-R) R) \ E₁) : False := by
  refine two_le_liminf_contradiction hperim hε₀ (fun ε hε => ?_)
  rcases hint ε hε with ⟨a₁, b₁, a₂, b₂, hlen₁, hlen₂, hdisj, hsub₁, hsub₂⟩
  set D : Set ℝ := Set.Ioo a₁ b₁ ∪ Set.Ioo a₂ b₂
  have hD_meas : MeasurableSet D := isOpen_Ioo.measurableSet.union isOpen_Ioo.measurableSet
  have hD_sub : D ⊆ (Metric.thickening ε E₁ ∩ Set.Ioo (-R) R) \ E₁ :=
    Set.union_subset hsub₁ hsub₂
  have hE_D_disj : Disjoint E₁ D := by
    rw [Set.disjoint_left]
    intro x hxE hxD
    exact (hD_sub hxD).2 hxE
  have hE_D_sub : E₁ ∪ D ⊆ Metric.thickening ε E₁ ∩ Set.Ioo (-R) R :=
    Set.union_subset
      (fun x hx => ⟨Metric.closure_subset_thickening hε.1 E₁ (subset_closure hx), hE₁_sub hx⟩)
      (fun x hx => (hD_sub hx).1)
  have hD_vol : volume D = 2 * ENNReal.ofReal ε := by
    rw [measure_union hdisj isOpen_Ioo.measurableSet, Real.volume_Ioo, Real.volume_Ioo,
      hlen₁, hlen₂, two_mul]
  have hvol_add : volume E₁ + 2 * ENNReal.ofReal ε ≤
      volume (Metric.thickening ε E₁ ∩ Set.Ioo (-R) R) := by
    calc
      volume E₁ + 2 * ENNReal.ofReal ε = volume E₁ + volume D := by rw [hD_vol]
      _ = volume (E₁ ∪ D) := (measure_union hE_D_disj hD_meas).symm
      _ ≤ volume (Metric.thickening ε E₁ ∩ Set.Ioo (-R) R) := measure_mono hE_D_sub
  have hsub_ge : 2 * ENNReal.ofReal ε ≤
      volume (Metric.thickening ε E₁ ∩ Set.Ioo (-R) R) - volume E₁ :=
    ENNReal.le_sub_of_add_le_left hE₁_fin hvol_add
  have hεpos : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε.1).ne'
  exact (ENNReal.le_div_iff_mul_le (Or.inl hεpos) (Or.inl ENNReal.ofReal_ne_top)).mpr hsub_ge

private lemma mem_thickening_of_closure_dist {E₁ : Set ℝ} {p x ε : ℝ}
    (hp : p ∈ closure E₁) (hdist : dist x p < ε) :
    x ∈ Metric.thickening ε E₁ := by
  rw [← Metric.thickening_closure, Metric.mem_thickening_iff]
  exact ⟨p, hp, hdist⟩

private lemma volume_closure_diff_eq_zero {R : ℝ} {E₁ : Set ℝ}
    (hE₁_meas : MeasurableSet E₁) (hE₁_sub : E₁ ⊆ Set.Ioo (-R) R)
    (hE₁_vol : volume E₁ = ENNReal.ofReal R) (hperim : perim1 R E₁ ≤ 1) :
    volume ((closure E₁ ∩ Set.Ioo (-R) R) \ E₁) = 0 := by
  by_contra hne
  set C₁ : Set ℝ := closure E₁ ∩ Set.Ioo (-R) R
  set δ : ℝ≥0∞ := volume (C₁ \ E₁)
  have hδfin : δ ≠ ⊤ := by
    have hle : δ ≤ volume (Set.Ioo (-R) R) :=
      measure_mono (Set.sdiff_subset.trans Set.inter_subset_right)
    have hfin : volume (Set.Ioo (-R) R) ≠ ⊤ := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin hle
  have hδreal : 0 < δ.toReal := ENNReal.toReal_pos hne hδfin
  have hε₀ : 0 < δ.toReal / 2 := half_pos hδreal
  refine two_le_liminf_contradiction hperim hε₀ (fun ε hε => ?_)
  have hE₁_sub_C₁ : E₁ ⊆ C₁ := fun x hx => ⟨subset_closure hx, hE₁_sub hx⟩
  have hC₁_sub : C₁ ⊆ Metric.thickening ε E₁ ∩ Set.Ioo (-R) R :=
    fun x hx => ⟨Metric.closure_subset_thickening hε.1 E₁ hx.1, hx.2⟩
  have hC₁_meas : MeasurableSet C₁ := isClosed_closure.measurableSet.inter isOpen_Ioo.measurableSet
  have hC₁_vol : volume E₁ + δ = volume C₁ := by
    have hdisj : Disjoint E₁ (C₁ \ E₁) := disjoint_sdiff_self_right
    have hunion : E₁ ∪ (C₁ \ E₁) = C₁ := Set.union_sdiff_cancel hE₁_sub_C₁
    rw [← hunion, measure_union hdisj (hC₁_meas.diff hE₁_meas)]
  have hE₁_fin : volume E₁ ≠ ⊤ := by
    rw [hE₁_vol]
    exact ENNReal.ofReal_ne_top
  have hδ_le : δ ≤ volume (Metric.thickening ε E₁ ∩ Set.Ioo (-R) R) - volume E₁ := by
    apply ENNReal.le_sub_of_add_le_left hE₁_fin
    rw [hC₁_vol]
    exact measure_mono hC₁_sub
  have h2ε_le : 2 * ENNReal.ofReal ε ≤ δ := by
    calc
      2 * ENNReal.ofReal ε = ENNReal.ofReal 2 * ENNReal.ofReal ε := by rw [ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal (2 * ε) := (ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)).symm
      _ ≤ ENNReal.ofReal δ.toReal := ENNReal.ofReal_le_ofReal (by linarith [hε.2])
      _ = δ := ENNReal.ofReal_toReal hδfin
  have hεpos : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε.1).ne'
  exact (ENNReal.le_div_iff_mul_le (Or.inl hεpos) (Or.inl ENNReal.ofReal_ne_top)).mpr
    (h2ε_le.trans hδ_le)

private lemma no_split_by_open_complement {R : ℝ} {E₁ : Set ℝ}
    (hE₁_sub : E₁ ⊆ Set.Ioo (-R) R) (hE₁_fin : volume E₁ ≠ ⊤)
    (hperim : perim1 R E₁ ≤ 1)
    {u : ℝ} (hu : u ∈ Set.Ioo (-R) R \ closure E₁) :
    ¬ ((∃ x₁ ∈ E₁, x₁ < u) ∧ (∃ x₂ ∈ E₁, u < x₂)) := by
  rintro ⟨⟨x₁, hx₁E, hx₁lt⟩, ⟨x₂, hx₂E, hx₂gt⟩⟩
  rcases Metric.isOpen_iff.mp isClosed_closure.isOpen_compl u hu.2 with ⟨δ, hδpos, hball⟩
  set S_L : Set ℝ := closure E₁ ∩ Set.Ioo (-R) u
  set S_R : Set ℝ := closure E₁ ∩ Set.Ioo u R
  have hSL_ne : S_L.Nonempty := ⟨x₁, subset_closure hx₁E, (hE₁_sub hx₁E).1, hx₁lt⟩
  have hSR_ne : S_R.Nonempty := ⟨x₂, subset_closure hx₂E, hx₂gt, (hE₁_sub hx₂E).2⟩
  have hSL_ub : ∀ y ∈ S_L, y ≤ u - δ := by
    intro y hy
    by_contra hlt
    push Not at hlt
    have hmem : y ∈ Metric.ball u δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [hy.2.2]⟩
    exact hball hmem hy.1
  have hSR_lb : ∀ y ∈ S_R, u + δ ≤ y := by
    intro y hy
    by_contra hlt
    push Not at hlt
    have hmem : y ∈ Metric.ball u δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.2.1], by linarith⟩
    exact hball hmem hy.1
  have hSL_bdd : BddAbove S_L := ⟨u - δ, hSL_ub⟩
  have hSR_bdd : BddBelow S_R := ⟨u + δ, hSR_lb⟩
  set p : ℝ := sSup S_L
  set q : ℝ := sInf S_R
  have hp_gt : -R < p := lt_of_lt_of_le (hE₁_sub hx₁E).1 (le_csSup hSL_bdd ⟨subset_closure hx₁E,
    (hE₁_sub hx₁E).1, hx₁lt⟩)
  have hp_lt : p < u := lt_of_le_of_lt (csSup_le hSL_ne hSL_ub) (by linarith)
  have hq_gt : u < q := lt_of_lt_of_le (by linarith) (le_csInf hSR_ne hSR_lb)
  have hq_lt : q < R := lt_of_le_of_lt (csInf_le hSR_bdd ⟨subset_closure hx₂E,
    hx₂gt, (hE₁_sub hx₂E).2⟩) (hE₁_sub hx₂E).2
  have hp_mem : p ∈ closure E₁ := by
    have hp_cl : p ∈ closure S_L := csSup_mem_closure hSL_ne hSL_bdd
    exact (closure_mono Set.inter_subset_left |>.trans closure_closure.subset) hp_cl
  have hq_mem : q ∈ closure E₁ := by
    have hq_cl : q ∈ closure S_R := csInf_mem_closure hSR_ne hSR_bdd
    exact (closure_mono Set.inter_subset_left |>.trans closure_closure.subset) hq_cl
  have hIoo_disj : ∀ z ∈ Set.Ioo p q, z ∉ E₁ := by
    intro z hz hzE
    rcases lt_trichotomy z u with hzu | rfl | huz
    · have hzL : z ∈ S_L := ⟨subset_closure hzE, lt_trans hp_gt hz.1, hzu⟩
      exact not_lt_of_ge (le_csSup hSL_bdd hzL) hz.1
    · exact hu.2 (subset_closure hzE)
    · have hzR : z ∈ S_R := ⟨subset_closure hzE, huz, lt_trans hz.2 hq_lt⟩
      exact not_lt_of_ge (csInf_le hSR_bdd hzR) hz.2
  have hε₀ : 0 < (q - p) / 2 := by linarith
  refine two_disjoint_intervals_contradiction hE₁_sub hE₁_fin hperim hε₀ (fun ε hε => ?_)
  refine ⟨p, p + ε, q - ε, q, by ring, by ring, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro z hz1 hz2
    linarith [hz1.2, hz2.1, hε.2]
  · intro z hz
    have hzpq : z ∈ Set.Ioo p q := ⟨hz.1, by linarith [hz.2, hε.2]⟩
    refine ⟨⟨mem_thickening_of_closure_dist hp_mem ?_, ⟨lt_trans hp_gt hzpq.1, lt_trans hzpq.2 hq_lt⟩⟩,
      hIoo_disj z hzpq⟩
    rw [Real.dist_eq, abs_of_pos (by linarith [hz.1])]
    linarith [hz.2]
  · intro z hz
    have hzpq : z ∈ Set.Ioo p q := ⟨by linarith [hz.1, hε.2], hz.2⟩
    refine ⟨⟨mem_thickening_of_closure_dist hq_mem ?_, ⟨lt_trans hp_gt hzpq.1, lt_trans hzpq.2 hq_lt⟩⟩,
      hIoo_disj z hzpq⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2, hε.1]⟩

private lemma boundary_touch {R : ℝ} {E₁ : Set ℝ}
    (hE₁_ne : E₁.Nonempty) (hE₁_sub : E₁ ⊆ Set.Ioo (-R) R) (hE₁_fin : volume E₁ ≠ ⊤)
    (hperim : perim1 R E₁ ≤ 1) :
    sInf E₁ = -R ∨ sSup E₁ = R := by
  have hbddB : BddBelow E₁ := ⟨-R, fun x hx => (hE₁_sub hx).1.le⟩
  have hbddA : BddAbove E₁ := ⟨R, fun x hx => (hE₁_sub hx).2.le⟩
  set p : ℝ := sInf E₁
  set q : ℝ := sSup E₁
  have hp_ge : -R ≤ p := le_csInf hE₁_ne (fun x hx => (hE₁_sub hx).1.le)
  have hq_le : q ≤ R := csSup_le hE₁_ne (fun x hx => (hE₁_sub hx).2.le)
  have hpq : p ≤ q := by
    rcases hE₁_ne with ⟨x₀, hx₀⟩
    exact (csInf_le hbddB hx₀).trans (le_csSup hbddA hx₀)
  by_contra hneither
  push Not at hneither
  have hp_gt : -R < p := lt_of_le_of_ne hp_ge (Ne.symm hneither.1)
  have hq_lt : q < R := lt_of_le_of_ne hq_le hneither.2
  have hp_mem : p ∈ closure E₁ := csInf_mem_closure hE₁_ne hbddB
  have hq_mem : q ∈ closure E₁ := csSup_mem_closure hE₁_ne hbddA
  have hε₀ : 0 < min (p + R) (R - q) := lt_min (by linarith) (by linarith)
  refine two_disjoint_intervals_contradiction hE₁_sub hE₁_fin hperim hε₀ (fun ε hε => ?_)
  have hε1 : ε < p + R := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hε2 : ε < R - q := lt_of_lt_of_le hε.2 (min_le_right _ _)
  refine ⟨p - ε, p, q, q + ε, by ring, by ring, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro z hz1 hz2
    linarith [hz1.2, hz2.1, hpq]
  · intro z hz
    refine ⟨⟨mem_thickening_of_closure_dist hp_mem ?_, ⟨by linarith [hz.1, hε1], by linarith [hz.2, hpq, hq_lt]⟩⟩,
      fun hzE => not_lt_of_ge (csInf_le hbddB hzE) hz.2⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2, hε.1]⟩
  · intro z hz
    refine ⟨⟨mem_thickening_of_closure_dist hq_mem ?_, ⟨by linarith [hz.1, hpq, hp_gt], by linarith [hz.2, hε2]⟩⟩,
      fun hzE => not_lt_of_ge (le_csSup hbddA hzE) hz.1⟩
    rw [Real.dist_eq, abs_of_pos (by linarith [hz.1])]
    linarith [hz.2]

private lemma classify_1d {R : ℝ} {E₁ : Set ℝ}
    (hR : 0 < R) (hE₁_meas : MeasurableSet E₁) (hE₁_sub : E₁ ⊆ Set.Ioo (-R) R)
    (hE₁_vol : volume E₁ = ENNReal.ofReal R) (hperim : perim1 R E₁ ≤ 1) :
    (volume ((Set.Ioo (-R) R ∩ Set.Ioi 0) \ E₁) = 0 ∧
      volume ((Set.Ioo (-R) R ∩ Set.Iio 0) ∩ E₁) = 0) ∨
    (volume ((Set.Ioo (-R) R ∩ Set.Iio 0) \ E₁) = 0 ∧
      volume ((Set.Ioo (-R) R ∩ Set.Ioi 0) ∩ E₁) = 0) := by
  have hE₁_fin : volume E₁ ≠ ⊤ := by
    rw [hE₁_vol]
    exact ENNReal.ofReal_ne_top
  have hE₁_ne : E₁.Nonempty := by
    refine Set.nonempty_iff_ne_empty.mpr (fun hemp => ?_)
    rw [hemp, measure_empty] at hE₁_vol
    exact (ENNReal.ofReal_pos.mpr hR).ne hE₁_vol
  have hbddB : BddBelow E₁ := ⟨-R, fun x hx => (hE₁_sub hx).1.le⟩
  have hbddA : BddAbove E₁ := ⟨R, fun x hx => (hE₁_sub hx).2.le⟩
  set C₁ : Set ℝ := closure E₁ ∩ Set.Ioo (-R) R
  set U₁ : Set ℝ := Set.Ioo (-R) R \ closure E₁
  have hC₁_meas : MeasurableSet C₁ := isClosed_closure.measurableSet.inter isOpen_Ioo.measurableSet
  have hU₁_open : IsOpen U₁ := isOpen_Ioo.sdiff isClosed_closure
  have hdiff_zero : volume (C₁ \ E₁) = 0 :=
    volume_closure_diff_eq_zero hE₁_meas hE₁_sub hE₁_vol hperim
  have hC₁_vol : volume C₁ = ENNReal.ofReal R := by
    have hE₁_sub_C₁ : E₁ ⊆ C₁ := fun x hx => ⟨subset_closure hx, hE₁_sub hx⟩
    have hunion : E₁ ∪ (C₁ \ E₁) = C₁ := Set.union_sdiff_cancel hE₁_sub_C₁
    rw [← hunion, measure_union disjoint_sdiff_self_right (hC₁_meas.diff hE₁_meas),
      hdiff_zero, add_zero, hE₁_vol]
  have hU₁_vol : volume U₁ = ENNReal.ofReal R := by
    have hU₁_eq : U₁ = Set.Ioo (-R) R \ C₁ := by
      ext x
      simp only [U₁, C₁, Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rw [hU₁_eq, measure_sdiff Set.inter_subset_right hC₁_meas.nullMeasurableSet
      (by rw [hC₁_vol]; exact ENNReal.ofReal_ne_top), Real.volume_Ioo, hC₁_vol]
    have h2R : R - -R = R + R := by ring
    rw [h2R, ENNReal.ofReal_add hR.le hR.le, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have hU₁_ne : U₁.Nonempty := by
    refine Set.nonempty_iff_ne_empty.mpr (fun hemp => ?_)
    rw [hemp, measure_empty] at hU₁_vol
    exact (ENNReal.ofReal_pos.mpr hR).ne hU₁_vol
  have hnosplit : ∀ u ∈ U₁, ¬ ((∃ x₁ ∈ E₁, x₁ < u) ∧ (∃ x₂ ∈ E₁, u < x₂)) :=
    fun _ hu => no_split_by_open_complement hE₁_sub hE₁_fin hperim hu
  rcases boundary_touch hE₁_ne hE₁_sub hE₁_fin hperim with hinf | hsup
  · right
    have hux : ∀ u ∈ U₁, ∀ x ∈ E₁, x < u := by
      intro u hu x hx
      by_contra hle
      push Not at hle
      have hlt : u < x := lt_of_le_of_ne hle (fun heq => hu.2 (heq ▸ subset_closure hx))
      have hinf_lt : sInf E₁ < u := by
        rw [hinf]
        exact hu.1.1
      rcases exists_lt_of_csInf_lt hE₁_ne hinf_lt with ⟨x₁, hx₁E, hx₁lt⟩
      exact hnosplit u hu ⟨⟨x₁, hx₁E, hx₁lt⟩, ⟨x, hx, hlt⟩⟩
    set c : ℝ := sSup E₁
    have hc_ge : -R ≤ c := by
      rcases hE₁_ne with ⟨x₀, hx₀⟩
      exact (hE₁_sub hx₀).1.le.trans (le_csSup hbddA hx₀)
    have hc_le : c ≤ R := csSup_le hE₁_ne (fun x hx => (hE₁_sub hx).2.le)
    have hcl_sub : closure E₁ ⊆ Set.Iic c :=
      closure_minimal (fun x hx => le_csSup hbddA hx) isClosed_Iic
    have hU₁_eq_Ioo : U₁ = Set.Ioo c R := by
      ext y
      constructor
      · intro hy
        rcases Metric.isOpen_iff.mp hU₁_open y hy with ⟨δ, hδpos, hball⟩
        have hmem : y - δ / 2 ∈ U₁ := by
          refine hball ?_
          rw [Metric.mem_ball, Real.dist_eq]
          have hsub : y - δ / 2 - y = -(δ / 2) := by ring
          rw [hsub, abs_neg, abs_of_pos (half_pos hδpos)]
          linarith
        have hcle : c ≤ y - δ / 2 := csSup_le hE₁_ne (fun x hx => (hux _ hmem x hx).le)
        exact ⟨by linarith, hy.1.2⟩
      · rintro ⟨hcy, hyR⟩
        refine ⟨⟨lt_of_le_of_lt hc_ge hcy, hyR⟩, fun hycl => ?_⟩
        exact not_lt_of_ge (hcl_sub hycl) hcy
    have hc_lt_R : c < R := by
      rcases hU₁_ne with ⟨u₀, hu₀⟩
      rw [hU₁_eq_Ioo] at hu₀
      exact lt_trans hu₀.1 hu₀.2
    have hc_zero : c = 0 := by
      have hvol : ENNReal.ofReal (R - c) = ENNReal.ofReal R := by
        rw [← Real.volume_Ioo, ← hU₁_eq_Ioo, hU₁_vol]
      have heq := (ENNReal.ofReal_eq_ofReal_iff (by linarith) hR.le).mp hvol
      linarith
    rw [hc_zero] at hU₁_eq_Ioo
    constructor
    · have hsub : (Set.Ioo (-R) R ∩ Set.Iio 0) \ E₁ ⊆ C₁ \ E₁ := by
        intro x hx
        rcases hx with ⟨⟨hxΩ, hxneg⟩, hxE⟩
        have hxnotU : x ∉ U₁ := by
          rw [hU₁_eq_Ioo]
          intro hxpos
          exact lt_asymm hxneg hxpos.1
        have hxcl : x ∈ closure E₁ := by
          by_contra hnotcl
          exact hxnotU ⟨hxΩ, hnotcl⟩
        exact ⟨⟨hxcl, hxΩ⟩, hxE⟩
      exact measure_mono_null hsub hdiff_zero
    · have hemp : (Set.Ioo (-R) R ∩ Set.Ioi 0) ∩ E₁ = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx hxE
        have hxU : x ∈ U₁ := by
          rw [hU₁_eq_Ioo]
          exact ⟨hx.2, hx.1.2⟩
        exact hxU.2 (subset_closure hxE)
      rw [hemp, measure_empty]
  · left
    have hux : ∀ u ∈ U₁, ∀ x ∈ E₁, u < x := by
      intro u hu x hx
      by_contra hle
      push Not at hle
      have hlt : x < u := lt_of_le_of_ne hle (fun heq => hu.2 (heq ▸ subset_closure hx))
      have hlt_sup : u < sSup E₁ := by
        rw [hsup]
        exact hu.1.2
      rcases exists_lt_of_lt_csSup hE₁_ne hlt_sup with ⟨x₂, hx₂E, hx₂gt⟩
      exact hnosplit u hu ⟨⟨x, hx, hlt⟩, ⟨x₂, hx₂E, hx₂gt⟩⟩
    set c : ℝ := sInf E₁
    have hc_ge : -R ≤ c := le_csInf hE₁_ne (fun x hx => (hE₁_sub hx).1.le)
    have hc_le : c ≤ R := by
      rcases hE₁_ne with ⟨x₀, hx₀⟩
      exact (csInf_le hbddB hx₀).trans (hE₁_sub hx₀).2.le
    have hcl_sub : closure E₁ ⊆ Set.Ici c :=
      closure_minimal (fun x hx => csInf_le hbddB hx) isClosed_Ici
    have hU₁_eq_Ioo : U₁ = Set.Ioo (-R) c := by
      ext y
      constructor
      · intro hy
        rcases Metric.isOpen_iff.mp hU₁_open y hy with ⟨δ, hδpos, hball⟩
        have hmem : y + δ / 2 ∈ U₁ := by
          refine hball ?_
          rw [Metric.mem_ball, Real.dist_eq]
          have hsub : y + δ / 2 - y = δ / 2 := by ring
          rw [hsub, abs_of_pos (half_pos hδpos)]
          linarith
        have hlec : y + δ / 2 ≤ c := le_csInf hE₁_ne (fun x hx => (hux _ hmem x hx).le)
        exact ⟨hy.1.1, by linarith⟩
      · rintro ⟨hyL, hyc⟩
        refine ⟨⟨hyL, lt_of_lt_of_le hyc hc_le⟩, fun hycl => ?_⟩
        exact not_lt_of_ge (hcl_sub hycl) hyc
    have hR_lt_c : -R < c := by
      rcases hU₁_ne with ⟨u₀, hu₀⟩
      rw [hU₁_eq_Ioo] at hu₀
      exact lt_trans hu₀.1 hu₀.2
    have hc_zero : c = 0 := by
      have hvol : ENNReal.ofReal (c - -R) = ENNReal.ofReal R := by
        rw [← Real.volume_Ioo, ← hU₁_eq_Ioo, hU₁_vol]
      have heq := (ENNReal.ofReal_eq_ofReal_iff (by linarith) hR.le).mp hvol
      linarith
    rw [hc_zero] at hU₁_eq_Ioo
    constructor
    · have hsub : (Set.Ioo (-R) R ∩ Set.Ioi 0) \ E₁ ⊆ C₁ \ E₁ := by
        intro x hx
        rcases hx with ⟨⟨hxΩ, hxpos⟩, hxE⟩
        have hxnotU : x ∉ U₁ := by
          rw [hU₁_eq_Ioo]
          intro hxneg
          exact lt_asymm hxpos hxneg.2
        have hxcl : x ∈ closure E₁ := by
          by_contra hnotcl
          exact hxnotU ⟨hxΩ, hnotcl⟩
        exact ⟨⟨hxcl, hxΩ⟩, hxE⟩
      exact measure_mono_null hsub hdiff_zero
    · have hemp : (Set.Ioo (-R) R ∩ Set.Iio 0) ∩ E₁ = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx hxE
        have hxU : x ∈ U₁ := by
          rw [hU₁_eq_Ioo]
          exact ⟨hx.1.1, hx.2⟩
        exact hxU.2 (subset_closure hxE)
      rw [hemp, measure_empty]

private lemma case_dim_one {Ω E : Set (Space 1)}
    (hne : Ω.Nonempty) (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hconv : Convex ℝ Ω) (hsym : ∀ x, x ∈ Ω ↔ -x ∈ Ω) (hmin : IsMinimizing Ω E) :
    ∃ a : Space 1, a ≠ 0 ∧
      volume ((Ω ∩ {x | 0 < inner ℝ a x}) \ E) = 0 ∧
      volume ((Ω ∩ {x | inner ℝ a x < 0}) ∩ E) = 0 := by
  set Ω₁ : Set ℝ := coord1 '' Ω
  set E₁ : Set ℝ := coord1 '' E
  have hΩ₁_ne : Ω₁.Nonempty := hne.image coord1
  have hΩ₁_open : IsOpen Ω₁ := coord1.toHomeomorph.isOpenMap Ω hopen
  have hΩ₁_bdd : Bornology.IsBounded Ω₁ := coord1.lipschitz.isBounded_image hbdd
  have hΩ₁_conv : Convex ℝ Ω₁ := hconv.linear_image coord1.toLinearMap
  have hΩ₁_sym : ∀ t, t ∈ Ω₁ ↔ -t ∈ Ω₁ := by
    intro t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, (hsym x).mp hx, map_neg coord1 x⟩
    · rintro ⟨x, hx, hxt⟩
      refine ⟨-x, (hsym (-x)).mpr (by simpa using hx), ?_⟩
      rw [map_neg, hxt, neg_neg]
  rcases symmetric_open_bdd_convex_real_eq_Ioo hΩ₁_ne hΩ₁_open hΩ₁_bdd hΩ₁_conv hΩ₁_sym with
    ⟨R, hR, hΩ₁_eq⟩
  have hE₁_meas : MeasurableSet E₁ := by
    have hEq : E₁ = coord1.symm ⁻¹' E := by
      ext y
      simp only [E₁, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy, coord1.symm_apply_apply]; exact hx,
        fun hy => ⟨coord1.symm y, hy, coord1.apply_symm_apply y⟩⟩
    rw [hEq]
    exact coord1.symm.continuous.measurable hmin.1.1
  have hE₁_sub : E₁ ⊆ Set.Ioo (-R) R := by
    rw [← hΩ₁_eq]
    exact Set.image_mono hmin.1.2.1
  have hΩ_vol : volume Ω = ENNReal.ofReal (2 * R) := by
    rw [← volume_image_coord1 Ω]
    change volume Ω₁ = _
    rw [hΩ₁_eq, Real.volume_Ioo]
    congr 1
    ring
  have hE₁_vol : volume E₁ = ENNReal.ofReal R := by
    have h2E : (2 : ℝ≥0∞) * volume E₁ = (2 : ℝ≥0∞) * ENNReal.ofReal R := by
      calc
        (2 : ℝ≥0∞) * volume E₁ = volume E₁ + volume E₁ := two_mul _
        _ = volume E + volume E := by rw [volume_image_coord1 E]
        _ = volume Ω := hmin.1.2.2
        _ = ENNReal.ofReal (2 * R) := hΩ_vol
        _ = ENNReal.ofReal (R + R) := by ring_nf
        _ = ENNReal.ofReal R + ENNReal.ofReal R := ENNReal.ofReal_add hR.le hR.le
        _ = (2 : ℝ≥0∞) * ENNReal.ofReal R := (two_mul _).symm
    exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h2E
  set F : Set (Space 1) := coord1 ⁻¹' Set.Ioo (0 : ℝ) R
  have hF_bis : IsBisection Ω F := by
    refine ⟨coord1.continuous.measurable isOpen_Ioo.measurableSet, ?_, ?_⟩
    · intro x hx
      have hxΩ₁ : coord1 x ∈ Ω₁ := by
        rw [hΩ₁_eq]
        exact ⟨by linarith [hx.1, hR], hx.2⟩
      rcases hxΩ₁ with ⟨y, hy, hyx⟩
      rwa [← coord1.injective hyx]
    · have hFvol : volume F = ENNReal.ofReal R := by
        rw [volume_preimage_coord1, Real.volume_Ioo, sub_zero]
      rw [hFvol, hΩ_vol, ← ENNReal.ofReal_add hR.le hR.le]
      congr 1
      ring
  have hF_img : coord1 '' F = Set.Ioo (0 : ℝ) R := Set.image_preimage_eq _ coord1.surjective
  have hperim_E₁ : perim1 R E₁ ≤ 1 := by
    calc
      perim1 R E₁ = relativePerimeter Ω E := (relativePerimeter_eq_perim1 hΩ₁_eq).symm
      _ ≤ relativePerimeter Ω F := hmin.2 F hF_bis
      _ = perim1 R (Set.Ioo (0 : ℝ) R) := by rw [relativePerimeter_eq_perim1 hΩ₁_eq, hF_img]
      _ ≤ 1 := perim1_Ioo_zero_le_one hR
  rcases classify_1d hR hE₁_meas hE₁_sub hE₁_vol hperim_E₁ with
    ⟨hpos0, hneg0⟩ | ⟨hneg0, hpos0⟩
  · refine ⟨coord1.symm 1, ?_, ?_, ?_⟩
    · intro h0
      have h1 := congr_arg coord1 h0
      simp at h1
    · rw [← volume_image_coord1]
      have hEq : coord1 '' ((Ω ∩ {x : Space 1 | 0 < inner ℝ (coord1.symm 1) x}) \ E) =
          (Set.Ioo (-R) R ∩ Set.Ioi 0) \ E₁ := by
        rw [Set.image_sdiff coord1.injective, Set.image_inter coord1.injective]
        change (Ω₁ ∩ coord1 '' {x : Space 1 | 0 < inner ℝ (coord1.symm 1) x}) \ E₁ = _
        rw [hΩ₁_eq]
        congr 2
        ext t
        simp only [Set.mem_image, Set.mem_ofPred_eq, inner_coord1_symm, one_mul, Set.mem_Ioi]
        exact ⟨fun ⟨x, hx, hxt⟩ => hxt ▸ hx,
          fun ht => ⟨coord1.symm t, by simpa using ht, coord1.apply_symm_apply t⟩⟩
      rw [hEq]
      exact hpos0
    · rw [← volume_image_coord1]
      have hEq : coord1 '' ((Ω ∩ {x : Space 1 | inner ℝ (coord1.symm 1) x < 0}) ∩ E) =
          (Set.Ioo (-R) R ∩ Set.Iio 0) ∩ E₁ := by
        rw [Set.image_inter coord1.injective, Set.image_inter coord1.injective]
        change (Ω₁ ∩ coord1 '' {x : Space 1 | inner ℝ (coord1.symm 1) x < 0}) ∩ E₁ = _
        rw [hΩ₁_eq]
        congr 2
        ext t
        simp only [Set.mem_image, Set.mem_ofPred_eq, inner_coord1_symm, one_mul, Set.mem_Iio]
        exact ⟨fun ⟨x, hx, hxt⟩ => hxt ▸ hx,
          fun ht => ⟨coord1.symm t, by simpa using ht, coord1.apply_symm_apply t⟩⟩
      rw [hEq]
      exact hneg0
  · refine ⟨coord1.symm (-1), ?_, ?_, ?_⟩
    · intro h0
      have h1 := congr_arg coord1 h0
      simp at h1
    · rw [← volume_image_coord1]
      have hEq : coord1 '' ((Ω ∩ {x : Space 1 | 0 < inner ℝ (coord1.symm (-1)) x}) \ E) =
          (Set.Ioo (-R) R ∩ Set.Iio 0) \ E₁ := by
        rw [Set.image_sdiff coord1.injective, Set.image_inter coord1.injective]
        change (Ω₁ ∩ coord1 '' {x : Space 1 | 0 < inner ℝ (coord1.symm (-1)) x}) \ E₁ = _
        rw [hΩ₁_eq]
        congr 2
        ext t
        simp only [Set.mem_image, Set.mem_ofPred_eq, inner_coord1_symm, neg_one_mul,
          Left.neg_pos_iff, Set.mem_Iio]
        exact ⟨fun ⟨x, hx, hxt⟩ => hxt ▸ hx,
          fun ht => ⟨coord1.symm t, by simpa using ht, coord1.apply_symm_apply t⟩⟩
      rw [hEq]
      exact hneg0
    · rw [← volume_image_coord1]
      have hEq : coord1 '' ((Ω ∩ {x : Space 1 | inner ℝ (coord1.symm (-1)) x < 0}) ∩ E) =
          (Set.Ioo (-R) R ∩ Set.Ioi 0) ∩ E₁ := by
        rw [Set.image_inter coord1.injective, Set.image_inter coord1.injective]
        change (Ω₁ ∩ coord1 '' {x : Space 1 | inner ℝ (coord1.symm (-1)) x < 0}) ∩ E₁ = _
        rw [hΩ₁_eq]
        congr 2
        ext t
        simp only [Set.mem_image, Set.mem_ofPred_eq, inner_coord1_symm, neg_one_mul,
          Left.neg_neg_iff, Set.mem_Ioi]
        exact ⟨fun ⟨x, hx, hxt⟩ => hxt ▸ hx,
          fun ht => ⟨coord1.symm t, by simpa using ht, coord1.apply_symm_apply t⟩⟩
      rw [hEq]
      exact hpos0

end OMA.P_arxiv_1809_10759_R1_H1

theorem OMA.solution : OMA.R_arxiv_1809_10759_R1.H1 := by
  intro n _ Ω E hne hopen hbdd hconv hsym hmin hcase
  rcases hcase with rfl | ⟨a, ha, hpos, hneg⟩
  · rcases OMA.P_arxiv_1809_10759_R1_H1.case_dim_one hne hopen hbdd hconv hsym hmin with
      ⟨a, ha, hpos, hneg⟩
    exact OMA.P_arxiv_1809_10759_R1_H1.case_halfspace hopen hsym a ha hpos hneg
  · exact OMA.P_arxiv_1809_10759_R1_H1.case_halfspace hopen hsym a ha hpos hneg
