import OMAStatements.S_mo_221591

-- Visible graph estimates and regular planar sections.
-- Ray selection follows @yxchen-leo. The projection estimates below use
-- near-isometries of small patches, including a separate bound at tangencies.
namespace OMA.Mo221591

open MeasureTheory Filter Topology Set
open scoped ContDiff NNReal ENNReal

noncomputable section

section Projections

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev screen (u : E) : Submodule ℝ E := (ℝ ∙ u)ᗮ

abbrev proj (u : E) : E →L[ℝ] screen u := (screen u).orthogonalProjectionOnto

abbrev dimP (u : E) : ℕ := Module.finrank ℝ (screen u)

lemma dimP_add_one {u : E} (hu : ‖u‖ = 1) : dimP u + 1 = Module.finrank ℝ E := by
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)), add_comm] at h
  exact h

lemma proj_val {u : E} (hu : ‖u‖ = 1) (z : E) :
    (proj u z : E) = z - inner ℝ u z • u := by
  change (ℝ ∙ u)ᗮ.starProjection z = _
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton ℝ]
  simp [hu]

lemma proj_norm_sq {u : E} (hu : ‖u‖ = 1) (g : E) :
    ‖proj u g‖ ^ 2 = ‖g‖ ^ 2 - inner ℝ g u ^ 2 := by
  change ‖(proj u g : E)‖ ^ 2 = _
  rw [proj_val hu, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    hu, mul_one, sq_abs, real_inner_comm u g]
  ring

-- For a transverse normal g with inner product one against u, this is the
-- linear lift of the projection to the tangent plane. We also use it when
-- the normal is orthogonal to u, where its volume factor can be made large.
def graphLift (u g : E) : screen u →ₗ[ℝ] E where
  toFun z := (z : E) - inner ℝ g (z : E) • u
  map_add' x y := by
    simp only [Submodule.coe_add, inner_add_right, add_smul]
    abel
  map_smul' a x := by
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, real_inner_smul_right,
      smul_sub, smul_smul]

lemma graphLift_apply (u g : E) (z : screen u) :
    graphLift u g z = (z : E) - inner ℝ g (z : E) • u := rfl

lemma graphLift_inner {u : E} (hu : ‖u‖ = 1) (g : E) (v w : screen u) :
    inner ℝ (graphLift u g v) (graphLift u g w) =
      inner ℝ v w + inner ℝ g (v : E) * inner ℝ g (w : E) := by
  have hv : inner ℝ (v : E) u = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
  have hw : inner ℝ u (w : E) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  rw [graphLift_apply, graphLift_apply, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    hv, hw, real_inner_self_eq_norm_sq, hu]
  change _ = inner ℝ (v : E) (w : E) + _
  ring

lemma graphLift_det_sq {u : E} (hu : ‖u‖ = 1) (g : E) :
    (graphLift u g).normDet ^ 2 = 1 + (‖g‖ ^ 2 - inner ℝ g u ^ 2) := by
  let b := stdOrthonormalBasis ℝ (screen u)
  let t := fun i => inner ℝ g ((b i : screen u) : E)
  have hg : Matrix.gram ℝ (fun i => graphLift u g (b i)) =
      1 + Matrix.vecMulVec t t := by
    ext i j
    rw [Matrix.gram_apply, graphLift_inner hu, Matrix.add_apply, Matrix.vecMulVec_apply,
      Matrix.one_apply, orthonormal_iff_ite.mp b.orthonormal]
  have ht : t ⬝ᵥ t = ‖proj u g‖ ^ 2 := by
    rw [dotProduct, ← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [proj, t]
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, real_inner_comm (b i : E) g]
  have hd : (graphLift u g).normDet ^ 2 =
      (Matrix.gram ℝ (fun i => graphLift u g (b i))).det := by
    simpa using (graphLift u g).normDet_sq_eq_det_gram b
  rw [hd, hg, Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow,
    ht, proj_norm_sq hu]

lemma graphLift_proj {u g : E} (hu : ‖u‖ = 1) (hg : inner ℝ g u = 1) (z : E) :
    graphLift u g (proj u z) = z - inner ℝ g z • u := by
  rw [graphLift_apply, proj_val hu, inner_sub_right, real_inner_smul_right, hg, mul_one,
    sub_smul]
  abel

lemma graphLift_tangent {u g : E} (hu : ‖u‖ = 1) (hg : inner ℝ g u = 0) (z : E) :
    graphLift u g (proj u z) = (proj u z : E) - inner ℝ g z • u := by
  rw [graphLift_apply, proj_val hu, inner_sub_right, real_inner_smul_right, hg, mul_zero,
    sub_zero]

end Projections

section Patches

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section PatchVolumes

variable [MeasurableSpace E] [BorelSpace E]

abbrev surface (u : E) : Measure E := μH[(dimP u : ℝ)]
abbrev shadow (u : E) : Measure (screen u) := μH[(dimP u : ℝ)]

lemma finite_shadow {u : E} {s : Set E} (hs : Bornology.IsBounded s) :
    shadow u (proj u '' s) ≠ ⊤ :=
  ((screen u).lipschitzWith_orthogonalProjectionOnto.isBounded_image hs).measure_lt_top.ne

lemma lift_image_le {u g : E} {s : Set E} {c : ℝ} (hc : 0 ≤ c)
    (hs : surface u s ≠ ⊤)
    (h : ∀ y ∈ s, ∀ z ∈ s, ‖graphLift u g (proj u (y - z))‖ ≤ c * ‖y - z‖) :
    (graphLift u g).normDet * (shadow u).real (proj u '' s) ≤
      c ^ dimP u * (surface u).real s := by
  let C : ℝ≥0 := ⟨c, hc⟩
  let F := fun z => graphLift u g (proj u z)
  have hl : LipschitzOnWith C F s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    change dist (F y) (F z) ≤ c * dist y z
    rw [dist_eq_norm_sub, dist_eq_norm_sub]
    simpa only [F, map_sub] using h y hy z hz
  have hv := hl.hausdorffMeasure_image_le (Nat.cast_nonneg (α := ℝ) (dimP u))
  have he : F '' s = graphLift u g '' (proj u '' s) := by
    rw [image_image]
  rw [he, LinearMap.hausdorffMeasure_image, ENNReal.rpow_natCast] at hv
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_lt_top ENNReal.coe_lt_top).ne hs) hv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (graphLift u g).normDet_nonneg,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] at hr
  exact hr

lemma le_lift_image {u g : E} {s : Set E} {c : ℝ} (hc : 0 ≤ c)
    (hs : Bornology.IsBounded s)
    (h : ∀ y ∈ s, ∀ z ∈ s, ‖y - z‖ ≤ c * ‖graphLift u g (proj u (y - z))‖) :
    (surface u).real s ≤
      c ^ dimP u * ((graphLift u g).normDet * (shadow u).real (proj u '' s)) := by
  let C : ℝ≥0 := ⟨c, hc⟩
  let F := fun z : s => graphLift u g (proj u (z : E))
  have hl : AntilipschitzWith C F := by
    apply AntilipschitzWith.of_le_mul_dist
    intro y z
    change dist (y : E) (z : E) ≤ c * dist (F y) (F z)
    rw [dist_eq_norm_sub, dist_eq_norm_sub]
    simpa only [F, map_sub] using h y y.property z z.property
  have hd : 0 ≤ (dimP u : ℝ) := Nat.cast_nonneg _
  have he := (isometry_subtype_coe (s := s)).hausdorffMeasure_image (Or.inl hd) Set.univ
  rw [image_univ, Subtype.range_coe] at he
  have hi : F '' univ = graphLift u g '' (proj u '' s) := by
    rw [image_image, image_univ]
    ext v
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  have hv := hl.le_hausdorffMeasure_image hd Set.univ
  rw [← he, hi, LinearMap.hausdorffMeasure_image, ENNReal.rpow_natCast] at hv
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_lt_top ENNReal.coe_lt_top).ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite_shadow hs))) hv
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (graphLift u g).normDet_nonneg] at hr
  exact hr

end PatchVolumes

def FlatAt (s : Set E) (x g : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝[s] x, ∀ y ∈ U, ∀ z ∈ U,
    |inner ℝ g (y - z)| ≤ ε * ‖y - z‖

lemma FlatAt.scale {s : Set E} {x g : E} (h : FlatAt s x g) {t : ℝ} (ht : 0 < t) :
    FlatAt s x (t • g) := by
  intro ε hε
  obtain ⟨U, hU, hd⟩ := h (ε / t) (div_pos hε ht)
  refine ⟨U, hU, fun y hy z hz => ?_⟩
  rw [real_inner_smul_left, abs_mul, abs_of_pos ht]
  calc
    _ ≤ t * (ε / t * ‖y - z‖) := mul_le_mul_of_nonneg_left (hd y hy z hz) ht.le
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ ht.ne']

lemma FlatAt.mono {s t : Set E} {x g : E} (h : FlatAt s x g) (hs : t ⊆ s) :
    FlatAt t x g := by
  intro ε hε
  obtain ⟨U, hU, h'⟩ := h ε hε
  exact ⟨U, nhdsWithin_mono x hs hU, h'⟩

lemma transverse_lift {u g : E} (hu : ‖u‖ = 1) (hg : ‖g‖ = 1)
    (ha : 0 < inner ℝ g u) :
    ∃ v : E, inner ℝ v u = 1 ∧ (graphLift u v).normDet = (inner ℝ g u)⁻¹ ∧
      v = (inner ℝ g u)⁻¹ • g := by
  let t := (inner ℝ g u)⁻¹
  have ht : 0 < t := inv_pos.mpr ha
  have hv : inner ℝ (t • g) u = 1 := by
    rw [real_inner_smul_left, inv_mul_cancel₀ ha.ne']
  refine ⟨t • g, hv, ?_, rfl⟩
  apply (sq_eq_sq₀ (graphLift u (t • g)).normDet_nonneg ht.le).mp
  rw [graphLift_det_sq hu, hv, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hg, mul_one]
  ring

lemma bigger_than_one {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (h : f 1 < b) :
    ∃ c : ℝ, 1 < c ∧ f c < b := by
  have he : ∀ᶠ c in 𝓝[>] (1 : ℝ), f c < b :=
    (hf.continuousWithinAt (s := Ioi 1) (x := 1)).eventually (gt_mem_nhds h)
  obtain ⟨c, hfc, hc⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨c, hc, hfc⟩

variable [MeasurableSpace E] [BorelSpace E]

-- A tangent patch is projected with arbitrarily small area factor. No
-- statement about critical values of a smooth map is needed.
lemma tangent_patch {u g x : E} {s : Set E} (hu : ‖u‖ = 1) (hg : ‖g‖ = 1)
    (ha : inner ℝ g u = 0) (hf : FlatAt s x g) {b : ℝ} (hb : 0 < b) :
    ∃ U ∈ 𝓝[s] x, ∀ T ⊆ U, surface u T ≠ ⊤ →
      (shadow u).real (proj u '' T) ≤ b * (surface u).real T := by
  let t := (2 : ℝ) ^ dimP u / b
  have ht : 0 < t := by
    unfold t
    positivity
  let v := t • g
  have hv : inner ℝ v u = 0 := by rw [show v = t • g from rfl, real_inner_smul_left, ha, mul_zero]
  have hd : t ≤ (graphLift u v).normDet := by
    have he := graphLift_det_sq hu v
    have hn : ‖v‖ = t := by simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hg, mul_one]
    rw [hv, hn] at he
    by_contra! h
    linarith only [he, mul_self_lt_mul_self (graphLift u v).normDet_nonneg h]
  obtain ⟨U, hU, hc⟩ := (hf.scale ht) 1 zero_lt_one
  refine ⟨U, hU, fun T hT hfin => ?_⟩
  have hl := lift_image_le (u := u) (g := v) (by norm_num : (0 : ℝ) ≤ 2) hfin (by
    intro y hy z hz
    rw [graphLift_tangent hu hv]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
    have hh : |inner ℝ v (y - z)| ≤ 1 * ‖y - z‖ := hc y (hT hy) z (hT hz)
    have hp : ‖(proj u (y - z) : E)‖ ≤ ‖y - z‖ :=
      (screen u).norm_orthogonalProjectionOnto_apply_le _
    linarith only [hh, hp])
  refine le_of_mul_le_mul_left ?_ ht
  calc
    _ ≤ _ := (mul_le_mul_of_nonneg_right hd measureReal_nonneg).trans hl
    _ = _ := by rw [← mul_assoc t, div_mul_cancel₀ _ hb.ne']

lemma upper_patch {u g x : E} {s : Set E} (hu : ‖u‖ = 1) (hg : ‖g‖ = 1)
    (ha : 0 ≤ inner ℝ g u) (hf : FlatAt s x g) {b : ℝ} (hb : inner ℝ g u < b) :
    ∃ U ∈ 𝓝[s] x, ∀ T ⊆ U, surface u T ≠ ⊤ →
      (shadow u).real (proj u '' T) ≤ b * (surface u).real T := by
  rcases ha.eq_or_lt with hz | hp
  · exact tangent_patch hu hg hz.symm hf (hz.trans_lt hb)
  obtain ⟨v, hv, hd, rfl⟩ := transverse_lift hu hg hp
  have ht := inv_pos.mpr hp
  have h1 : 1 < (inner ℝ g u)⁻¹ * b := by
    rw [inv_mul_eq_div]
    exact (one_lt_div hp).mpr hb
  obtain ⟨c, hc, hc'⟩ := bigger_than_one
    (f := fun t => t ^ dimP u) (by fun_prop) (b := (inner ℝ g u)⁻¹ * b)
    (by simpa only [one_pow] using h1)
  obtain ⟨U, hU, hh⟩ := (hf.scale ht) (c - 1) (sub_pos.mpr hc)
  refine ⟨U, hU, fun T hT hfin => ?_⟩
  have hl := lift_image_le (g := (inner ℝ g u)⁻¹ • g) (u := u)
      (zero_le_one.trans hc.le) hfin (by
    intro y hy z hz
    rw [graphLift_proj hu hv]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
    linarith only [hh y (hT hy) z (hT hz)])
  rw [hd] at hl
  refine le_of_mul_le_mul_left ?_ ht
  rw [← mul_assoc _ b]
  exact hl.trans (mul_le_mul_of_nonneg_right hc'.le measureReal_nonneg)

lemma lower_patch {u g x : E} {s : Set E} (hu : ‖u‖ = 1) (hg : ‖g‖ = 1)
    (hf : FlatAt s x g) {b : ℝ} (hb : b < inner ℝ g u) :
    ∃ U ∈ 𝓝[s] x, ∀ T ⊆ U, Bornology.IsBounded T →
      b * (surface u).real T ≤ (shadow u).real (proj u '' T) := by
  by_cases hb0 : b ≤ 0
  · refine ⟨univ, univ_mem, fun T _ _ => ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg hb0 measureReal_nonneg).trans measureReal_nonneg
  have hpos := lt_of_not_ge hb0
  have ha := hpos.trans hb
  obtain ⟨v, hv, hd, rfl⟩ := transverse_lift hu hg ha
  have ht := inv_pos.mpr ha
  obtain ⟨c, hc, hc'⟩ := bigger_than_one
    (f := fun t => b * t ^ dimP u) (by fun_prop) (b := inner ℝ g u)
    (by simpa only [one_pow, mul_one] using hb)
  have hc0 := zero_lt_one.trans hc
  obtain ⟨U, hU, hh⟩ := (hf.scale ht) ((c - 1) / c) (div_pos (sub_pos.mpr hc) hc0)
  refine ⟨U, hU, fun T hT hbd => ?_⟩
  have hl := le_lift_image (u := u) (g := (inner ℝ g u)⁻¹ • g) hc0.le hbd (by
    intro y hy z hz
    rw [graphLift_proj hu hv]
    have h₁ := norm_sub_norm_le (y - z) (inner ℝ ((inner ℝ g u)⁻¹ • g) (y - z) • u)
    rw [norm_smul, Real.norm_eq_abs, hu, mul_one] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (hh y (hT hy) z (hT hz)) hc0.le
    rw [← mul_assoc c, mul_div_cancel₀ _ hc0.ne'] at h₂
    linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hc0.le])
  rw [hd] at hl
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hl hpos.le
    _ = (b * c ^ dimP u) * ((inner ℝ g u)⁻¹ * (shadow u).real (proj u '' T)) := by ring
    _ ≤ inner ℝ g u * ((inner ℝ g u)⁻¹ * (shadow u).real (proj u '' T)) :=
      mul_le_mul_of_nonneg_right hc'.le (mul_nonneg ht.le measureReal_nonneg)
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

end Patches

section Glue

variable {E : Type} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
  {s : Set E}

-- Split the finite cover into disjoint measurable pieces. The two directions
-- of the area estimate use opposite signs of the same subadditivity argument.
lemma on_compact_pieces (hk : IsCompact s) (p : Set E → Prop) (he : p ∅)
    (hunion : ∀ A B : Set E, A ⊆ s → B ⊆ s → MeasurableSet A → MeasurableSet B →
      Disjoint A B → p A → p B → p (A ∪ B))
    (hloc : ∀ x ∈ s, ∃ U ∈ 𝓝[s] x, ∀ T ⊆ U, T ⊆ s → MeasurableSet T → p T) :
    p s := by
  let q := fun t : Set E => ∃ V : Set E, IsOpen V ∧ t ⊆ V ∧
    ∀ T ⊆ V, T ⊆ s → MeasurableSet T → p T
  have hq : q s := by
    refine hk.induction_on (p := q) ?_ ?_ ?_ ?_
    · refine ⟨∅, isOpen_empty, Subset.rfl, fun T hT _ _ => ?_⟩
      rwa [subset_empty_iff.mp hT]
    · rintro A B hAB ⟨V, ho, hB, hV⟩
      exact ⟨V, ho, hAB.trans hB, hV⟩
    · rintro A B ⟨V, ho, hA, hV⟩ ⟨W, hw, hB, hW⟩
      refine ⟨V ∪ W, ho.union hw, union_subset_union hA hB, ?_⟩
      intro T hT hS hm
      have hs₁ : T ∩ V ⊆ s := inter_subset_left.trans hS
      have hs₂ : T \ V ⊆ s := sdiff_subset.trans hS
      have hm₁ := hm.inter ho.measurableSet
      have hm₂ := hm.diff ho.measurableSet
      have hW' : T \ V ⊆ W := fun _ h => (hT h.1).resolve_left h.2
      have hj : Disjoint (T ∩ V) (T \ V) := disjoint_left.mpr fun _ h h' => h'.2 h.2
      rw [← inter_union_sdiff T V]
      exact hunion _ _ hs₁ hs₂ hm₁ hm₂ hj (hV _ inter_subset_right hs₁ hm₁)
        (hW _ hW' hs₂ hm₂)
    · intro x hx
      obtain ⟨U, hU, h⟩ := hloc x hx
      obtain ⟨V, ho, hv, hsub⟩ := mem_nhdsWithin.mp hU
      refine ⟨V, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hv), V, ho, Subset.rfl, ?_⟩
      exact fun T hT hS => h T ((subset_inter hT hS).trans hsub) hS
  obtain ⟨V, _, hv, h⟩ := hq
  exact h _ hv Subset.rfl hk.measurableSet

lemma compact_integral_bound {μ : Measure E} {f : E → ℝ} {F : Set E → ℝ}
    (hk : IsCompact s) (hm : μ s ≠ ⊤) (hc : ContinuousOn f s) (he : F ∅ = 0)
    (hadd : ∀ A B : Set E, A ⊆ s → B ⊆ s → MeasurableSet A → MeasurableSet B →
      Disjoint A B → F (A ∪ B) ≤ F A + F B)
    (hloc : ∀ x ∈ s, ∀ b : ℝ, f x < b →
      ∃ U ∈ 𝓝[s] x, ∀ T ⊆ U, T ⊆ s → F T ≤ b * μ.real T) :
    F s ≤ ∫ x in s, f x ∂μ := by
  have hi : IntegrableOn f s μ :=
    hc.integrableOn_of_subset_isCompact hk hk.measurableSet Subset.rfl hm
  have hw (ε : ℝ) (hε : 0 < ε) : F s ≤ (∫ x in s, f x ∂μ) + μ.real s * ε := by
    let p := fun T : Set E => F T ≤ (∫ x in T, f x ∂μ) + μ.real T * ε
    refine on_compact_pieces hk p (by simp [p, he]) ?_ ?_
    · intro A B hA hB hma hmb hd hp hq
      unfold p at *
      rw [setIntegral_union hd hmb (hi.mono_set hA) (hi.mono_set hB),
        measureReal_union hd hmb (measure_ne_top_of_subset hA hm) (measure_ne_top_of_subset hB hm)]
      linarith only [hadd A B hA hB hma hmb hd, hp, hq]
    · intro x hx
      obtain ⟨U, hU, h⟩ := hloc x hx (f x + ε / 2) (by linarith)
      have hn : ∀ᶠ y in 𝓝[s] x, f x - ε / 2 < f y :=
        (hc x hx).eventually (lt_mem_nhds (by linarith))
      refine ⟨U ∩ {y | f x - ε / 2 < f y}, inter_mem hU hn, ?_⟩
      intro T hT hs ht
      have hb : IntegrableOn (fun _ => f x - ε / 2) T μ :=
        integrableOn_const (measure_ne_top_of_subset hs hm)
      have hlow := setIntegral_mono_on hb (hi.mono_set hs) ht
        (fun y hy => le_of_lt (show f x - ε / 2 < f y from (hT hy).2))
      rw [setIntegral_const, smul_eq_mul] at hlow
      unfold p
      linarith only [h T (hT.trans inter_subset_left) hs, hlow]
  have ht : Continuous (fun t : ℝ => (∫ x in s, f x ∂μ) + μ.real s * t) := by fun_prop
  have h0 : F s ≤ (∫ x in s, f x ∂μ) + μ.real s * 0 := by
    apply ge_of_tendsto (ht.continuousWithinAt (s := Ioi 0) (x := 0))
    filter_upwards [self_mem_nhdsWithin] with ε hε using hw ε hε
  simpa only [mul_zero, add_zero] using h0

end Glue

section Area

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E} {u : E} {N : E → E}

lemma projection_upper (hu : ‖u‖ = 1) (hk : IsCompact s) (hm : surface u s ≠ ⊤)
    (hc : ContinuousOn N s) (hn : ∀ x ∈ s, ‖N x‖ = 1)
    (hp : ∀ x ∈ s, 0 ≤ inner ℝ (N x) u) (hf : ∀ x ∈ s, FlatAt s x (N x)) :
    (shadow u).real (proj u '' s) ≤ ∫ x in s, inner ℝ (N x) u ∂surface u := by
  refine compact_integral_bound (F := fun T => (shadow u).real (proj u '' T))
    hk hm (hc.inner continuousOn_const) (by simp) ?_ ?_
  · intro A B _ _ _ _ _
    rw [image_union]
    exact measureReal_union_le _ _
  · intro x hx b hb
    obtain ⟨U, hu', h⟩ := upper_patch hu (hn x hx) (hp x hx) (hf x hx) hb
    exact ⟨U, hu', fun T hT hs => h T hT (measure_ne_top_of_subset hs hm)⟩

lemma projection_lower (hu : ‖u‖ = 1) (hk : IsCompact s) (hm : surface u s ≠ ⊤)
    (hc : ContinuousOn N s) (hn : ∀ x ∈ s, ‖N x‖ = 1)
    (hi : InjOn (proj u) s) (hf : ∀ x ∈ s, FlatAt s x (N x)) :
    (∫ x in s, inner ℝ (N x) u ∂surface u) ≤ (shadow u).real (proj u '' s) := by
  apply neg_le_neg_iff.mp
  rw [← integral_neg]
  refine compact_integral_bound (F := fun T => -(shadow u).real (proj u '' T))
    hk hm (hc.inner continuousOn_const).neg (by simp) ?_ ?_
  · intro A B hA hB _ hmb hd
    have hj : Disjoint (proj u '' A) (proj u '' B) := by
      apply disjoint_image_image
      intro a ha b hb he
      have hab := hi (hA ha) (hB hb) he
      exact disjoint_left.mp hd ha (hab.symm ▸ hb)
    have hM := hmb.image_of_continuousOn_injOn (proj u).continuous.continuousOn (hi.mono hB)
    rw [image_union, measureReal_union hj hM (finite_shadow (hk.isBounded.subset hA))
      (finite_shadow (hk.isBounded.subset hB)), neg_add]
  · intro x hx b hb
    obtain ⟨U, hu', h⟩ := lower_patch hu (hn x hx) (hf x hx) (b := -b) (by linarith only [hb])
    refine ⟨U, hu', fun T hT hs => ?_⟩
    linarith only [h T hT (hk.isBounded.subset hs)]

lemma on_sphere_norm {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) : ‖x‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using hx

lemma sphere_flat (hs : s ⊆ Metric.sphere (0 : E) 1) (x : E) : FlatAt s x x := by
  intro ε hε
  refine ⟨s ∩ Metric.ball x ε, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hε), ?_⟩
  rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩
  have hdist (v : E) (h : v ∈ Metric.ball x ε) : ‖x - v‖ ≤ ε := by
    rw [← dist_eq_norm_sub, dist_comm]
    exact (Metric.mem_ball.mp h).le
  have hbound (v : E) (hv : v ∈ Metric.ball x ε) :
      |inner ℝ (x - v) (y - z)| ≤ ε * ‖y - z‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hdist v hv) (norm_nonneg _))
  have he : 2 * inner ℝ x (y - z) =
      inner ℝ (x - y) (y - z) + inner ℝ (x - z) (y - z) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
      on_sphere_norm (hs hy), on_sphere_norm (hs hz), real_inner_comm z y]
    ring
  have h := (abs_add_le _ _).trans (add_le_add (hbound y hy') (hbound z hz'))
  rw [← he, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at h
  linarith only [h]

lemma hemisphere_inj (hu : ‖u‖ = 1) :
    InjOn (proj u) (Metric.sphere (0 : E) 1 ∩ {x | 0 ≤ inner ℝ x u}) := by
  rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩ he
  have h := congrArg (fun v : screen u => ‖v‖ ^ 2) he
  change ‖proj u y‖ ^ 2 = ‖proj u z‖ ^ 2 at h
  rw [proj_norm_sq hu, proj_norm_sq hu, on_sphere_norm hy, on_sphere_norm hz] at h
  have ha : inner ℝ y u = inner ℝ z u := (sq_eq_sq₀ hy' hz').mp (by linarith only [h])
  have he' : (proj u y : E) = (proj u z : E) := congrArg Subtype.val he
  rw [proj_val hu, proj_val hu, real_inner_comm y u, real_inner_comm z u, ha] at he'
  rw [sub_eq_add_neg, sub_eq_add_neg] at he'
  exact add_right_cancel he'

-- The upper hemisphere is a graph. Its projected measure calibrates all
-- other projected volumes in the same Hausdorff normalization.
lemma sphere_calibration (hu : ‖u‖ = 1) (hm : surface u (Metric.sphere (0 : E) 1) ≠ ⊤) :
    (∫ x in Metric.sphere (0 : E) 1, max (inner ℝ x u) 0 ∂surface u) ≤
      (shadow u).real (Metric.ball 0 1) := by
  let R := Metric.sphere (0 : E) 1
  let H := R ∩ {x | 0 ≤ inner ℝ x u}
  have hr : IsCompact R := isCompact_sphere _ _
  have hk : IsCompact H := hr.inter_right (isClosed_le continuous_const
    (continuous_id.inner continuous_const))
  have hs : H ⊆ R := inter_subset_left
  have he : (∫ x in R, max (inner ℝ x u) 0 ∂surface u) =
      ∫ x in H, inner ℝ x u ∂surface u := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hr.measurableSet hs ?_).trans ?_
    · intro x hx
      exact max_eq_right (le_of_not_ge (fun h => hx.2 ⟨hx.1, h⟩))
    · exact setIntegral_congr_fun hk.measurableSet fun x hx => max_eq_left hx.2
  rw [he]
  have hl := projection_lower (N := fun x => x) hu hk (measure_ne_top_of_subset hs hm)
    continuousOn_id (fun _ hx => on_sphere_norm (hs hx)) (hemisphere_inj hu)
    (fun x _ => sphere_flat hs x)
  have him : proj u '' H ⊆ Metric.closedBall 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((screen u).norm_orthogonalProjectionOnto_apply_le x).trans_eq (on_sphere_norm (hs hx))
  refine hl.trans ((measureReal_mono him (isCompact_closedBall _ _).measure_lt_top.ne).trans_eq ?_)
  rw [measureReal_def, measureReal_def, Measure.addHaar_unitClosedBall_eq_addHaar_unitBall]

end Area

section Rays

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u x : E} {φ : E → ℝ}

def freeRay (φ : E → ℝ) (x u : E) : Prop := ∀ t : ℝ, 0 < t → 0 ≤ φ (x + t • u)

lemma freeRay_closed {Y : Type} [TopologicalSpace Y] {X U : Y → E}
    (hc : Continuous φ) (hx : Continuous X) (hu : Continuous U) :
    IsClosed {z | freeRay φ (X z) (U z)} := by
  have he : {z | freeRay φ (X z) (U z)} =
      ⋂ t : ℝ, ⋂ (_ : 0 < t), {z | 0 ≤ φ (X z + t • U z)} := by
    ext z
    simp only [freeRay, mem_iInter, mem_setOf_eq]
  rw [he]
  exact isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le continuous_const (hc.comp (hx.add (continuous_const.smul hu)))

lemma freeRay_derivative (hφ : ContDiff ℝ ∞ φ) (hx : φ x = 0) (hf : freeRay φ x u) :
    0 ≤ fderiv ℝ φ x u := by
  let q := fun t : ℝ => x + t • u
  have hq : HasDerivAt q u 0 := by
    simpa [q] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x
  have hd : HasDerivAt (φ ∘ q) (fderiv ℝ φ x u) 0 := by
    have hh := ((contDiff_infty_iff_fderiv.mp hφ).1 (q 0)).hasFDerivAt.comp_hasDerivAt 0 hq
    simpa only [q, zero_smul, add_zero] using hh
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simpa only [Function.comp_apply, q, zero_add, zero_smul, add_zero, hx, sub_zero,
    smul_eq_mul] using mul_nonneg (inv_pos.mpr ht).le (hf t ht)

def normal (φ : E → ℝ) (x : E) : E := ‖gradient φ x‖⁻¹ • gradient φ x

lemma grad_pos (hr : fderiv ℝ φ x ≠ 0) : 0 < ‖gradient φ x‖ := by
  apply norm_pos_iff.mpr
  intro hz
  apply hr
  rw [← toDual_gradient, hz, map_zero]

lemma normal_unit (hr : fderiv ℝ φ x ≠ 0) : ‖normal φ x‖ = 1 := by
  rw [normal, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (grad_pos hr)),
    inv_mul_cancel₀ (grad_pos hr).ne']

lemma normal_inner (φ : E → ℝ) (x u : E) :
    inner ℝ (normal φ x) u = ‖gradient φ x‖⁻¹ * fderiv ℝ φ x u := by
  rw [normal, real_inner_smul_left, inner_gradient_left]

lemma normal_continuousOn (hφ : ContDiff ℝ ∞ φ)
    (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0) : ContinuousOn (normal φ) (φ ⁻¹' {0}) := by
  have hg : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (contDiff_infty_iff_fderiv.mp hφ).2.continuous
  exact (hg.norm.continuousOn.inv₀ (fun x hx => (grad_pos (hr x hx)).ne')).smul hg.continuousOn

lemma zero_flat (hφ : ContDiff ℝ ∞ φ) (hr : fderiv ℝ φ x ≠ 0) :
    FlatAt (φ ⁻¹' {0}) x (normal φ x) := by
  refine FlatAt.scale ?_ (inv_pos.mpr (grad_pos hr))
  intro ε hε
  let c : ℝ≥0 := ⟨ε, hε.le⟩
  have hc : 0 < c := hε
  have hd : HasStrictFDerivAt φ (fderiv ℝ φ x) x := hφ.hasStrictFDerivAt (by simp)
  obtain ⟨U, hu, h⟩ := hd.approximates_deriv_on_nhds (Or.inr hc)
  refine ⟨(φ ⁻¹' {0}) ∩ U, inter_mem_nhdsWithin _ hu, ?_⟩
  rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩
  change φ y = 0 at hy
  change φ z = 0 at hz
  have h' := h y hy' z hz'
  rw [hy, hz, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs] at h'
  rw [inner_gradient_left]
  exact h'

end Rays

section Angles

abbrev Dir (E : Type) [NormedAddCommGroup E] : Type := Metric.sphere (0 : E) 1

lemma dir_unit {E : Type} [NormedAddCommGroup E] (u : Dir E) : ‖(u : E)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using u.property

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

abbrev directions (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (Dir E) :=
  (volume : Measure E).toSphere

def dirMap (e : E ≃ₗᵢ[ℝ] E) (v : Dir E) : Dir E :=
  ⟨e v, Metric.mem_sphere.mpr (by rw [dist_zero_right, e.norm_map, dir_unit])⟩

lemma dirMap_cont (e : E ≃ₗᵢ[ℝ] E) : Continuous (dirMap e) :=
  (e.continuous.comp continuous_subtype_val).subtype_mk _

lemma dirMap_inj (e : E ≃ₗᵢ[ℝ] E) : Function.Injective (dirMap e) := by
  intro v w h
  exact Subtype.ext (e.injective (congrArg Subtype.val h))

open scoped Pointwise in
lemma rotate_sector (e : E ≃ₗᵢ[ℝ] E) (s : Set (Dir E)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (dirMap e ⁻¹' s)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext z
  constructor
  · rintro ⟨t, ht, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨t, ht, e v, ⟨dirMap e v, hv, rfl⟩, (map_smul e t (v : E)).symm⟩
  · rintro ⟨t, ht, _, ⟨v, hv, rfl⟩, he⟩
    have hh : dirMap e (dirMap e.symm v) = v := Subtype.ext (e.apply_symm_apply _)
    refine ⟨t, ht, (dirMap e.symm v : E), ⟨dirMap e.symm v, ?_, rfl⟩, ?_⟩
    · change dirMap e (dirMap e.symm v) ∈ s
      rwa [hh]
    · apply e.injective
      change e (t • e.symm (v : E)) = e z
      rw [map_smul, e.apply_symm_apply]
      exact he

lemma preserves_directions (e : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (dirMap e) (directions E) (directions E) := by
  have hc := (dirMap_cont e).measurable
  refine ⟨hc, ?_⟩
  ext s hs
  rw [Measure.map_apply hc hs, directions, Measure.toSphere_apply' _ (hc hs),
    Measure.toSphere_apply' _ hs, rotate_sector,
    e.measurePreserving.measure_preimage_emb (e.continuous.measurableEmbedding e.injective)]

def cosPos (x : E) (u : Dir E) : ℝ := max (inner ℝ x (u : E)) 0

def cosMass (x : E) : ℝ := ∫ u, cosPos x u ∂directions E

lemma cosPos_cont (x : E) : Continuous (cosPos x) :=
  (continuous_const.inner continuous_subtype_val).max continuous_const

lemma cosMass_pos {x : E} (hx : ‖x‖ = 1) : 0 < cosMass x := by
  have hc := cosPos_cont x
  let v : Dir E := ⟨x, Metric.mem_sphere.mpr (by rwa [dist_zero_right])⟩
  refine integral_pos_of_integrable_nonneg_nonzero (μ := directions E) (x := v)
    hc (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => le_max_right _ _) ?_
  change max (inner ℝ x x) 0 ≠ 0
  simp [real_inner_self_eq_norm_sq, hx]

lemma cosMass_eq {x y : E} (h : ‖x‖ = ‖y‖) : cosMass x = cosMass y := by
  let e : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (x - y))ᗮ.reflection
  have he : e x = y := Submodule.reflection_sub h
  have hi := (preserves_directions e).integral_comp
    ((dirMap_cont e).measurableEmbedding (dirMap_inj e)) (cosPos y)
  refine Eq.trans ?_ hi
  apply integral_congr_ae
  filter_upwards with u
  change max (inner ℝ x (u : E)) 0 = max (inner ℝ y (e (u : E))) 0
  rw [← he, e.inner_map_map]

def sphereFlux (d : ℝ) (u : Dir E) : ℝ :=
  ∫ x in Metric.sphere (0 : E) 1, cosPos x u ∂μH[d]

lemma sphereFlux_eq (d : ℝ) (u v : Dir E) : sphereFlux d u = sphereFlux d v := by
  let e : E ≃ₗᵢ[ℝ] E := (ℝ ∙ ((u : E) - (v : E)))ᗮ.reflection
  have he : e (u : E) = v := Submodule.reflection_sub ((dir_unit u).trans (dir_unit v).symm)
  have hp : MeasurePreserving e μH[d] μH[d] := e.toIsometryEquiv.measurePreserving_hausdorffMeasure d
  have hi := hp.setIntegral_preimage_emb (e.continuous.measurableEmbedding e.injective)
    (fun x => cosPos x v) (Metric.sphere 0 1)
  rw [e.preimage_sphere, map_zero] at hi
  refine Eq.trans ?_ hi
  apply integral_congr_ae
  filter_upwards with x
  change max (inner ℝ x (u : E)) 0 = max (inner ℝ (e x) (v : E)) 0
  rw [← he, e.inner_map_map]

-- Integrating the cosine over the two spheres in either order identifies
-- the constant, without computing any ball or sphere volume.
lemma sphere_balance (d : ℝ) (u : Dir E)
    (hm : μH[d] (Metric.sphere (0 : E) 1) ≠ ⊤) :
    (directions E).real univ * sphereFlux d u =
      (μH[d] : Measure E).real (Metric.sphere (0 : E) 1) * cosMass (u : E) := by
  let R := Metric.sphere (0 : E) 1
  let σ : Measure E := μH[d]
  haveI : IsFiniteMeasure (σ.restrict R) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hm.lt_top⟩
  have hc : Continuous (Function.uncurry (cosPos (E := E))) :=
    (continuous_fst.inner (continuous_subtype_val.comp continuous_snd)).max continuous_const
  have hi : Integrable (Function.uncurry cosPos) ((σ.restrict R).prod (directions E)) := by
    have hk : IsCompact (R ×ˢ (univ : Set (Dir E))) :=
      (isCompact_sphere _ _).prod isCompact_univ
    have h := hc.continuousOn.integrableOn_compact (μ := (σ.restrict R).prod (directions E)) hk
    have hmem : ∀ᵐ z ∂(σ.restrict R).prod (directions E), z ∈ R ×ˢ (univ : Set (Dir E)) := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := directions E)).ae (self_mem_ae_restrict
        (μ := σ) (isCompact_sphere (0 : E) 1).measurableSet)] with z hz
      exact ⟨hz, mem_univ _⟩
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at h
  calc
    _ = ∫ _ : Dir E, sphereFlux d u ∂directions E := by rw [integral_const, smul_eq_mul]
    _ = ∫ v : Dir E, ∫ x in R, cosPos x v ∂σ ∂directions E := by
      exact integral_congr_ae (ae_of_all _ fun v => sphereFlux_eq d u v)
    _ = ∫ x in R, cosMass x ∂σ := (integral_integral_swap hi).symm
    _ = ∫ _ in R, cosMass (u : E) ∂σ := by
      exact setIntegral_congr_fun (isCompact_sphere _ _).measurableSet
        (fun x hx => cosMass_eq ((on_sphere_norm hx).trans (dir_unit u).symm))
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

end Angles

section Fubini

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {φ : E → ℝ} {x : E}

def projectionRatio (A : Set E) (u : Dir E) : ℝ :=
  volume.real (proj (u : E) '' A) / volume.real (Metric.ball (0 : screen (u : E)) 1)

lemma haar_real_open (μ : Measure E) [μ.IsAddHaarMeasure] {A : Set E} (ho : IsOpen A) :
    μ.real A = (Measure.addHaarScalarFactor μ volume : ℝ) * volume.real A := by
  rw [measureReal_def, measureReal_def,
    Measure.measure_isAddHaarMeasure_eq_smul_of_isOpen μ volume ho,
    ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]

lemma ratio_shadow {A : Set E} (ho : IsOpen A) (u : Dir E) :
    (shadow (u : E)).real (Metric.ball 0 1) * projectionRatio A u =
      (shadow (u : E)).real (proj (u : E) '' A) := by
  let K := screen (u : E)
  have hs : Function.Surjective (proj (u : E)) :=
    fun y => ⟨(y : E), Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  have hp : IsOpen (proj (u : E) '' A) := (proj (u : E)).isOpenMap hs A ho
  have hb : 0 < volume.real (Metric.ball (0 : K) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : K) zero_lt_one).ne'
      measure_ball_ne_top
  rw [haar_real_open _ Metric.isOpen_ball, haar_real_open _ hp, projectionRatio, mul_assoc,
    mul_div_cancel₀ _ hb.ne']

def rayWeight (φ : E → ℝ) (x : E) (u : Dir E) : ℝ :=
  {z : E × Dir E | freeRay φ z.1 (z.2 : E)}.indicator
    (fun z => cosPos (normal φ z.1) z.2) (x, u)

lemma rayWeight_mass (hφ : Continuous φ) (x : E) :
    (∫ u, rayWeight φ x u ∂directions E) =
      ∫ u in {u : Dir E | freeRay φ x (u : E)}, cosPos (normal φ x) u ∂directions E := by
  have hm : MeasurableSet {u : Dir E | freeRay φ x (u : E)} :=
    (freeRay_closed hφ continuous_const continuous_subtype_val).measurableSet
  rw [← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with u
  by_cases h : freeRay φ x (u : E) <;> simp [rayWeight, Set.indicator, h]

lemma rayWeight_integrable (hφ : ContDiff ℝ ∞ φ)
    (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0) (hk : IsCompact (φ ⁻¹' {0}))
    {σ : Measure E} (hm : σ (φ ⁻¹' {0}) ≠ ⊤) :
    Integrable (Function.uncurry (rayWeight φ))
      ((σ.restrict (φ ⁻¹' {0})).prod (directions E)) := by
  let Z := φ ⁻¹' {0}
  let T := Z ×ˢ (univ : Set (Dir E))
  let μ := (σ.restrict Z).prod (directions E)
  haveI : IsFiniteMeasure (σ.restrict Z) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hm.lt_top⟩
  have hi : Integrable (fun z : E × Dir E => cosPos (normal φ z.1) z.2) μ := by
    have hc : ContinuousOn (fun z : E × Dir E => cosPos (normal φ z.1) z.2) T := by
      have hN : ContinuousOn (fun z : E × Dir E => normal φ z.1) T :=
        (normal_continuousOn hφ hr).comp continuous_fst.continuousOn (fun _ hz => hz.1)
      exact (hN.inner (𝕜 := ℝ) (continuous_subtype_val.comp continuous_snd).continuousOn).sup
        continuousOn_const
    have ht : IsCompact T := hk.prod isCompact_univ
    have hmem : ∀ᵐ z ∂μ, z ∈ T := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := directions E)).ae
        (self_mem_ae_restrict (μ := σ) hk.measurableSet)] with z hz
      exact ⟨hz, mem_univ _⟩
    have h := hc.integrableOn_compact (μ := μ) ht
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at h
  exact hi.indicator (freeRay_closed hφ.continuous continuous_fst
    (continuous_subtype_val.comp continuous_snd)).measurableSet

end Fubini

end
end OMA.Mo221591

-- Generic transversality for the two-plane argument of @yxchen-leo.
-- Use the two normal coordinates of arbitrary vectors to encode the
-- origin of an affine plane. This lets the parameter map have equal
-- source and target dimension.
namespace OMA.Mo221591.Slicing

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

noncomputable section

section Incidence

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {φ : E → ℝ}

def Cuts (φ : E → ℝ) (u v z : E) : Prop :=
  ∀ x, φ x = 0 → fderiv ℝ φ x u = 0 → fderiv ℝ φ x v = 0 →
    ∀ a b : ℝ, z ≠ x + a • u + b • v

def tangPart (g y : E) : E := inner ℝ g g • y - inner ℝ g y • g

def encode (g u : E) (a : ℝ) : E := (inner ℝ g g)⁻¹ • (u + a • g)

lemma encode_exact {g u : E} (hg : g ≠ 0) (hu : inner ℝ g u = 0) (a : ℝ) :
    inner ℝ g (encode g u a) = a ∧ tangPart g (encode g u a) = u := by
  have hp : inner ℝ g g ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hg)
  have h : inner ℝ g (encode g u a) = a := by
    rw [encode, real_inner_smul_right, inner_add_right, real_inner_smul_right, hu,
      zero_add, mul_left_comm, inv_mul_cancel₀ hp, mul_one]
  refine ⟨h, ?_⟩
  rw [tangPart, h, encode, smul_smul, mul_inv_cancel₀ hp, one_smul, add_sub_cancel_right]

def incident (φ : E → ℝ) (p : E × E × E) : E × E × E :=
  let g := gradient φ p.1
  let u := tangPart g p.2.1
  let v := tangPart g p.2.2
  (u, v, p.1 + inner ℝ g p.2.1 • u + inner ℝ g p.2.2 • v)

lemma incident_diff (hφ : ContDiff ℝ ∞ φ) : Differentiable ℝ (incident φ) := by
  have hd := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hφ).2).1
  have hg : Differentiable ℝ (gradient φ) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp hd
  have h₁ : Differentiable ℝ (fun p : E × E × E => gradient φ p.1) :=
    hg.comp differentiable_fst
  have h₂ : Differentiable ℝ (fun p : E × E × E => p.2.1) :=
    differentiable_fst.comp differentiable_snd
  have h₃ : Differentiable ℝ (fun p : E × E × E => p.2.2) :=
    differentiable_snd.comp differentiable_snd
  have hgg : Differentiable ℝ (fun p : E × E × E => inner ℝ (gradient φ p.1) (gradient φ p.1)) :=
    h₁.inner ℝ h₁
  have ha : Differentiable ℝ (fun p : E × E × E => inner ℝ (gradient φ p.1) p.2.1) :=
    h₁.inner ℝ h₂
  have hb : Differentiable ℝ (fun p : E × E × E => inner ℝ (gradient φ p.1) p.2.2) :=
    h₁.inner ℝ h₃
  have hu := (hgg.smul h₂).sub (ha.smul h₁)
  have hv := (hgg.smul h₃).sub (hb.smul h₁)
  exact hu.prodMk (hv.prodMk ((differentiable_fst.add (ha.smul hu)).add (hb.smul hv)))

lemma bad_subset (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0) :
    {p : E × E × E | ¬ Cuts φ p.1 p.2.1 p.2.2} ⊆
      incident φ '' ((φ ⁻¹' {0}) ×ˢ (univ : Set (E × E))) := by
  rintro ⟨u, v, z⟩ h
  change ¬ Cuts φ u v z at h
  unfold Cuts at h
  push Not at h
  obtain ⟨x, hx, hu, hv, a, b, rfl⟩ := h
  have hg : gradient φ x ≠ 0 := by
    intro hz
    apply hr x hx
    rw [← toDual_gradient, hz, map_zero]
  rw [← inner_gradient_left] at hu hv
  obtain ⟨h₁, h₂⟩ := encode_exact hg hu a
  obtain ⟨h₃, h₄⟩ := encode_exact hg hv b
  refine ⟨(x, encode (gradient φ x) u a, encode (gradient φ x) v b),
    ⟨hx, mem_univ _⟩, ?_⟩
  simp only [incident, h₁, h₂, h₃, h₄]

variable [MeasurableSpace E] [BorelSpace E]

lemma volume_null_of_finite_surface {S : Set E}
    (hm : μH[(Module.finrank ℝ E : ℝ) - 1] S ≠ ⊤) : volume S = 0 := by
  have hz : μH[(Module.finrank ℝ E : ℝ)] S = 0 :=
    (Measure.hausdorffMeasure_zero_or_top (sub_lt_self _ zero_lt_one) S).resolve_right hm
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, hz, smul_zero]

lemma ae_cuts_triples (hφ : ContDiff ℝ ∞ φ) (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hm : μH[(Module.finrank ℝ E : ℝ) - 1] (φ ⁻¹' {0}) ≠ ⊤) :
    ∀ᵐ p : E × E × E ∂(volume.prod (volume.prod volume)), Cuts φ p.1 p.2.1 p.2.2 := by
  let μ := (volume : Measure E).prod ((volume : Measure E).prod (volume : Measure E))
  have hpair : ((volume : Measure E).prod (volume : Measure E)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have htriple : μ.IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure E)
      ((volume : Measure E).prod (volume : Measure E))
  have hz : μ ((φ ⁻¹' {0}) ×ˢ (univ : Set (E × E))) = 0 := by
    rw [Measure.prod_prod, volume_null_of_finite_surface hm, zero_mul]
  rw [ae_iff]
  exact measure_mono_null (bad_subset hr)
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (incident_diff hφ).differentiableOn hz)

lemma ae_cuts_vectors (hφ : ContDiff ℝ ∞ φ) (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hm : μH[(Module.finrank ℝ E : ℝ) - 1] (φ ⁻¹' {0}) ≠ ⊤) :
    ∀ᵐ u ∂volume, ∀ᵐ v ∂volume, ∀ᵐ z ∂volume, Cuts φ u v z := by
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_cuts_triples hφ hr hm)] with u hu
  exact Measure.ae_ae_of_ae_prod hu

end Incidence

section ProjectedNullSets

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev perp (u : E) : Submodule ℝ E := screen u
abbrev π₀ (u : E) : E →L[ℝ] perp u := proj u

lemma unit {u : E} (hu : u ∈ Metric.sphere (0 : E) 1) : ‖u‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using hu

lemma decompose {u : E} (hu : ‖u‖ = 1) (x : E) :
    (π₀ u x : E) = x - inner ℝ u x • u := proj_val hu x

lemma radial_ne_zero (k : ℕ) : Measure.volumeIoiPow k ≠ 0 := by
  intro hz
  have h := Measure.volumeIoiPow_apply_Iio k ⟨1, mem_Ioi.mpr zero_lt_one⟩
  have hpos : 0 < ENNReal.ofReal ((1 : ℝ) ^ (k + 1) / (k + 1)) := by positivity
  rw [hz] at h
  exact hpos.ne' h.symm

-- There is no measurability assumption on P in either transfer lemma.
lemma ae_directions_of_ae [MeasurableSpace E] [BorelSpace E] {P : E → Prop}
    (hscale : ∀ u : E, ∀ r : ℝ, 0 < r → P (r • u) → P u)
    (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ u : Dir E ∂(volume : Measure E).toSphere, P (u : E) := by
  let k := Module.finrank ℝ E - 1
  let S := ({0}ᶜ : Set E)
  let e := homeomorphUnitSphereProd E
  have hs : MeasurableSet S := (measurableSet_singleton _).compl
  have hsub : ∀ᵐ x : S ∂(volume : Measure E).comap Subtype.val, P (x : E) := by
    exact (ae_restrict_iff_subtype hs).mp (ae_restrict_of_ae h)
  have he : ∀ᵐ q : Dir E × Ioi (0 : ℝ) ∂(volume : Measure E).toSphere.prod (Measure.volumeIoiPow k),
      P (e.symm q : E) := by
    have hp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
    rw [← hp.map_eq, (homeomorphUnitSphereProd E).measurableEmbedding.ae_map_iff]
    simpa only [e, Homeomorph.symm_apply_apply] using hsub
  haveI : NeZero (Measure.volumeIoiPow k) := ⟨radial_ne_zero k⟩
  filter_upwards [Measure.ae_ae_of_ae_prod he] with u hu
  obtain ⟨r, hr⟩ := hu.exists
  exact hscale u (r : ℝ) r.property hr

def assemble (u : E) : (perp u × ℝ) →ₗ[ℝ] E where
  toFun z := (z.1 : E) + z.2 • u
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
    abel
  map_smul' a x := by
    change a • (x.1 : E) + (a * x.2) • u = a • ((x.1 : E) + x.2 • u)
    rw [smul_add, smul_smul]

lemma assemble_surjective {u : E} (hu : ‖u‖ = 1) : Function.Surjective (assemble u) := by
  intro x
  refine ⟨(π₀ u x, inner ℝ u x), ?_⟩
  change (π₀ u x : E) + inner ℝ u x • u = x
  rw [decompose hu, sub_add_cancel]

lemma proj_assemble (u : E) (z : perp u × ℝ) : π₀ u (assemble u z) = z.1 := by
  have hz : π₀ u u = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero (𝕜 := ℝ) u
  change π₀ u ((z.1 : E) + z.2 • u) = z.1
  rw [map_add, map_smul, hz, smul_zero, add_zero]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z.1

lemma ae_perp [MeasurableSpace E] [BorelSpace E] {u : E} (hu : ‖u‖ = 1) {P : perp u → Prop}
    (h : ∀ᵐ x ∂volume, P (π₀ u x)) :
    ∀ᵐ y ∂volume, P y := by
  let μ := (volume : Measure (perp u)).prod (volume : Measure ℝ)
  obtain ⟨c, hc, he⟩ := (assemble u).exists_map_addHaar_eq_smul_addHaar μ volume
    (assemble_surjective hu)
  have hmap : ∀ᵐ x ∂μ.map (assemble u), P (π₀ u x) := by
    rw [he, Measure.ae_ennreal_smul_measure_iff hc.ne']
    exact h
  have hp : ∀ᵐ z ∂μ, P z.1 := by
    have h' := ae_of_ae_map (assemble u).continuous_of_finiteDimensional.aemeasurable hmap
    simpa only [proj_assemble] using h'
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with y hy
  exact hy.exists.choose_spec

end ProjectedNullSets

section OrthogonalPlanes

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {φ : E → ℝ} {u v z : E}

lemma Cuts.unscale_left {r : ℝ} (h : Cuts φ (r • u) v z) (hr : 0 < r) : Cuts φ u v z := by
  intro x hx hu hv a b he
  refine h x hx (by rw [map_smul, hu, smul_zero]) hv (a / r) b ?_
  rwa [smul_smul, div_mul_cancel₀ _ hr.ne']

lemma Cuts.unscale_right {r : ℝ} (h : Cuts φ u (r • v) z) (hr : 0 < r) : Cuts φ u v z := by
  intro x hx hu hv a b he
  refine h x hx hu (by rw [map_smul, hv, smul_zero]) a (b / r) ?_
  rwa [smul_smul, div_mul_cancel₀ _ hr.ne']

lemma Cuts.shear (h : Cuts φ u v z) (c : ℝ) : Cuts φ u (v - c • u) z := by
  intro x hx hu hv a b he
  have hv' : fderiv ℝ φ x v = 0 := by
    simpa only [map_sub, map_smul, hu, smul_zero, sub_zero] using hv
  refine h x hx hu hv' (a - b * c) b ?_
  rw [he, smul_sub, smul_smul, sub_smul]
  abel

lemma Cuts.shift_left (h : Cuts φ u v z) (a : ℝ) : Cuts φ u v (z - a • u) := by
  intro x hx hu hv c d he
  refine h x hx hu hv (c + a) d ?_
  rw [sub_eq_iff_eq_add.mp he, add_smul]
  abel

lemma Cuts.shift_right (h : Cuts φ u v z) (b : ℝ) : Cuts φ u v (z - b • v) := by
  intro x hx hu hv c d he
  refine h x hx hu hv c (d + b) ?_
  rw [sub_eq_iff_eq_add.mp he, add_smul]
  abel

variable [MeasurableSpace E] [BorelSpace E]

lemma ae_first_direction (hφ : ContDiff ℝ ∞ φ) (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hm : μH[(Module.finrank ℝ E : ℝ) - 1] (φ ⁻¹' {0}) ≠ ⊤) :
    ∀ᵐ u : Dir E ∂(volume : Measure E).toSphere, ∀ᵐ v ∂volume, ∀ᵐ z ∂volume, Cuts φ (u : E) v z := by
  refine ae_directions_of_ae (P := fun u => ∀ᵐ v ∂volume, ∀ᵐ z ∂volume, Cuts φ u v z)
    ?_ (ae_cuts_vectors hφ hr hm)
  intro u r hr h
  filter_upwards [h] with v hv
  filter_upwards [hv] with z hz using hz.unscale_left hr

lemma ae_second_direction (hu : ‖u‖ = 1)
    (h : ∀ᵐ v ∂volume, ∀ᵐ z ∂volume, Cuts φ u v z) :
    ∀ᵐ v : Dir (perp u) ∂(volume : Measure (perp u)).toSphere,
      ∀ᵐ z ∂volume, Cuts φ u ((v : perp u) : E) z := by
  refine ae_directions_of_ae (P := fun v : perp u => ∀ᵐ z ∂volume, Cuts φ u (v : E) z) ?_ ?_
  · intro v r hr hv
    filter_upwards [hv] with z hz
    exact Cuts.unscale_right (u := u) (v := (v : E)) (r := r) hz hr
  · apply ae_perp hu
    filter_upwards [h] with v hv
    filter_upwards [hv] with z hz
    rw [decompose hu]
    exact hz.shear _

lemma ae_basepoint (hu : ‖u‖ = 1) {v : perp u} (hv : ‖v‖ = 1)
    (h : ∀ᵐ z ∂volume, Cuts φ u (v : E) z) :
    ∀ᵐ y : perp v ∂volume, Cuts φ u (v : E) ((y : perp u) : E) := by
  refine ae_perp hv (P := fun y => Cuts φ u (v : E) ((y : perp u) : E)) ?_
  refine ae_perp hu (P := fun w => Cuts φ u (v : E) (π₀ v w : E)) ?_
  filter_upwards [h] with z hz
  have h' : Cuts φ u (v : E) (π₀ u z : E) := by
    rw [decompose hu]
    exact hz.shift_left _
  rw [decompose hv, Submodule.coe_sub, Submodule.coe_smul]
  exact h'.shift_right _

-- The two directions and the translate are taken in just the order used
-- by the iterated projection average of R2.H3.
theorem generic_sections (hφ : ContDiff ℝ ∞ φ)
    (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hm : μH[(Module.finrank ℝ E : ℝ) - 1] (φ ⁻¹' {0}) ≠ ⊤) :
    ∀ᵐ u : Dir E ∂(volume : Measure E).toSphere,
      ∀ᵐ v : Dir (perp (u : E)) ∂(volume : Measure (perp (u : E))).toSphere,
        ∀ᵐ y : perp (v : perp (u : E)) ∂volume,
          Cuts φ (u : E) ((v : perp (u : E)) : E) ((y : perp (u : E)) : E) := by
  filter_upwards [ae_first_direction hφ hr hm] with u hu
  filter_upwards [ae_second_direction (unit u.property) hu] with v hv
  exact ae_basepoint (unit u.property) (unit v.property) hv

end OrthogonalPlanes
end
end OMA.Mo221591.Slicing

-- A one-dimensional replacement for a turning-number argument. It works
-- even when vertical tangencies or changes of visible branch accumulate.
namespace OMA.Mo221591.Turning

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

noncomputable section

-- At a jump the left limit may be above F x and the right limit below.
-- The definition needs only the indicated one-sided semicontinuity.
def NoUpJump (F : ℝ → ℝ) : Prop :=
  ∀ x, (∀ c < F x, ∀ᶠ y in 𝓝[<] x, c < F y) ∧
       (∀ c > F x, ∀ᶠ y in 𝓝[>] x, F y < c)

lemma NoUpJump.sub_continuous {F A : ℝ → ℝ} (hF : NoUpJump F) (hA : Continuous A) :
    NoUpJump (fun x => F x - A x) := by
  intro x
  constructor
  · intro c hc
    obtain ⟨b, hb, hb'⟩ := exists_between (show c + A x < F x by linarith only [hc])
    have ha : ∀ᶠ y in 𝓝[<] x, A y < b - c :=
      (hA.continuousWithinAt (s := Iio x) (x := x)).eventually (gt_mem_nhds (by linarith only [hb]))
    filter_upwards [(hF x).1 b hb', ha] with y hy hy'
    linarith only [hy, hy']
  · intro c hc
    obtain ⟨b, hb, hb'⟩ := exists_between (show F x < c + A x by linarith only [hc])
    have ha : ∀ᶠ y in 𝓝[>] x, b - c < A y :=
      (hA.continuousWithinAt (s := Ioi x) (x := x)).eventually (lt_mem_nhds (by linarith only [hb']))
    filter_upwards [(hF x).2 b hb, ha] with y hy hy'
    linarith only [hy, hy']

lemma NoUpJump.intermediate {F : ℝ → ℝ} (hF : NoUpJump F) {a b : ℝ} (hab : a ≤ b) :
    Ioo (F a) (F b) ⊆ range F := by
  intro c hc
  let S := {t : ℝ | t ∈ Icc a b ∧ F t < c}
  have ha : a ∈ S := ⟨left_mem_Icc.mpr hab, hc.1⟩
  have hn : S.Nonempty := ⟨a, ha⟩
  have hb : b ∈ upperBounds S := fun _ ht => ht.1.2
  have hbd : BddAbove S := ⟨b, hb⟩
  let x := sSup S
  have hax : a ≤ x := le_csSup hbd ha
  have hxb : x ≤ b := csSup_le hn hb
  rcases lt_trichotomy (F x) c with h | h | h
  · have hlt : x < b := hxb.lt_of_ne fun e => h.not_ge (by rw [e]; exact hc.2.le)
    have hright := (hF x).2 c h
    have hnear : ∀ᶠ y in 𝓝[>] x, y < b :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)
    obtain ⟨y, hy, hyb, hxy⟩ := ((hright.and (hnear.and self_mem_nhdsWithin))).exists
    have hyS : y ∈ S := ⟨⟨hax.trans (le_of_lt hxy), hyb.le⟩, hy⟩
    exact False.elim ((not_lt_of_ge (le_csSup hbd hyS)) hxy)
  · exact ⟨x, h⟩
  · obtain ⟨ε, hε, he⟩ := Metric.mem_nhdsWithin_iff.mp ((hF x).1 c h)
    obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hn (sub_lt_self x hε)
    have hyx : y < x := (le_csSup hbd hy).lt_of_ne fun e => h.not_ge (by
      change y = x at e
      rw [← e]
      exact hy.2.le)
    have hd : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hyx)]
      linarith only [hxy]
    have hcy : c < F y := he ⟨hd, hyx⟩
    exact False.elim (hy.2.not_ge hcy.le)

lemma NoUpJump.antitone_of_null_range {F : ℝ → ℝ} (hF : NoUpJump F)
    (hz : volume (range F) = 0) : Antitone F := by
  intro a b hab
  by_contra! h
  have hm := measure_mono_null (hF.intermediate hab) hz
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr h)).ne' hm

lemma null_of_zero_derivative {G : ℝ → ℝ} {S : Set ℝ}
    (h : ∀ x ∈ S, HasDerivAt G 0 x) : volume (G '' S) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) ?_ ?_
  · intro x hx
    exact (hasFDerivAt_iff_hasDerivAt.mpr (h x hx) :
      HasFDerivAt G (0 : ℝ →L[ℝ] ℝ) x).hasFDerivWithinAt
  · intro x _
    change LinearMap.det (0 : ℝ →ₗ[ℝ] ℝ) = 0
    simp

lemma lipschitz_null {G : ℝ → ℝ} {C : ℝ≥0} (hG : LipschitzWith C G)
    {S : Set ℝ} (hS : volume S = 0) : volume (G '' S) = 0 := by
  have h := hG.hausdorffMeasure_image_le (zero_le_one : (0 : ℝ) ≤ 1) S
  rw [hausdorffMeasure_real, hS, mul_zero] at h
  exact nonpos_iff_eq_zero.mp h

lemma lipschitz_image_null_of_ae_zero_derivative {G : ℝ → ℝ} {S : Set ℝ} {C : ℝ≥0}
    (hG : LipschitzWith C G) (h : ∀ᵐ x, x ∈ S → HasDerivAt G 0 x) :
    volume (G '' S) = 0 := by
  let A := {x | HasDerivAt G 0 x}
  have hbad : volume (S \ A) = 0 := by
    rw [ae_iff] at h
    refine measure_mono_null ?_ h
    exact fun x hx he => hx.2 (he hx.1)
  have hsub : G '' S ⊆ G '' A ∪ G '' (S \ A) := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases ha : x ∈ A
    · exact Or.inl ⟨x, ha, rfl⟩
    · exact Or.inr ⟨x, ⟨hx, ha⟩, rfl⟩
  exact measure_mono_null hsub (measure_union_null
    (null_of_zero_derivative (fun _ hx => hx)) (lipschitz_null hG hbad))

def accum (f : ℝ → ℝ) (a x : ℝ) := ∫ t in a..x, f t

lemma accum_lipschitz {f : ℝ → ℝ} (hf : Integrable f) {C : ℝ≥0}
    (hb : ∀ t, ‖f t‖ ≤ C) (a : ℝ) : LipschitzWith C (accum f a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm_sub, Real.dist_eq, accum, accum,
    intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hb t)

lemma accum_null_on_zero {f : ℝ → ℝ} (hf : Integrable f) {C : ℝ≥0}
    (hb : ∀ t, ‖f t‖ ≤ C) (a b : ℝ) :
    volume ((fun x => b - accum f a x) '' {x | f x = 0}) = 0 := by
  have hG : LipschitzWith C (fun x => b - accum f a x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := (accum_lipschitz hf hb a).dist_le_mul y x
    rw [dist_comm y x, Real.dist_eq (accum f a y)] at h
    rw [Real.dist_eq, show b - accum f a x - (b - accum f a y) =
      accum f a y - accum f a x by ring]
    exact h
  refine lipschitz_image_null_of_ae_zero_derivative hG ?_
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hf.locallyIntegrable] with t ht
  intro hz
  change f t = 0 at hz
  simpa only [accum, hz, neg_zero] using (ht a).const_sub b

-- F has derivative f on its regular branches. At the other points only two
-- values of F are possible. No countability assumption is made on them.
lemma signed_rise {F f : ℝ → ℝ} {l r : ℝ} (hj : NoUpJump F)
    (hf : Integrable f) {C : ℝ≥0} (hb : ∀ t, ‖f t‖ ≤ C)
    (hreg : ∀ t, (HasDerivAt F (f t) t ∧ ContinuousAt f t) ∨
      ((F t = l ∨ F t = r) ∧ f t = 0)) {a b : ℝ} (hab : a ≤ b) :
    F b - F a ≤ ∫ t in a..b, f t := by
  let G := fun x => F x - accum f a x
  let A := {x | HasDerivAt G 0 x}
  have hA : volume (G '' A) = 0 := null_of_zero_derivative fun _ hx => hx
  have hsub : range G ⊆ G '' A ∪
      ((fun x => l - accum f a x) '' {x | f x = 0} ∪
       (fun x => r - accum f a x) '' {x | f x = 0}) := by
    rintro _ ⟨x, rfl⟩
    rcases hreg x with ⟨hF, hc⟩ | ⟨hl | hr, hz⟩
    · have hP : HasDerivAt (accum f a) (f x) x :=
        intervalIntegral.integral_hasDerivAt_right hf.intervalIntegrable
          hf.aestronglyMeasurable.stronglyMeasurableAtFilter hc
      have hG : HasDerivAt G 0 x := by
        simpa only [G, sub_self] using hF.fun_sub hP
      exact Or.inl ⟨x, hG, rfl⟩
    · exact Or.inr (Or.inl ⟨x, hz, by simp only [G, hl]⟩)
    · exact Or.inr (Or.inr ⟨x, hz, by simp only [G, hr]⟩)
  have hnull : volume (range G) = 0 := measure_mono_null hsub (measure_union_null hA
    (measure_union_null (accum_null_on_zero hf hb a l) (accum_null_on_zero hf hb a r)))
  have hj' : NoUpJump G := hj.sub_continuous (accum_lipschitz hf hb a).continuous
  have h := hj'.antitone_of_null_range hnull hab
  simp only [G, accum, intervalIntegral.integral_same, sub_zero] at h
  linarith only [h]

lemma signed_rise_global {F f : ℝ → ℝ} {l r : ℝ} (hj : NoUpJump F)
    (hf : Integrable f) {C : ℝ≥0} (hb : ∀ t, ‖f t‖ ≤ C)
    (hreg : ∀ t, (HasDerivAt F (f t) t ∧ ContinuousAt f t) ∨
      ((F t = l ∨ F t = r) ∧ f t = 0)) {a b : ℝ} (hab : a ≤ b)
    (ha : F a = l) (hb' : F b = r) (hs : Function.support f ⊆ Ioc a b) :
    r - l ≤ ∫ t, f t := by
  have h := signed_rise hj hf hb hreg hab
  rwa [ha, hb', intervalIntegral.integral_eq_integral_of_support_subset hs] at h

end
end OMA.Mo221591.Turning

namespace OMA.Mo221591.Envelope

open MeasureTheory Filter Topology Set Turning
open scoped ContDiff NNReal ENNReal

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev K (u : E) : Submodule ℝ E := screen u
abbrev pr (u : E) := proj u

variable {φ : E → ℝ} {u : E} {y : K u}

def extent (φ : E → ℝ) (u : E) := pr u '' {x | φ x ≤ 0}

def heights (φ : E → ℝ) (u : E) (y : K u) :=
  (fun x => inner ℝ u x) '' ({x | φ x ≤ 0} ∩ pr u ⁻¹' {y})

def height (φ : E → ℝ) (u : E) (y : K u) := sSup (heights φ u y)

def topPoint (φ : E → ℝ) (u : E) (y : K u) : E := (y : E) + height φ u y • u

def regular (φ : E → ℝ) (u : E) : Set (K u) :=
  {y ∈ extent φ u | 0 < fderiv ℝ φ (topPoint φ u y) u}

lemma pr_val (hu : ‖u‖ = 1) (z : E) : (pr u z : E) = z - inner ℝ u z • u :=
  proj_val hu z

lemma pr_add (y : K u) (a : ℝ) : pr u ((y : E) + a • u) = y := by
  have h0 : pr u u = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero (𝕜 := ℝ) u
  rw [map_add, map_smul, h0, smul_zero, add_zero]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y

lemma height_add (hu : ‖u‖ = 1) (y : K u) (a : ℝ) :
    inner ℝ u ((y : E) + a • u) = a := by
  have h : inner ℝ u (y : E) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h, hu]
  ring

lemma compact_extent (hk : IsCompact {x | φ x ≤ 0}) (u : E) :
    IsCompact (extent φ u) := hk.image (pr u).continuous

lemma compact_heights (hk : IsCompact {x | φ x ≤ 0}) (y : K u) :
    IsCompact (heights φ u y) :=
  (hk.inter_right (isClosed_singleton.preimage (pr u).continuous)).image
    (continuous_const.inner continuous_id)

lemma heights_nonempty (hy : y ∈ extent φ u) : (heights φ u y).Nonempty := by
  obtain ⟨x, hx, hxy⟩ := hy
  exact ⟨_, x, ⟨hx, hxy⟩, rfl⟩

lemma heights_iff (hu : ‖u‖ = 1) {s : ℝ} :
    s ∈ heights φ u y ↔ φ ((y : E) + s • u) ≤ 0 := by
  constructor
  · rintro ⟨x, ⟨hx, hxy⟩, rfl⟩
    change pr u x = y at hxy
    rw [← hxy, pr_val hu, sub_add_cancel]
    exact hx
  · intro hs
    exact ⟨_, ⟨hs, pr_add y s⟩, height_add hu y s⟩

lemma height_max (hu : ‖u‖ = 1) (hk : IsCompact {x | φ x ≤ 0}) {s : ℝ}
    (hs : φ ((y : E) + s • u) ≤ 0) : s ≤ height φ u y :=
  le_csSup (compact_heights hk y).bddAbove ((heights_iff hu).mpr hs)

lemma topPoint_le (hu : ‖u‖ = 1) (hk : IsCompact {x | φ x ≤ 0}) (hy : y ∈ extent φ u) :
    φ (topPoint φ u y) ≤ 0 :=
  (heights_iff hu).mp ((compact_heights hk y).sSup_mem (heights_nonempty hy))

lemma above_top (hu : ‖u‖ = 1) (hk : IsCompact {x | φ x ≤ 0}) (y : K u)
    {s : ℝ} (hs : 0 < s) : 0 < φ (topPoint φ u y + s • u) := by
  rw [topPoint, add_assoc, ← add_smul]
  exact lt_of_not_ge fun h => (lt_add_of_pos_right _ hs).not_ge (height_max hu hk h)

lemma topPoint_zero (hu : ‖u‖ = 1) (hc : Continuous φ) (hk : IsCompact {x | φ x ≤ 0})
    (hy : y ∈ extent φ u) : φ (topPoint φ u y) = 0 := by
  refine le_antisymm (topPoint_le hu hk hy) ?_
  have ht : Continuous (fun t : ℝ => φ (topPoint φ u y + t • u)) := by fun_prop
  have h : 0 ≤ φ (topPoint φ u y + (0 : ℝ) • u) := by
    apply ge_of_tendsto (ht.continuousWithinAt (s := Ioi 0) (x := 0))
    filter_upwards [self_mem_nhdsWithin] with t ht using (above_top hu hk y ht).le
  simpa using h

lemma vertical_nonneg (hu : ‖u‖ = 1) (hφ : ContDiff ℝ ∞ φ) (hk : IsCompact {x | φ x ≤ 0})
    (hy : y ∈ extent φ u) : 0 ≤ fderiv ℝ φ (topPoint φ u y) u :=
  freeRay_derivative hφ (topPoint_zero hu hφ.continuous hk hy)
    (fun _ ht => (above_top hu hk y ht).le)

lemma height_upper (hu : ‖u‖ = 1) (hk : IsCompact {x | φ x ≤ 0})
    {b : ℝ} (hb : height φ u y < b) :
    ∀ᶠ z in 𝓝 y, z ∈ extent φ u → height φ u z < b := by
  let T := {x | φ x ≤ 0} ∩ {x | b ≤ inner ℝ u x}
  have hT : IsCompact T :=
    hk.inter_right (isClosed_le continuous_const (continuous_const.inner continuous_id))
  have hy : y ∉ pr u '' T := by
    rintro ⟨x, ⟨hx, hx'⟩, he⟩
    have hm : inner ℝ u x ∈ heights φ u y := ⟨x, ⟨hx, he⟩, rfl⟩
    exact hb.not_ge (le_trans hx' (le_csSup (compact_heights hk y).bddAbove hm))
  filter_upwards [(hT.image (pr u).continuous).isClosed.isOpen_compl.mem_nhds hy] with z hz hze
  by_contra! hb'
  apply hz
  refine ⟨topPoint φ u z, ⟨topPoint_le hu hk hze, ?_⟩, pr_add z _⟩
  change b ≤ inner ℝ u ((z : E) + height φ u z • u)
  rwa [height_add hu]

-- Lower witnesses need only exist along the selected filter. This gives
-- continuity even from the occupied side of a vertical tangency.
lemma topPoint_limit {ι : Type} {l : Filter ι} {Y : ι → K u}
    (hu : ‖u‖ = 1) (hk : IsCompact {x | φ x ≤ 0}) (hY : Tendsto Y l (𝓝 y))
    (hw : ∀ b < height φ u y, ∀ᶠ t in l, ∃ s > b, φ ((Y t : E) + s • u) ≤ 0) :
    (∀ᶠ t in l, Y t ∈ extent φ u) ∧
      Tendsto (fun t => topPoint φ u (Y t)) l (𝓝 (topPoint φ u y)) := by
  have he : ∀ᶠ t in l, Y t ∈ extent φ u := by
    filter_upwards [hw _ (sub_lt_self _ zero_lt_one)] with t ht
    obtain ⟨s, _, hs⟩ := ht
    exact ⟨_, hs, pr_add (Y t) s⟩
  have hh : Tendsto (fun t => height φ u (Y t)) l (𝓝 (height φ u y)) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro b hb
      filter_upwards [hw b hb] with t ht
      obtain ⟨s, hbs, hs⟩ := ht
      exact hbs.trans_le (height_max hu hk hs)
    · intro b hb
      filter_upwards [hY.eventually (height_upper hu hk hb), he] with t ht he' using ht he'
  exact ⟨he, (continuous_subtype_val.continuousAt.tendsto.comp hY).add
    (hh.smul tendsto_const_nhds)⟩

lemma negative_left {p : ℝ → ℝ} {a d : ℝ} (hp : HasDerivAt p d a)
    (ha : p a = 0) (hd : 0 < d) : ∀ᶠ t in 𝓝[<] a, p t < 0 := by
  have he := (hasDerivAt_iff_tendsto_slope_left_right.mp hp).1.eventually (lt_mem_nhds hd)
  filter_upwards [he, self_mem_nhdsWithin] with t ht hta
  change 0 < slope p a t at ht
  change t < a at hta
  rw [slope_def_field, ha, sub_zero] at ht
  exact ((div_pos_iff.mp ht).resolve_left fun h => (sub_neg.mpr hta).not_ge h.2.le).1

lemma negative_right {p : ℝ → ℝ} {a d : ℝ} (hp : HasDerivAt p d a)
    (ha : p a = 0) (hd : d < 0) : ∀ᶠ t in 𝓝[>] a, p t < 0 := by
  have he := (hasDerivAt_iff_tendsto_slope_left_right.mp hp).2.eventually (gt_mem_nhds hd)
  filter_upwards [he, self_mem_nhdsWithin] with t ht hta
  change slope p a t < 0 at ht
  change a < t at hta
  rw [slope_def_field, ha, sub_zero] at ht
  exact ((div_neg_iff.mp ht).resolve_left fun h => (sub_pos.mpr hta).not_ge h.2.le).1

lemma filled_below (hu : ‖u‖ = 1) (hφ : ContDiff ℝ ∞ φ) (hk : IsCompact {x | φ x ≤ 0})
    (hy : y ∈ regular φ u) {b : ℝ} (hb : b < height φ u y) :
    ∃ s > b, φ ((y : E) + s • u) < 0 := by
  let q := fun t : ℝ => (y : E) + t • u
  have hq : HasDerivAt q u (height φ u y) := by
    simpa [q] using ((hasDerivAt_id' (height φ u y)).smul_const u).const_add (y : E)
  have hd := ((contDiff_infty_iff_fderiv.mp hφ).1 (topPoint φ u y)).hasFDerivAt.comp_hasDerivAt
    (height φ u y) hq
  have he := negative_left hd (topPoint_zero hu hφ.continuous hk hy.1) hy.2
  have hne : ∀ᶠ s in 𝓝[<] (height φ u y), b < s :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hb)
  exact (hne.and he).exists

lemma regular_subset (hu : ‖u‖ = 1) (hφ : ContDiff ℝ ∞ φ) (hk : IsCompact {x | φ x ≤ 0}) :
    regular φ u ⊆ pr u '' {x | φ x < 0} := by
  intro y hy
  obtain ⟨s, _, hs⟩ := filled_below hu hφ hk hy (sub_lt_self _ zero_lt_one)
  exact ⟨_, hs, pr_add y s⟩

lemma regular_limit (hu : ‖u‖ = 1) (hφ : ContDiff ℝ ∞ φ) (hk : IsCompact {x | φ x ≤ 0})
    (hy : y ∈ regular φ u) :
    (∀ᶠ z in 𝓝 y, z ∈ extent φ u) ∧ ContinuousAt (topPoint φ u) y := by
  refine topPoint_limit (Y := id) hu hk tendsto_id ?_
  intro b hb
  obtain ⟨s, hbs, hs⟩ := filled_below hu hφ hk hy hb
  have hc : Continuous (fun z : K u => φ ((z : E) + s • u)) :=
    hφ.continuous.comp (continuous_subtype_val.add continuous_const)
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hs)] with z hz using ⟨s, hbs, le_of_lt hz⟩

lemma regular_open (hu : ‖u‖ = 1) (hφ : ContDiff ℝ ∞ φ) (hk : IsCompact {x | φ x ≤ 0}) :
    IsOpen (regular φ u) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨he, hc⟩ := regular_limit hu hφ hk hy
  have hd : ContinuousAt (fun z => fderiv ℝ φ (topPoint φ u z) u) y :=
    ((contDiff_infty_iff_fderiv.mp hφ).2.continuous.continuousAt.comp hc).clm_apply
      continuousAt_const
  exact he.and (hd.eventually (lt_mem_nhds hy.2))

-- The derivative of x ↦ (pr u x, φ x) has this left inverse.
def undo (u : E) (L : E →L[ℝ] ℝ) : K u × ℝ →ₗ[ℝ] E where
  toFun w := (w.1 : E) + ((w.2 - L w.1) / L u) • u
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
    rw [show (x.2 + y.2 - (L x.1 + L y.1)) / L u =
      (x.2 - L x.1) / L u + (y.2 - L y.1) / L u by ring, add_smul]
    abel
  map_smul' a x := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
      map_smul, smul_eq_mul, smul_add, smul_smul]
    rw [show (a * x.2 - a * L x.1) / L u = a * ((x.2 - L x.1) / L u) by ring]

lemma undo_left (hu : ‖u‖ = 1) {L : E →L[ℝ] ℝ} (hL : L u ≠ 0) :
    Function.LeftInverse (undo u L).toContinuousLinearMap ((pr u).prod L) := by
  intro x
  change (pr u x : E) + ((L x - L (pr u x)) / L u) • u = x
  rw [pr_val hu, map_sub, map_smul, smul_eq_mul, sub_sub_cancel, mul_div_cancel_right₀ _ hL,
    sub_add_cancel]

def lift (u : E) (L : E →L[ℝ] ℝ) (v : K u) : E := (v : E) - (L v / L u) • u

lemma topPoint_deriv (hu : ‖u‖ = 1) (hφ : ContDiff ℝ ∞ φ) (hk : IsCompact {x | φ x ≤ 0})
    {Y : ℝ → K u} {v : K u} {t : ℝ} (hY : HasDerivAt Y v t)
    (hy : Y t ∈ regular φ u) :
    HasDerivAt (fun s => topPoint φ u (Y s)) (lift u (fderiv ℝ φ (topPoint φ u (Y t))) v) t := by
  let L := fderiv ℝ φ (topPoint φ u (Y t))
  have hL : L u ≠ 0 := hy.2.ne'
  have hc := (regular_limit hu hφ hk hy).2
  have hd := ((pr u).hasFDerivAt (x := topPoint φ u (Y t))).prodMk
    ((contDiff_infty_iff_fderiv.mp hφ).1 (topPoint φ u (Y t))).hasFDerivAt
  have hcomp : (fun x => (pr u x, φ x)) ∘ topPoint φ u =ᶠ[𝓝 (Y t)] fun y => (y, 0) := by
    filter_upwards [(regular_limit hu hφ hk hy).1] with z hz
    exact Prod.ext (pr_add z _) (topPoint_zero hu hφ.continuous hk hz)
  have hD := HasFDerivAt.of_comp_of_leftInverse hc hd
    ((hasFDerivAt_id (𝕜 := ℝ) (Y t)).prodMk (hasFDerivAt_const (0 : ℝ) (Y t)))
    hcomp (undo_left hu hL)
  have H := hD.comp_hasDerivAt t hY
  change HasDerivAt (fun s => topPoint φ u (Y s)) ((v : E) + ((0 - L v) / L u) • u) t at H
  rw [zero_sub, neg_div, neg_smul, ← sub_eq_add_neg] at H
  exact H

def line (z v : K u) (t : ℝ) := z + t • v

lemma line_deriv (z v : K u) (t : ℝ) : HasDerivAt (line z v) v t := by
  unfold line
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add z

lemma line_continuous (z v : K u) : Continuous (line z v) :=
  continuous_iff_continuousAt.mpr fun t => (line_deriv z v t).continuousAt

lemma section_deriv (hφ : ContDiff ℝ ∞ φ) (z v : K u) (t : ℝ) :
    HasDerivAt (fun s => φ ((line z v s : E) + height φ u (line z v t) • u))
      (fderiv ℝ φ (topPoint φ u (line z v t)) v) t := by
  have hl : HasDerivAt (fun s => (line z v s : E)) (v : E) t := by
    simpa only [line, Submodule.coe_add, Submodule.coe_smul_of_tower, one_smul]
      using ((hasDerivAt_id' t).smul_const (v : E)).const_add (z : E)
  exact ((contDiff_infty_iff_fderiv.mp hφ).1 (topPoint φ u (line z v t))).hasFDerivAt.comp_hasDerivAt
    t (hl.add_const (height φ u (line z v t) • u))

-- Dimension d is two less than the ambient dimension. The weights also
-- give the cross-sectional volumes of a ball of dimension d + 1.
def weight (d : ℕ) (s : ℝ) := Real.sqrt (1 - s ^ 2) ^ d
def primitive (d : ℕ) (s : ℝ) := ∫ r in (-1 : ℝ)..s, weight d r
def total (d : ℕ) := primitive d 1

lemma weight_continuous (d : ℕ) : Continuous (weight d) := by
  unfold weight
  fun_prop

lemma weight_nonneg (d : ℕ) (s : ℝ) : 0 ≤ weight d s := pow_nonneg (Real.sqrt_nonneg _) _

lemma primitive_neg_one (d : ℕ) : primitive d (-1) = 0 :=
  intervalIntegral.integral_same

lemma primitive_deriv (d : ℕ) (s : ℝ) :
    HasDerivAt (primitive d) (weight d s) s :=
  intervalIntegral.integral_hasDerivAt_right ((weight_continuous d).intervalIntegrable _ _)
    (weight_continuous d).aestronglyMeasurable.stronglyMeasurableAtFilter
    (weight_continuous d).continuousAt

lemma primitive_mono (d : ℕ) : Monotone (primitive d) := by
  intro a b hab
  rw [← sub_nonneg, primitive, primitive, intervalIntegral.integral_interval_sub_left
    ((weight_continuous d).intervalIntegrable _ _) ((weight_continuous d).intervalIntegrable _ _)]
  exact intervalIntegral.integral_nonneg hab fun t _ => weight_nonneg d t

lemma total_nonneg (d : ℕ) : 0 ≤ total d := by
  rw [← primitive_neg_one d, total]
  exact primitive_mono d (by norm_num)

def radius (a b : ℝ) := Real.sqrt (a ^ 2 + b ^ 2)
def arc (d : ℕ) (a b : ℝ) := primitive d (b / radius a b)

lemma radius_sq (a b : ℝ) : radius a b ^ 2 = a ^ 2 + b ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma radius_pos {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : 0 < radius a b := by
  apply Real.sqrt_pos.mpr
  rcases h with ha | hb
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)

lemma arc_mem (d : ℕ) (a b : ℝ) : arc d a b ∈ Icc 0 (total d) := by
  have hh : |b / radius a b| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (show 0 ≤ radius a b from Real.sqrt_nonneg _)]
    rcases (Real.sqrt_nonneg (a ^ 2 + b ^ 2)).eq_or_lt with h | h
    · change 0 = radius a b at h
      simp [← h]
    · change 0 < radius a b at h
      rw [div_le_iff₀ h, one_mul]
      exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _))
  have hb := abs_le.mp hh
  exact ⟨(primitive_neg_one d).symm.le.trans (primitive_mono d hb.1), primitive_mono d hb.2⟩

lemma arc_zero_pos (d : ℕ) {b : ℝ} (hb : 0 < b) : arc d 0 b = total d := by
  rw [arc, radius, zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs,
    abs_of_pos hb, div_self hb.ne'] <;> rfl

lemma arc_zero_neg (d : ℕ) {b : ℝ} (hb : b < 0) : arc d 0 b = 0 := by
  rw [arc, radius, zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs,
    abs_of_neg hb, div_neg, div_self hb.ne, primitive_neg_one]

lemma arc_continuousAt (d : ℕ) {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => arc d p.1 p.2) (a, b) := by
  have hq : Continuous (fun p : ℝ × ℝ => radius p.1 p.2) := by unfold radius; fun_prop
  exact (primitive_deriv d _).continuousAt.comp
    (continuous_snd.continuousAt.div hq.continuousAt (radius_pos h).ne')

lemma weight_div (d : ℕ) {a b : ℝ} (ha : 0 < a) :
    weight d (b / radius a b) = (a / radius a b) ^ d := by
  have hq := radius_pos (b := b) (Or.inl ha.ne')
  have he : 1 - (b / radius a b) ^ 2 = (a / radius a b) ^ 2 := by
    rw [sub_eq_iff_eq_add, div_pow, div_pow, ← add_div, ← radius_sq,
      div_self (pow_ne_zero _ hq.ne')]
  rw [weight, he, Real.sqrt_sq (div_pos ha hq).le]

lemma arc_deriv (d : ℕ) {A B : ℝ → ℝ} {a' b' t : ℝ} (hA : HasDerivAt A a' t)
    (hB : HasDerivAt B b' t) (ha : 0 < A t) :
    HasDerivAt (fun s => arc d (A s) (B s))
      ((A t / radius (A t) (B t)) ^ d *
        (A t * (A t * b' - B t * a') / radius (A t) (B t) ^ 3)) t := by
  let q := radius (A t) (B t)
  have hq : 0 < q := radius_pos (Or.inl ha.ne')
  have hs : 0 < A t ^ 2 + B t ^ 2 := add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
  have hR : HasDerivAt (fun s => radius (A s) (B s))
      ((2 * A t * a' + 2 * B t * b') / (2 * q)) t := by
    simpa [radius, q] using (((hA.fun_pow 2).fun_add (hB.fun_pow 2)).sqrt hs.ne')
  have hN : HasDerivAt (fun s => B s / radius (A s) (B s))
      (A t * (A t * b' - B t * a') / q ^ 3) t := by
    have he : (b' * q - B t * ((2 * A t * a' + 2 * B t * b') / (2 * q))) / q ^ 2 =
        A t * (A t * b' - B t * a') / q ^ 3 := by
      have hqs : q ^ 2 = A t ^ 2 + B t ^ 2 := radius_sq _ _
      calc
        _ = (2 * b' * q ^ 2 - B t * (2 * A t * a' + 2 * B t * b')) / (2 * q ^ 3) := by
          field_simp <;> ring
        _ = _ := by rw [hqs]; field_simp <;> ring
    rw [← he]
    exact hB.fun_div hR hq.ne'
  have h := (primitive_deriv d _).comp t hN
  rw [weight_div d ha] at h
  exact h

def phase (d : ℕ) (φ : E → ℝ) (u v x : E) : ℝ :=
  arc d (fderiv ℝ φ x u) (fderiv ℝ φ x v)

def planar (d : ℕ) (φ : E → ℝ) (u v x : E) : ℝ :=
  let a := fderiv ℝ φ x u
  let b := fderiv ℝ φ x v
  let q := radius a b
  let w := a • v - b • u
  (a / q) ^ d * (fderiv ℝ (fderiv ℝ φ) x w w / q ^ 3)

lemma phase_continuousAt (d : ℕ) (hφ : ContDiff ℝ ∞ φ) {x u v : E}
    (h : fderiv ℝ φ x u ≠ 0 ∨ fderiv ℝ φ x v ≠ 0) :
    ContinuousAt (phase d φ u v) x := by
  have hd : Continuous (fderiv ℝ φ) := (contDiff_infty_iff_fderiv.mp hφ).2.continuous
  exact (arc_continuousAt d h).comp_of_eq
    ((hd.clm_apply (continuous_const (y := u))).prodMk
      (hd.clm_apply (continuous_const (y := v)))).continuousAt rfl

lemma planar_continuousAt (d : ℕ) (hφ : ContDiff ℝ ∞ φ) {x u v : E}
    (h : fderiv ℝ φ x u ≠ 0 ∨ fderiv ℝ φ x v ≠ 0) :
    ContinuousAt (planar d φ u v) x := by
  have hd := (contDiff_infty_iff_fderiv.mp hφ).2
  have hD := hd.continuous
  have hH := (contDiff_infty_iff_fderiv.mp hd).2.continuous
  have ha := hD.clm_apply (continuous_const (y := u))
  have hb := hD.clm_apply (continuous_const (y := v))
  have hq : Continuous (fun z => radius (fderiv ℝ φ z u) (fderiv ℝ φ z v)) :=
    ((ha.pow 2).add (hb.pow 2)).sqrt
  have hw := (ha.smul (continuous_const (y := v))).sub (hb.smul (continuous_const (y := u)))
  have hq' := (radius_pos h).ne'
  exact ((ha.continuousAt.div hq.continuousAt hq').pow d).mul
    (((hH.clm_apply hw).clm_apply hw).continuousAt.div (hq.pow 3).continuousAt
      (pow_ne_zero _ hq'))

lemma twice_lift (H : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] ℝ) (v : K u) (ha : L u ≠ 0) :
    H (L u • (v : E) - L v • u) (L u • (v : E) - L v • u) =
      L u * (L u * H (lift u L v) v - L v * H (lift u L v) u) := by
  have he : L u • (v : E) - L v • u = L u • lift u L v := by
    rw [lift, smul_sub, smul_smul, mul_div_cancel₀ _ ha]
  rw [he, map_smul H, ContinuousLinearMap.smul_apply, smul_eq_mul, ← he, map_sub, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul]

lemma phase_deriv (d : ℕ) (hφ : ContDiff ℝ ∞ φ) {X : ℝ → E} {t : ℝ} {v : K u}
    (hX : HasDerivAt X (lift u (fderiv ℝ φ (X t)) v) t)
    (ha : 0 < fderiv ℝ φ (X t) u) :
    HasDerivAt (fun s => phase d φ u v (X s)) (planar d φ u v (X t)) t := by
  let L := fderiv ℝ φ (X t)
  let H := fderiv ℝ (fderiv ℝ φ) (X t)
  have hD := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hφ).2).1
  have hdiff := (hD (X t)).hasFDerivAt.comp_hasDerivAt t hX
  have hv (w : E) : HasDerivAt (fun s => fderiv ℝ φ (X s) w) (H (lift u L v) w) t := by
    simpa only [Function.comp_apply, map_zero, add_zero] using
      hdiff.clm_apply (hasDerivAt_const t w)
  have h := arc_deriv d (hv u) (hv v) ha
  unfold planar
  dsimp only
  rw [twice_lift _ _ v ha.ne']
  exact h

-- The switch c is taken in a nonempty fiber. Thus the extension over
-- every open gap is locally constant, even in sections with many islands.
open Classical in
def track (d : ℕ) (φ : E → ℝ) (u : E) (z v : K u) (c t : ℝ) : ℝ :=
  if line z v t ∈ extent φ u then phase d φ u v (topPoint φ u (line z v t))
  else if t < c then 0 else total d

def density (d : ℕ) (φ : E → ℝ) (u : E) (v : K u) : K u → ℝ :=
  (regular φ u).indicator fun y => planar d φ u v (topPoint φ u y)

def transverse (φ : E → ℝ) (u : E) (z v : K u) : Prop :=
  ∀ x : E, φ x = 0 → pr u x ∈ range (line z v) →
    fderiv ℝ φ x u ≠ 0 ∨ fderiv ℝ φ x v ≠ 0

variable {z v : K u} {c t : ℝ}

lemma track_extent (d : ℕ) (c : ℝ) (ht : line z v t ∈ extent φ u) :
    track d φ u z v c t = phase d φ u v (topPoint φ u (line z v t)) := by
  rw [track, if_pos ht]

lemma track_mem (d : ℕ) (φ : E → ℝ) (u : E) (z v : K u) (c t : ℝ) :
    track d φ u z v c t ∈ Icc 0 (total d) := by
  unfold track
  split
  · exact arc_mem d _ _
  · split
    · exact left_mem_Icc.mpr (total_nonneg d)
    · exact right_mem_Icc.mpr (total_nonneg d)

lemma transverse_top (hu : ‖u‖ = 1) (hφ : ContDiff ℝ ∞ φ) (hk : IsCompact {x | φ x ≤ 0})
    (htr : transverse φ u z v) (ht : line z v t ∈ extent φ u) :
    fderiv ℝ φ (topPoint φ u (line z v t)) u ≠ 0 ∨
      fderiv ℝ φ (topPoint φ u (line z v t)) v ≠ 0 :=
  htr _ (topPoint_zero hu hφ.continuous hk ht) ⟨t, (pr_add _ _).symm⟩

lemma track_regular_deriv (d : ℕ) (hu : ‖u‖ = 1) (hφ : ContDiff ℝ ∞ φ)
    (hk : IsCompact {x | φ x ≤ 0}) (c : ℝ) (ht : line z v t ∈ regular φ u) :
    HasDerivAt (track d φ u z v c) (density d φ u v (line z v t)) t := by
  rw [density, indicator_of_mem ht]
  have hX := topPoint_deriv hu hφ hk (line_deriv z v t) ht
  have h := phase_deriv d hφ hX ht.2
  apply h.congr_of_eventuallyEq
  filter_upwards [(line_continuous z v).continuousAt.eventually
    ((regular_limit hu hφ hk ht).1)] with s hs using track_extent _ _ hs

lemma density_continuousAt (d : ℕ) (hu : ‖u‖ = 1) (hφ : ContDiff ℝ ∞ φ)
    (hk : IsCompact {x | φ x ≤ 0}) (v : K u) (hy : y ∈ regular φ u) :
    ContinuousAt (density d φ u v) y := by
  have h := (planar_continuousAt d hφ (v := (v : E)) (Or.inl hy.2.ne')).comp
    (regular_limit hu hφ hk hy).2
  apply h.congr_of_eventuallyEq
  filter_upwards [(regular_open hu hφ hk).mem_nhds hy] with z hz
  exact indicator_of_mem hz _

lemma track_regular_or_end (d : ℕ) (hu : ‖u‖ = 1) (hφ : ContDiff ℝ ∞ φ)
    (hk : IsCompact {x | φ x ≤ 0}) (htr : transverse φ u z v) (c t : ℝ) :
    (HasDerivAt (track d φ u z v c) (density d φ u v (line z v t)) t ∧
      ContinuousAt (fun s => density d φ u v (line z v s)) t) ∨
    ((track d φ u z v c t = 0 ∨ track d φ u z v c t = total d) ∧
      density d φ u v (line z v t) = 0) := by
  by_cases ht : line z v t ∈ regular φ u
  · exact Or.inl ⟨track_regular_deriv d hu hφ hk c ht,
      (density_continuousAt d hu hφ hk v ht).comp (line_continuous z v).continuousAt⟩
  refine Or.inr ⟨?_, indicator_of_notMem ht _⟩
  by_cases he : line z v t ∈ extent φ u
  · have ha : fderiv ℝ φ (topPoint φ u (line z v t)) u = 0 :=
      ((vertical_nonneg hu hφ hk he).eq_or_lt.resolve_right fun h => ht ⟨he, h⟩).symm
    have hb := (transverse_top hu hφ hk htr he).resolve_left (not_not.mpr ha)
    rw [track_extent _ _ he, phase, ha]
    exact hb.lt_or_gt.imp (arc_zero_neg d) (arc_zero_pos d)
  · rw [track, if_neg he]
    split <;> simp

lemma track_one_side (d : ℕ) (hu : ‖u‖ = 1) (hφ : ContDiff ℝ ∞ φ)
    (hk : IsCompact {x | φ x ≤ 0}) (htr : transverse φ u z v) (c : ℝ)
    (ht : line z v t ∈ extent φ u) {l : Filter ℝ} (hl : l ≤ 𝓝 t)
    (hfill : ∀ᶠ s in l, φ ((line z v s : E) + height φ u (line z v t) • u) < 0) :
    Tendsto (track d φ u z v c) l (𝓝 (track d φ u z v c t)) := by
  have hY := (line_continuous z v).continuousAt.tendsto.mono_left hl
  have hw : ∀ b < height φ u (line z v t), ∀ᶠ s in l, ∃ a > b,
      φ ((line z v s : E) + a • u) ≤ 0 := by
    intro b hb
    filter_upwards [hfill] with s hs using ⟨_, hb, hs.le⟩
  obtain ⟨he, hx⟩ := topPoint_limit hu hk hY hw
  have hd := phase_continuousAt d hφ (transverse_top hu hφ hk htr ht)
  rw [track_extent _ _ ht]
  exact (hd.tendsto.comp hx).congr' (he.mono fun _ h => (track_extent _ _ h).symm)

lemma track_gap (d : ℕ) (hk : IsCompact {x | φ x ≤ 0}) (hc : line z v c ∈ extent φ u)
    (ht : line z v t ∉ extent φ u) : ContinuousAt (track d φ u z v c) t := by
  have he : ∀ᶠ s in 𝓝 t, line z v s ∉ extent φ u :=
    (line_continuous z v).continuousAt.eventually
      ((compact_extent hk u).isClosed.isOpen_compl.mem_nhds ht)
  rcases lt_or_gt_of_ne (show t ≠ c by rintro rfl; contradiction) with h | h
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he, gt_mem_nhds h] with s hs hs'
    rw [track, if_neg hs, if_pos hs']
  · apply (continuousAt_const (y := total d)).congr_of_eventuallyEq
    filter_upwards [he, lt_mem_nhds h] with s hs hs'
    rw [track, if_neg hs, if_neg (not_lt.mpr (le_of_lt hs'))]

lemma track_noUpJump (d : ℕ) (hu : ‖u‖ = 1) (hφ : ContDiff ℝ ∞ φ)
    (hk : IsCompact {x | φ x ≤ 0}) (htr : transverse φ u z v) (hc : line z v c ∈ extent φ u) :
    NoUpJump (track d φ u z v c) := by
  intro t
  let F := track d φ u z v c
  have hs (h : ContinuousAt F t) :
      (∀ b < F t, ∀ᶠ s in 𝓝[<] t, b < F s) ∧ (∀ b > F t, ∀ᶠ s in 𝓝[>] t, F s < b) :=
    ⟨fun _ hb => h.continuousWithinAt.eventually (lt_mem_nhds hb),
     fun _ hb => h.continuousWithinAt.eventually (gt_mem_nhds hb)⟩
  by_cases he : line z v t ∈ extent φ u
  · by_cases ht : line z v t ∈ regular φ u
    · exact hs (track_regular_deriv d hu hφ hk c ht).continuousAt
    have ha : fderiv ℝ φ (topPoint φ u (line z v t)) u = 0 :=
      ((vertical_nonneg hu hφ hk he).eq_or_lt.resolve_right fun h => ht ⟨he, h⟩).symm
    have hb := (transverse_top hu hφ hk htr he).resolve_left (not_not.mpr ha)
    have hz := topPoint_zero hu hφ.continuous hk he
    rcases hb.lt_or_gt with hn | hp
    · have h0 : track d φ u z v c t = 0 := by
        rw [track_extent _ _ he, phase, ha, arc_zero_neg _ hn]
      have hh := negative_right (section_deriv hφ z v t) hz hn
      have hr := track_one_side d hu hφ hk htr c he nhdsWithin_le_nhds hh
      refine ⟨?_, fun _ h => hr.eventually (gt_mem_nhds h)⟩
      intro b h
      rw [h0] at h
      exact Eventually.of_forall fun s => h.trans_le (track_mem d φ u z v c s).1
    · have h1 : track d φ u z v c t = total d := by
        rw [track_extent _ _ he, phase, ha, arc_zero_pos _ hp]
      have hh := negative_left (section_deriv hφ z v t) hz hp
      have hl := track_one_side d hu hφ hk htr c he nhdsWithin_le_nhds hh
      refine ⟨fun _ h => hl.eventually (lt_mem_nhds h), ?_⟩
      intro b h
      rw [h1] at h
      exact Eventually.of_forall fun s => lt_of_le_of_lt (track_mem d φ u z v c s).2 h
  · exact hs (track_gap d hk hc he)

lemma line_isometry (z : K u) (hv : ‖v‖ = 1) : Isometry (line z v) := by
  refine isometry_iff_dist_eq.mpr fun a b => ?_
  rw [line, line, dist_add_left, dist_eq_norm_sub, ← sub_smul, norm_smul, hv, mul_one,
    dist_eq_norm_sub]

lemma transverse_bound (d : ℕ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hφ : ContDiff ℝ ∞ φ)
    (hk : IsCompact {x | φ x ≤ 0}) (htr : transverse φ u z v) :
    ∃ C : ℝ≥0, ∀ t, ‖density d φ u v (line z v t)‖ ≤ C := by
  let Z := {x | φ x = 0} ∩ pr u ⁻¹' range (line z v)
  have hZ : IsCompact Z := by
    have hz : IsCompact {x | φ x = 0} := hk.of_isClosed_subset
      (isClosed_eq hφ.continuous continuous_const) fun _ h => le_of_eq h
    exact hz.inter_right ((line_isometry z hv).isClosedEmbedding.isClosed_range.preimage
      (pr u).continuous)
  have hP : ContinuousOn (planar d φ u v) Z := fun x hx =>
    (planar_continuousAt d hφ (htr x hx.1 hx.2)).continuousWithinAt
  obtain ⟨C, hC⟩ := hZ.exists_bound_of_continuousOn hP
  refine ⟨Real.toNNReal C, fun t => ?_⟩
  by_cases ht : line z v t ∈ regular φ u
  · rw [density, indicator_of_mem ht]
    exact (hC _ ⟨topPoint_zero hu hφ.continuous hk ht.1,
      ⟨t, (pr_add (line z v t) _).symm⟩⟩).trans (Real.le_coe_toNNReal C)
  · rw [density, indicator_of_notMem ht, norm_zero]
    exact NNReal.coe_nonneg _

lemma outside_zero (d : ℕ) (ht : line z v t ∉ extent φ u) :
    density d φ u v (line z v t) = 0 :=
  indicator_of_notMem (show line z v t ∉ regular φ u from fun h => ht h.1) _

lemma density_measurable [MeasurableSpace E] [BorelSpace E] (d : ℕ)
    (hu : ‖u‖ = 1) (hφ : ContDiff ℝ ∞ φ) (hk : IsCompact {x | φ x ≤ 0}) (v : K u) :
    Measurable (density d φ u v) := by
  classical
  have h : ContinuousOn (fun y => planar d φ u v (topPoint φ u y)) (regular φ u) :=
    fun y hy => ((planar_continuousAt d hφ (v := (v : E)) (Or.inl hy.2.ne')).comp
      (regular_limit hu hφ hk hy).2).continuousWithinAt
  exact h.measurable_piecewise (continuous_const (y := (0 : ℝ))).continuousOn
    (regular_open hu hφ hk).measurableSet

variable [MeasurableSpace E] [BorelSpace E]

lemma section_integrable (d : ℕ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hφ : ContDiff ℝ ∞ φ)
    (hk : IsCompact {x | φ x ≤ 0}) (htr : transverse φ u z v) :
    Integrable (fun t => density d φ u v (line z v t)) := by
  let T := line z v ⁻¹' extent φ u
  have hT : IsCompact T :=
    (line_isometry z hv).isClosedEmbedding.isCompact_preimage (compact_extent hk u)
  have hs : Function.support (fun t => density d φ u v (line z v t)) ⊆ T := by
    intro t ht
    exact Classical.byContradiction fun he => ht (outside_zero d he)
  obtain ⟨C, hC⟩ := transverse_bound d hu hv hφ hk htr
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  exact Measure.integrableOn_of_bounded hT.measure_lt_top.ne
    ((density_measurable d hu hφ hk v).comp (line_continuous z v).measurable).aestronglyMeasurable
    (ae_of_all _ hC)

-- The entire line integral, with its sign, dominates the calibration of
-- one interval whenever the line intersects the closed projection.
theorem section_lower (d : ℕ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hφ : ContDiff ℝ ∞ φ)
    (hk : IsCompact {x | φ x ≤ 0}) (htr : transverse φ u z v)
    (hc : line z v c ∈ extent φ u) :
    total d ≤ ∫ t : ℝ, density d φ u v (line z v t) := by
  have hT := (line_isometry z hv).isClosedEmbedding.isCompact_preimage (compact_extent hk u)
  obtain ⟨R, hR, hR'⟩ := hT.isBounded.exists_pos_norm_lt
  have hb (s : ℝ) (hs : line z v s ∈ extent φ u) : -R < s ∧ s < R :=
    abs_lt.mp (by rw [← Real.norm_eq_abs]; exact hR' s hs)
  have hleft : track d φ u z v c (-R) = 0 := by
    rw [track, if_neg (show line z v (-R) ∉ extent φ u from
      fun hs => (lt_irrefl _ (hb _ hs).1)), if_pos (hb _ hc).1]
  have hright : track d φ u z v c R = total d := by
    rw [track, if_neg (show line z v R ∉ extent φ u from
      fun hs => (lt_irrefl _ (hb _ hs).2)), if_neg (hb _ hc).2.not_gt]
  have hs : Function.support (fun t => density d φ u v (line z v t)) ⊆ Ioc (-R) R := by
    intro t ht
    have he : line z v t ∈ extent φ u := Classical.byContradiction fun he => ht (outside_zero d he)
    exact ⟨(hb t he).1, (hb t he).2.le⟩
  obtain ⟨C, hC⟩ := transverse_bound d hu hv hφ hk htr
  simpa only [sub_zero] using signed_rise_global (track_noUpJump d hu hφ hk htr hc)
    (section_integrable d hu hv hφ hk htr) hC (track_regular_or_end d hu hφ hk htr c)
    (neg_le_self hR.le) hleft hright hs

lemma section_nonneg (d : ℕ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hφ : ContDiff ℝ ∞ φ)
    (hk : IsCompact {x | φ x ≤ 0}) (htr : transverse φ u z v) :
    0 ≤ ∫ t : ℝ, density d φ u v (line z v t) := by
  by_cases h : ∃ c, line z v c ∈ extent φ u
  · obtain ⟨c, hc⟩ := h
    exact (total_nonneg d).trans (section_lower d hu hv hφ hk htr hc)
  · push Not at h
    simp only [fun t => outside_zero d (h t), integral_zero, le_refl]

end
end OMA.Mo221591.Envelope

-- A polar change of variables between directions in two Euclidean spaces.
-- Only ordinary volume is transported by the linear map.
namespace OMA.Mo221591.Angular

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

noncomputable section

variable {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma linear_injective {L : E →ₗ[ℝ] F} (hL : 0 < L.normDet) : Function.Injective L :=
  LinearMap.ker_eq_bot.mp (by
    by_contra h
    exact hL.ne' (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr h))

variable [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

lemma volume_map {L : E →ₗ[ℝ] F} (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (hL : 0 < L.normDet) :
    (volume : Measure E).map L = ENNReal.ofReal (L.normDet)⁻¹ • (volume : Measure F) := by
  let e : E ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ F) (finCongr hd)
  let M := e.symm.toLinearIsometry.toLinearMap ∘ₗ L
  have hM : |M.det| = L.normDet := by
    rw [← LinearMap.normDet_eq_abs_det]
    exact (L.normDet_comp_of_finrank_eq e.symm.toLinearIsometry.toLinearMap hd).trans
      (by rw [e.symm.toLinearIsometry.normDet_eq_one, one_mul])
  have hn : M.det ≠ 0 := abs_pos.mp (hM.symm ▸ hL)
  have he : ⇑L = e ∘ M := by
    funext x
    exact (e.apply_symm_apply (L x)).symm
  rw [he, ← Measure.map_map e.continuous.measurable
    M.continuous_of_finiteDimensional.measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,
    Measure.map_smul, e.measurePreserving.map_eq, abs_inv, hM]

lemma spherical_mass (hd : Module.finrank ℝ E = Module.finrank ℝ F) :
    (directions E).real univ = (directions F).real univ := by
  let e : E ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ F) (finCongr hd)
  have he : e ⁻¹' Metric.ball (0 : F) 1 = Metric.ball (0 : E) 1 := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, e.norm_map]
  have hb := e.measurePreserving.measure_preimage
    (Metric.isOpen_ball (x := (0 : F)) (ε := 1)).measurableSet.nullMeasurableSet
  rw [he] at hb
  rw [directions, directions, Measure.toSphere_real_apply_univ, Measure.toSphere_real_apply_univ, hd,
    measureReal_def, measureReal_def, hb]

lemma polar_integral [Nontrivial E] {f : E → ℝ} (hf : Integrable f) :
    (∫ x, f x) = ∫ h : Dir E, ∫ r : Ioi (0 : ℝ), f ((r : ℝ) • (h : E))
      ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) ∂directions E := by
  let e := (homeomorphUnitSphereProd E).toMeasurableEquiv
  let μ := (volume : Measure E).comap (Subtype.val : ({0}ᶜ : Set E) → E)
  let ν := (directions E).prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))
  have h : MeasurePreserving e μ ν := Measure.measurePreserving_homeomorphUnitSphereProd volume
  let g := fun x : ({0}ᶜ : Set E) => f x
  have hg : Integrable g μ :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E)).compl).mp hf.integrableOn
  have hi : Integrable (g ∘ e.symm) ν :=
    (h.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg
  calc
    _ = ∫ x, g x ∂μ := by
      dsimp only [g, μ]
      rw [integral_subtype_comap (measurableSet_singleton (0 : E)).compl f,
        restrict_compl_singleton]
    _ = ∫ z, (g ∘ e.symm) z ∂ν := (h.symm.integral_comp e.symm.measurableEmbedding g).symm
    _ = _ := integral_prod (g ∘ e.symm) hi

lemma radial_slice (d : ℕ) {f : F → ℝ} (hs : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = f x)
    {x : F} (hx : 0 < ‖x‖) :
    (∫ r : Ioi (0 : ℝ), (Metric.ball (0 : F) 1).indicator f ((r : ℝ) • x)
      ∂Measure.volumeIoiPow d) = f x / ‖x‖ ^ (d + 1) / ((d : ℝ) + 1) := by
  let b : Ioi (0 : ℝ) := ⟨‖x‖⁻¹, inv_pos.mpr hx⟩
  have he : (fun r : Ioi (0 : ℝ) => (Metric.ball (0 : F) 1).indicator f ((r : ℝ) • x)) =
      (Iio b).indicator (fun _ => f x) := by
    funext r
    have hm : (r : ℝ) • x ∈ Metric.ball (0 : F) 1 ↔ r ∈ Iio b := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos r.property]
      change (r : ℝ) * ‖x‖ < 1 ↔ (r : ℝ) < ‖x‖⁻¹
      rw [← one_div, lt_div_iff₀ hx]
    by_cases h : r ∈ Iio b
    · rw [indicator_of_mem (hm.mpr h), indicator_of_mem h, hs _ r.property]
    · rw [indicator_of_notMem (mt hm.mp h), indicator_of_notMem h]
  have hb : 0 < (b : ℝ) := b.property
  rw [he, integral_indicator measurableSet_Iio, setIntegral_const, measureReal_def,
    Measure.volumeIoiPow_apply_Iio, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  dsimp only [b]
  rw [inv_pow]
  ring

lemma linear_ball_integral [Nontrivial E] (d : ℕ) (hd : Module.finrank ℝ E = d + 1)
    {L : E →ₗ[ℝ] F} (hinj : Function.Injective L)
    {f : F → ℝ} (hs : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = f x)
    (hi : Integrable ((Metric.ball (0 : F) 1).indicator f ∘ L)) :
    (∫ x : E, (Metric.ball (0 : F) 1).indicator f (L x)) =
      (∫ h : Dir E, f (L (h : E)) / ‖L (h : E)‖ ^ (d + 1) ∂directions E) / ((d : ℝ) + 1) := by
  have hr := polar_integral hi
  simp only [hd, Nat.add_sub_cancel, Function.comp_apply, map_smul] at hr
  rw [hr, ← integral_div]
  apply integral_congr_ae
  filter_upwards with h
  have hh : L (h : E) ≠ 0 := fun e =>
    (norm_ne_zero_iff.mp ((dir_unit h).trans_ne one_ne_zero)) (hinj (e.trans (map_zero L).symm))
  exact radial_slice d hs (norm_pos_iff.mpr hh)

-- f is homogeneous of degree zero and integrable on the unit ball.
-- An identity for absolute values follows by applying the same result to |f|.
theorem directions_linear [Nontrivial E] [Nontrivial F] (d : ℕ)
    (hE : Module.finrank ℝ E = d + 1) (hF : Module.finrank ℝ F = d + 1)
    {L : E →ₗ[ℝ] F} (hL : 0 < L.normDet)
    {f : F → ℝ} (hs : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = f x)
    (hi : IntegrableOn f (Metric.ball (0 : F) 1)) :
    (∫ h : Dir E, f (L (h : E)) / ‖L (h : E)‖ ^ (d + 1) ∂directions E) =
      L.normDet⁻¹ * (∫ w : Dir F, f (w : F) ∂directions F) := by
  let g := (Metric.ball (0 : F) 1).indicator f
  have hg : Integrable g := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hi
  have hm := volume_map (hE.trans hF.symm) hL
  have hg' : Integrable g ((volume : Measure E).map L) := by
    rw [hm]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  have mc := L.continuous_of_finiteDimensional.aemeasurable (μ := volume)
  have hi' : Integrable (g ∘ L) := (integrable_map_measure hg'.aestronglyMeasurable mc).mp hg'
  have he : (∫ x : E, g (L x)) = L.normDet⁻¹ * ∫ y : F, g y := by
    rw [← integral_map mc hg'.aestronglyMeasurable, hm, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hL.le), smul_eq_mul]
  have hl := linear_ball_integral d hE (linear_injective hL) hs hi'
  have hr := linear_ball_integral d hF (L := LinearMap.id) Function.injective_id hs hg
  simp only [LinearMap.id_apply, dir_unit, one_pow, div_one] at hr
  unfold g at he
  rw [hl, hr, ← mul_div_assoc] at he
  exact (div_left_inj' (by positivity : (d : ℝ) + 1 ≠ 0)).mp he

def weighted (d : ℕ) (L : E →ₗ[ℝ] F) (f : F → ℝ) (h : Dir E) : ℝ :=
  L.normDet * (f (L (h : E)) / ‖L (h : E)‖ ^ (d + 1))

lemma weighted_integral [Nontrivial E] [Nontrivial F] (d : ℕ)
    (hE : Module.finrank ℝ E = d + 1) (hF : Module.finrank ℝ F = d + 1)
    {L : E →ₗ[ℝ] F} (hL : 0 < L.normDet)
    {f : F → ℝ} (hs : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = f x)
    (hi : IntegrableOn f (Metric.ball (0 : F) 1)) :
    (∫ h, weighted d L f h ∂directions E) = ∫ w : Dir F, f (w : F) ∂directions F := by
  unfold weighted
  rw [integral_const_mul, directions_linear d hE hF hL hs hi, mul_inv_cancel_left₀ hL.ne']

lemma weighted_abs [Nontrivial E] [Nontrivial F] (d : ℕ)
    (hE : Module.finrank ℝ E = d + 1) (hF : Module.finrank ℝ F = d + 1)
    {L : E →ₗ[ℝ] F} (hL : 0 < L.normDet)
    {f : F → ℝ} (hs : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = f x)
    (hi : IntegrableOn f (Metric.ball (0 : F) 1)) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ h, |weighted d L f h| ∂directions E) ≤ (directions E).real univ * C := by
  have hi' : IntegrableOn (fun x => |f x|) (Metric.ball (0 : F) 1) := Integrable.abs hi
  have he (h : Dir E) : |weighted d L f h| = weighted d L (fun x => |f x|) h := by
    rw [weighted, weighted, abs_mul, abs_of_pos hL, abs_div,
      abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  simp_rw [he]
  rw [weighted_integral d hE hF hL (fun r hr x => congrArg abs (hs r hr x)) hi',
    spherical_mass (hE.trans hF.symm), ← smul_eq_mul, ← integral_const]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (integrable_const C) (ae_of_all _ fun x => hb x)

-- B may be any bilinear form. Symmetry is not used.
def quadratic (B : E →L[ℝ] E →L[ℝ] ℝ) (T : Submodule ℝ E) (x : T) : ℝ :=
  B x x / ‖x‖ ^ 2

lemma quadratic_scale (B : E →L[ℝ] E →L[ℝ] ℝ) (T : Submodule ℝ E)
    (r : ℝ) (hr : 0 < r) (x : T) : quadratic B T (r • x) = quadratic B T x := by
  rw [quadratic, quadratic, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow,
    Submodule.coe_smul_of_tower, map_smul B, ContinuousLinearMap.smul_apply, map_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, mul_div_mul_left _ _ (pow_ne_zero _ hr.ne')]

lemma quadratic_bound (B : E →L[ℝ] E →L[ℝ] ℝ) (T : Submodule ℝ E) (x : T) :
    |quadratic B T x| ≤ ‖B‖ := by
  by_cases hx : x = 0
  · simp [hx, quadratic]
    exact B.opNorm_nonneg
  rw [quadratic, abs_div, abs_of_nonneg (sq_nonneg ‖x‖),
    div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)), ← Real.norm_eq_abs,
    sq, ← mul_assoc]
  exact B.le_opNorm₂ x x

lemma quadratic_integrable (B : E →L[ℝ] E →L[ℝ] ℝ) (T : Submodule ℝ E) :
    IntegrableOn (quadratic B T) (Metric.ball (0 : T) 1) := by
  have hc : Continuous (fun x : T => B x x) :=
    (B.continuous.comp continuous_subtype_val).clm_apply continuous_subtype_val
  have hm : Measurable (quadratic B T) := hc.measurable.div (by fun_prop)
  exact Measure.integrableOn_of_bounded measure_ball_ne_top hm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact quadratic_bound B T x)

end
end OMA.Mo221591.Angular

namespace OMA.Mo221591

open MeasureTheory Filter Topology Set
open scoped ContDiff NNReal ENNReal
open OMA.S_mo_221591 (meanCurvature)

noncomputable section

section Moments

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma dir_integrable {f : Dir E → ℝ} (hf : Continuous f) : Integrable f (directions E) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def moment (x : E) : ℝ := ∫ v : Dir E, inner ℝ x (v : E) ^ 2 ∂directions E

lemma moment_eq {x y : E} (h : ‖x‖ = ‖y‖) : moment x = moment y := by
  let e : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (x - y))ᗮ.reflection
  have he : e x = y := Submodule.reflection_sub h
  have hi := (preserves_directions e).integral_comp
    ((dirMap_cont e).measurableEmbedding (dirMap_inj e))
    (fun v : Dir E => inner ℝ y (v : E) ^ 2)
  refine Eq.trans ?_ hi
  apply integral_congr_ae
  filter_upwards with u
  change inner ℝ x (u : E) ^ 2 = inner ℝ y (e (u : E)) ^ 2
  rw [← he, e.inner_map_map]

lemma moment_smul (a : ℝ) (x : E) : moment (a • x) = a ^ 2 * moment x := by
  unfold moment
  simp_rw [real_inner_smul_left, mul_pow]
  rw [integral_const_mul]

lemma moment_trace {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ E) :
    ∑ i, moment (e i) = (directions E).real univ := by
  have hi (i : ι) : Integrable (fun v : Dir E => inner ℝ (e i) (v : E) ^ 2) (directions E) :=
    dir_integrable ((continuous_const.inner continuous_subtype_val).pow 2)
  unfold moment
  rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
  simp_rw [e.sum_sq_inner_right, dir_unit, one_pow]
  rw [integral_const, smul_eq_mul, mul_one]

lemma moment_value [Nontrivial E] (x : E) :
    moment x = ((directions E).real univ / (Module.finrank ℝ E : ℝ)) * ‖x‖ ^ 2 := by
  let e := stdOrthonormalBasis ℝ E
  obtain ⟨z, hz⟩ := exists_ne (0 : E)
  let y := NormedSpace.normalize z
  have hy : ‖y‖ = 1 := NormedSpace.norm_normalize hz
  have he (i : Fin (Module.finrank ℝ E)) : moment (e i) = moment y :=
    moment_eq ((e.norm_eq_one i).trans hy.symm)
  have hc := moment_trace e
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
  have hp : (0 : ℝ) < Module.finrank ℝ E := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have hc' : moment y = (directions E).real univ / (Module.finrank ℝ E : ℝ) :=
    (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans hc)
  have hn : ‖x‖ = ‖‖x‖ • y‖ := by rw [norm_smul, hy, mul_one, norm_norm]
  rw [moment_eq hn, moment_smul, hc', mul_comm]

lemma moment_pair [Nontrivial E] (x y : E) :
    (∫ w : Dir E, inner ℝ x (w : E) * inner ℝ y (w : E) ∂directions E) =
      ((directions E).real univ / (Module.finrank ℝ E : ℝ)) * inner ℝ x y := by
  let f := fun (p : E) (w : Dir E) => inner ℝ p (w : E)
  have hc (p : E) : Continuous (f p) := continuous_const.inner continuous_subtype_val
  have he : moment (x + y) =
      moment x + 2 * (∫ w, f x w * f y w ∂directions E) + moment y := by
    have hx : Integrable (fun w : Dir E => inner ℝ x (w : E) ^ 2) (directions E) :=
      dir_integrable ((hc x).pow 2)
    have hy : Integrable (fun w : Dir E => inner ℝ y (w : E) ^ 2) (directions E) :=
      dir_integrable ((hc y).pow 2)
    have hxy : Integrable (fun w => 2 * (f x w * f y w)) (directions E) :=
      (dir_integrable ((hc x).mul (hc y))).const_mul (2 : ℝ)
    unfold moment
    rw [← integral_const_mul, ← integral_add hx hxy, ← integral_add (hx.fun_add hxy) hy]
    apply integral_congr_ae
    filter_upwards with w
    simp only [f, inner_add_left]
    ring
  rw [moment_value, moment_value, moment_value, norm_add_sq_real] at he
  unfold f at he
  linarith only [he]

lemma moment_clm [Nontrivial E] (x : E) (L : E →L[ℝ] ℝ) :
    (∫ w : Dir E, inner ℝ x (w : E) * L w ∂directions E) =
      ((directions E).real univ / (Module.finrank ℝ E : ℝ)) * L x := by
  have h := moment_pair x ((InnerProductSpace.toDual ℝ E).symm L)
  rw [real_inner_comm ((InnerProductSpace.toDual ℝ E).symm L) x] at h
  simpa only [InnerProductSpace.toDual_symm_apply] using h

lemma moment_subspace (T : Submodule ℝ E) [Nontrivial T] (x : E) (L : E →L[ℝ] ℝ) :
    (∫ w : Dir T, inner ℝ x ((w : T) : E) * L (w : T) ∂directions T) =
      ((directions T).real univ / (Module.finrank ℝ T : ℝ)) * L (T.orthogonalProjectionOnto x) := by
  have h := moment_clm (T.orthogonalProjectionOnto x) (L.comp T.subtypeL)
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at h
  exact h

lemma quadratic_trace {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) {g : E} [Nontrivial (screen g)] (hg : ‖g‖ = 1) :
    (∫ w : Dir (screen g), Angular.quadratic B (screen g) (w : screen g)
      ∂directions (screen g)) =
      ((directions (screen g)).real univ / (dimP g : ℝ)) *
        ((∑ i, B (e i) (e i)) - B g g) := by
  let f := fun (i : ι) (w : Dir (screen g)) =>
    inner ℝ (e i) ((w : screen g) : E) * B (e i) (w : screen g)
  have hi (i : ι) : Integrable (f i) (directions (screen g)) := by
    apply dir_integrable
    have hw : Continuous (fun w : Dir (screen g) => ((w : screen g) : E)) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (continuous_const.inner hw).mul ((B (e i)).continuous.comp hw)
  have he (w : Dir (screen g)) :
      Angular.quadratic B (screen g) (w : screen g) = ∑ i, f i w := by
    rw [Angular.quadratic, dir_unit, one_pow, div_one]
    have h := congrArg (B.flip (w : screen g)) (e.sum_repr' ((w : screen g) : E))
    rw [map_sum] at h
    simpa only [map_smul, smul_eq_mul, ContinuousLinearMap.flip_apply, f] using h.symm
  have hsum : (∑ i, B (e i) (proj g (e i))) = (∑ i, B (e i) (e i)) - B g g := by
    have ht : ∑ i, inner ℝ g (e i) * B (e i) g = B g g := by
      have h := congrArg (B.flip g) (e.sum_repr' g)
      rw [map_sum] at h
      simpa only [real_inner_comm g, map_smul, smul_eq_mul,
        ContinuousLinearMap.flip_apply] using h
    simp_rw [proj_val hg, map_sub, map_smul, smul_eq_mul]
    rw [Finset.sum_sub_distrib, ht]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hi i), ← hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => moment_subspace (screen g) (e i) (B (e i))

end Moments

section Graph

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g u : E}

lemma graphLift_mem (ha : inner ℝ g u ≠ 0) (z : screen u) :
    graphLift u ((inner ℝ g u)⁻¹ • g) z ∈ screen g := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, graphLift_apply,
    inner_sub_right, real_inner_smul_right, real_inner_smul_left]
  field_simp
  <;> ring

def graphIso (g u : E) (ha : inner ℝ g u ≠ 0) : screen u →ₗ[ℝ] screen g :=
  (graphLift u ((inner ℝ g u)⁻¹ • g)).codRestrict (screen g) (graphLift_mem ha)

lemma graphIso_val (ha : inner ℝ g u ≠ 0) (z : screen u) :
    (graphIso g u ha z : E) = (z : E) - (inner ℝ g (z : E) / inner ℝ g u) • u := by
  change graphLift u ((inner ℝ g u)⁻¹ • g) z = _
  rw [graphLift_apply, real_inner_smul_left, div_eq_inv_mul]

lemma graphIso_det (hu : ‖u‖ = 1) (hg : ‖g‖ = 1) (ha : 0 < inner ℝ g u) :
    (graphIso g u ha.ne').normDet = (inner ℝ g u)⁻¹ := by
  rw [graphIso, LinearMap.normDet_codRestrict]
  obtain ⟨v, _, hv, rfl⟩ := transverse_lift hu hg ha
  exact hv

lemma graphIso_norm (hu : ‖u‖ = 1) (ha : inner ℝ g u ≠ 0)
    {v : screen u} (hv : ‖v‖ = 1) :
    ‖graphIso g u ha v‖ ^ 2 = 1 + (inner ℝ g (v : E) / inner ℝ g u) ^ 2 := by
  have hvu : inner ℝ (v : E) u = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
  have hv' : ‖(v : E)‖ = 1 := hv
  change ‖(graphIso g u ha v : E)‖ ^ 2 = _
  rw [graphIso_val, norm_sub_sq_real, real_inner_smul_right, hvu, norm_smul, hu, hv',
    Real.norm_eq_abs, mul_one, sq_abs]
  ring

end Graph

section Density

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {φ : E → ℝ} {u x : E}

lemma normal_pos (hr : fderiv ℝ φ x ≠ 0) (ha : 0 < fderiv ℝ φ x u) :
    0 < inner ℝ (normal φ x) u := by
  rw [normal_inner]
  exact mul_pos (inv_pos.mpr (grad_pos hr)) ha

lemma normal_ratio (hr : fderiv ℝ φ x ≠ 0) (u v : E) :
    inner ℝ (normal φ x) v / inner ℝ (normal φ x) u =
      fderiv ℝ φ x v / fderiv ℝ φ x u := by
  rw [normal_inner, normal_inner, mul_div_mul_left _ _ (inv_ne_zero (grad_pos hr).ne')]

lemma graph_speed (hu : ‖u‖ = 1) (hr : fderiv ℝ φ x ≠ 0) (ha : 0 < fderiv ℝ φ x u)
    {v : screen u} (hv : ‖v‖ = 1) :
    ‖graphIso (normal φ x) u (normal_pos hr ha).ne' v‖ =
      Envelope.radius (fderiv ℝ φ x u) (fderiv ℝ φ x v) / fderiv ℝ φ x u := by
  apply (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) ha.le)).mp
  rw [graphIso_norm hu _ hv, normal_ratio hr, div_pow, div_pow,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  field_simp <;> ring

lemma scale_tangent (hr : fderiv ℝ φ x ≠ 0) (ha : 0 < fderiv ℝ φ x u) (v : screen u) :
    fderiv ℝ φ x u • (v : E) - fderiv ℝ φ x v • u =
      fderiv ℝ φ x u • (graphIso (normal φ x) u (normal_pos hr ha).ne' v : E) := by
  rw [graphIso_val, normal_ratio hr, smul_sub, smul_smul, mul_div_cancel₀ _ ha.ne']

lemma planar_factor (d : ℕ) {a q N : ℝ} (h : ℝ) (ha : 0 < a) (hq : 0 < q) (hN : 0 < N) :
    (a / q) ^ d * (a * (a * h) / q ^ 3) =
      (N⁻¹ * a)⁻¹ * (h / (q / a) ^ 2 / (q / a) ^ (d + 1)) / N := by
  rw [pow_succ (q / a) d]
  simp only [div_pow]
  field_simp <;> ring

lemma planar_weighted (d : ℕ) (hu : ‖u‖ = 1) (hr : fderiv ℝ φ x ≠ 0)
    (ha : 0 < fderiv ℝ φ x u) (h : Dir (screen u)) :
    Envelope.planar d φ u (h : screen u) x =
      Angular.weighted d (graphIso (normal φ x) u (normal_pos hr ha).ne')
        (Angular.quadratic (fderiv ℝ (fderiv ℝ φ) x) (screen (normal φ x))) h /
        ‖gradient φ x‖ := by
  have hq := Envelope.radius_pos (b := fderiv ℝ φ x (h : screen u)) (Or.inl ha.ne')
  unfold Envelope.planar
  dsimp only
  rw [scale_tangent hr ha, map_smul (fderiv ℝ (fderiv ℝ φ) x), ContinuousLinearMap.smul_apply,
    map_smul, smul_eq_mul, smul_eq_mul, Angular.weighted, Angular.quadratic, graph_speed hu hr ha (dir_unit h),
    (graphIso_det hu (normal_unit hr) (normal_pos hr ha)).trans
      (congrArg Inv.inv (normal_inner φ x u))]
  exact planar_factor d _ ha hq (grad_pos hr)

lemma graph_rank (hu : ‖u‖ = 1) (hr : fderiv ℝ φ x ≠ 0) :
    dimP u = dimP (normal φ x) := by
  exact Nat.add_right_cancel ((dimP_add_one hu).trans (dimP_add_one (normal_unit hr)).symm)

variable [MeasurableSpace E] [BorelSpace E]

lemma planar_abs (d : ℕ) (hu : ‖u‖ = 1) (hd : dimP u = d + 1)
    (hr : fderiv ℝ φ x ≠ 0) (ha : 0 < fderiv ℝ φ x u) :
    (∫ h : Dir (screen u), |Envelope.planar d φ u (h : screen u) x| ∂directions (screen u)) ≤
      (directions (screen u)).real univ *
        (‖fderiv ℝ (fderiv ℝ φ) x‖ / ‖gradient φ x‖) := by
  let T := screen (normal φ x)
  let B := fderiv ℝ (fderiv ℝ φ) x
  have ht : Module.finrank ℝ T = d + 1 := (graph_rank hu hr).symm.trans hd
  haveI : Nontrivial (screen u) := Module.nontrivial_of_finrank_eq_succ hd
  haveI : Nontrivial T := Module.nontrivial_of_finrank_eq_succ ht
  have hL : 0 < (graphIso (normal φ x) u (normal_pos hr ha).ne').normDet := by
    rw [graphIso_det hu (normal_unit hr) (normal_pos hr ha)]
    exact inv_pos.mpr (normal_pos hr ha)
  have he := Angular.weighted_abs d hd ht hL (Angular.quadratic_scale B T)
    (Angular.quadratic_integrable B T) (Angular.quadratic_bound B T)
  simp_rw [planar_weighted d hu hr ha, abs_div, abs_of_nonneg (norm_nonneg (gradient φ x))]
  rw [integral_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right he (norm_nonneg _)

lemma planar_trace {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    (d : ℕ) (hu : ‖u‖ = 1) (hd : dimP u = d + 1)
    (hr : fderiv ℝ φ x ≠ 0) (ha : 0 < fderiv ℝ φ x u) :
    let B := fderiv ℝ (fderiv ℝ φ) x
    let g := normal φ x
    (∫ h : Dir (screen u), Envelope.planar d φ u (h : screen u) x ∂directions (screen u)) =
      ((directions (screen u)).real univ / (dimP u : ℝ)) *
        (((∑ i, B (e i) (e i)) - B g g) / ‖gradient φ x‖) := by
  intro B g
  let T := screen g
  have ht : Module.finrank ℝ T = d + 1 := (graph_rank hu hr).symm.trans hd
  haveI : Nontrivial (screen u) := Module.nontrivial_of_finrank_eq_succ hd
  haveI : Nontrivial T := Module.nontrivial_of_finrank_eq_succ ht
  have hL : 0 < (graphIso (normal φ x) u (normal_pos hr ha).ne').normDet := by
    rw [graphIso_det hu (normal_unit hr) (normal_pos hr ha)]
    exact inv_pos.mpr (normal_pos hr ha)
  have he := Angular.weighted_integral d hd ht hL (Angular.quadratic_scale B T)
    (Angular.quadratic_integrable B T)
  have hm : (directions T).real univ = (directions (screen u)).real univ :=
    Angular.spherical_mass (ht.trans hd.symm)
  simp_rw [planar_weighted d hu hr ha]
  rw [integral_div, he, quadratic_trace e B (normal_unit hr), hm, ← graph_rank hu hr,
    mul_div_assoc]

end Density

section CurvatureAverage

variable {n : ℕ}
abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma planar_average {φ : Ambient n → ℝ} {u x : Ambient n} (d : ℕ) (hu : ‖u‖ = 1) (hd : dimP u = d + 1)
    (hr : fderiv ℝ φ x ≠ 0) (ha : 0 < fderiv ℝ φ x u) :
    (∫ h : Dir (screen u), Envelope.planar d φ u (h : screen u) x ∂directions (screen u)) =
      (directions (screen u)).real univ * (meanCurvature φ x / (dimP u : ℝ)) := by
  rw [planar_trace (EuclideanSpace.basisFun (Fin n) ℝ) d hu hd hr ha]
  have hn := (grad_pos hr).ne'
  have ht : (0 : ℝ) < dimP u := by rw [hd]; positivity
  simp only [normal, meanCurvature, EuclideanSpace.basisFun_apply, map_smul,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp <;> ring

end CurvatureAverage

section VolumeSections

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : E}

lemma orthogonal_sq (hu : ‖u‖ = 1) (z : screen u) (t : ℝ) :
    ‖(z : E) + t • u‖ ^ 2 = ‖z‖ ^ 2 + t ^ 2 := by
  have hz : inner ℝ (z : E) u = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property
  rw [norm_add_sq_real, real_inner_smul_right, hz, norm_smul, hu,
    Real.norm_eq_abs, mul_one, sq_abs, mul_zero, mul_zero, add_zero] <;> rfl

def sectionIsometry (hu : ‖u‖ = 1) : WithLp 2 (screen u × ℝ) →ₗᵢ[ℝ] E where
  toLinearMap := (Slicing.assemble u).comp (WithLp.linearEquiv 2 ℝ (screen u × ℝ)).toLinearMap
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    exact orthogonal_sq hu x.fst x.snd

lemma section_surj (hu : ‖u‖ = 1) : Function.Surjective (sectionIsometry hu) := by
  intro x
  obtain ⟨z, hz⟩ := Slicing.assemble_surjective hu x
  exact ⟨WithLp.toLp 2 z, hz⟩

variable [MeasurableSpace E] [BorelSpace E]

lemma assemble_preserving (hu : ‖u‖ = 1) :
    MeasurePreserving (Slicing.assemble u)
      ((volume : Measure (screen u)).prod (volume : Measure ℝ)) volume := by
  let e := LinearIsometryEquiv.ofSurjective (sectionIsometry hu) (section_surj hu)
  exact e.measurePreserving.comp (WithLp.volume_preserving_toLp (screen u) ℝ)

lemma assemble_integral (hu : ‖u‖ = 1) {f : E → ℝ} (hi : Integrable f) :
    (∫ p : screen u × ℝ, f (Slicing.assemble u p) ∂(volume.prod volume)) = ∫ x, f x := by
  have hm := assemble_preserving hu
  have he : AEStronglyMeasurable f ((volume.prod volume).map (Slicing.assemble u)) := by
    rw [hm.map_eq]
    exact hi.aestronglyMeasurable
  rw [← integral_map hm.measurable.aemeasurable he, hm.map_eq]

lemma integral_lines (hu : ‖u‖ = 1) {f : E → ℝ} (hi : Integrable f) :
    (∫ x, f x) = ∫ z : screen u, ∫ t : ℝ, f ((z : E) + t • u) := by
  have hp := (assemble_preserving hu).integrable_comp_of_integrable hi
  exact (assemble_integral hu hi).symm.trans (integral_prod _ hp)

lemma integral_screens (hu : ‖u‖ = 1) {f : E → ℝ} (hi : Integrable f) :
    (∫ x, f x) = ∫ t : ℝ, ∫ z : screen u, f ((z : E) + t • u) := by
  have hp := (assemble_preserving hu).integrable_comp_of_integrable hi
  exact (assemble_integral hu hi).symm.trans (integral_prod_symm _ hp)

def ballMass (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  volume.real (Metric.ball (0 : E) 1)

lemma ballMass_pos (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : 0 < ballMass E :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_ne_top

lemma slice_ball_iff (hu : ‖u‖ = 1) (z : screen u) (t : ℝ) :
    (z : E) + t • u ∈ Metric.ball (0 : E) 1 ↔
      z ∈ Metric.ball (0 : screen u) (Real.sqrt (1 - t ^ 2)) := by
  rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right,
    ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, orthogonal_sq hu, one_pow,
    Real.lt_sqrt (norm_nonneg _), lt_sub_iff_add_lt]

lemma shell_integral (hu : ‖u‖ = 1) (t : ℝ) :
    (∫ z : screen u, (Metric.ball (0 : E) 1).indicator (fun _ => (1 : ℝ))
      ((z : E) + t • u)) =
      (Ioo (-1 : ℝ) 1).indicator (Envelope.weight (dimP u)) t * ballMass (screen u) := by
  let r := Real.sqrt (1 - t ^ 2)
  have he : (fun z : screen u =>
      (Metric.ball (0 : E) 1).indicator (fun _ => (1 : ℝ)) ((z : E) + t • u)) =
      (Metric.ball (0 : screen u) r).indicator (fun _ => (1 : ℝ)) := by
    funext z
    by_cases hz : z ∈ Metric.ball (0 : screen u) r
    · rw [indicator_of_mem ((slice_ball_iff hu z t).mpr hz), indicator_of_mem hz]
    · rw [indicator_of_notMem (mt (slice_ball_iff hu z t).mp hz), indicator_of_notMem hz]
  rw [he, integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul,
    mul_one]
  have hr : 0 < r ↔ t ∈ Ioo (-1 : ℝ) 1 := by
    dsimp only [r]
    rw [Real.sqrt_pos, sub_pos, mem_Ioo, ← abs_lt, ← sq_lt_sq₀
      (abs_nonneg t) zero_le_one, sq_abs, one_pow]
  by_cases ht : t ∈ Ioo (-1 : ℝ) 1
  · have hp := hr.mpr ht
    rw [indicator_of_mem ht, measureReal_def, Measure.addHaar_ball_of_pos volume _ hp,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hp.le _)] <;> rfl
  · have hr' := le_of_not_gt (mt hr.mp ht)
    rw [indicator_of_notMem ht, Metric.ball_eq_empty.mpr hr', measureReal_empty, zero_mul]

lemma total_mass (hu : ‖u‖ = 1) :
    Envelope.total (dimP u) * ballMass (screen u) = ballMass E := by
  let B := Metric.ball (0 : E) 1
  have hi : Integrable (B.indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (integrableOn_const measure_ball_ne_top)
  have he := integral_screens hu hi
  dsimp only [B] at he
  simp_rw [shell_integral hu] at he
  rw [integral_mul_const, integral_indicator measurableSet_Ioo, integral_indicator
    Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc] at he
  rw [Envelope.total, Envelope.primitive, intervalIntegral.integral_of_le (by norm_num)]
  exact he.symm

lemma open_shadow {D : Set E} (hD : IsOpen D) (u : E) : IsOpen (proj u '' D) := by
  have hs : Function.Surjective (proj u) :=
    fun y => ⟨(y : E), Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  exact (proj u).isOpenMap hs D hD

lemma line_integral_lower {D : Set E} (hD : IsOpen D) (v : Dir E) {f : E → ℝ}
    (hi : Integrable f)
    (hh : ∀ᵐ z : screen (v : E) ∂volume,
      (0 ≤ ∫ t : ℝ, f ((z : E) + t • (v : E))) ∧
      (∀ t : ℝ, (z : E) + t • (v : E) ∈ D →
        Envelope.total (dimP (v : E)) ≤ ∫ r : ℝ, f ((z : E) + r • (v : E)))) :
    ballMass E * projectionRatio D v ≤ ∫ x, f x := by
  let u := (v : E)
  let L := screen u
  let P := proj u '' D
  let C := Envelope.total (dimP u)
  have hu : ‖u‖ = 1 := dir_unit v
  have hs : ballMass E * projectionRatio D v =
      ∫ z : L, P.indicator (fun _ => C) z := by
    rw [integral_indicator (open_shadow hD u).measurableSet, setIntegral_const, smul_eq_mul]
    change ballMass E * (volume.real P / ballMass L) = volume.real P * C
    rw [← total_mass hu, mul_assoc, mul_div_cancel₀ _ (ballMass_pos L).ne', mul_comm]
  rw [hs, integral_lines hu hi]
  have hg : Integrable (fun z : L => ∫ t : ℝ, f ((z : E) + t • u)) :=
    ((assemble_preserving hu).integrable_comp_of_integrable hi).integral_prod_left
  refine integral_mono_of_nonneg (ae_of_all _ fun z => ?_) hg ?_
  · change 0 ≤ P.indicator (fun _ => C) z
    by_cases hz : z ∈ P
    · rw [indicator_of_mem hz]
      exact Envelope.total_nonneg _
    · simp only [indicator_of_notMem hz, le_refl]
  · filter_upwards [hh] with z hz
    by_cases hp : z ∈ P
    · rw [indicator_of_mem hp]
      obtain ⟨x, hx, he⟩ := hp
      apply hz.2 (inner ℝ u x)
      rw [← he, proj_val hu, sub_add_cancel]
      exact hx
    · rw [indicator_of_notMem hp]
      exact hz.1

end VolumeSections

section TransverseLines

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {φ : E → ℝ} {u : E} {z v : screen u}

lemma section_transverse (hu : ‖u‖ = 1) (h : Slicing.Cuts φ u (v : E) (z : E)) :
    Envelope.transverse φ u z v := by
  rintro x hx ⟨t, ht⟩
  by_contra! hn
  apply h x hx hn.1 hn.2 (-inner ℝ u x) (-t)
  have he : (z : E) + t • (v : E) = x - inner ℝ u x • u := by
    simpa only [Envelope.line, Submodule.coe_add, Submodule.coe_smul_of_tower,
      Envelope.pr_val hu] using congrArg (fun y : screen u => (y : E)) ht
  rw [neg_smul, neg_smul, ← sub_eq_add_neg x, ← he]
  abel

variable [MeasurableSpace E] [BorelSpace E]

lemma density_line_bound (d : ℕ) (hu : ‖u‖ = 1)
    (hφ : ContDiff ℝ ∞ φ) (hk : IsCompact {x | φ x ≤ 0}) (w : Dir (screen u))
    (hd : dimP (w : screen u) = d)
    (hi : Integrable (Envelope.density d φ u (w : screen u)))
    (h : ∀ᵐ z : screen (w : screen u) ∂volume,
      Slicing.Cuts φ u ((w : screen u) : E) ((z : screen u) : E)) :
    ballMass (screen u) * projectionRatio (proj u '' {x | φ x < 0}) w ≤
      ∫ y, Envelope.density d φ u (w : screen u) y := by
  refine line_integral_lower (open_shadow (isOpen_lt hφ.continuous continuous_const) u) w hi ?_
  filter_upwards [h] with z hz
  have htr := section_transverse hu hz
  refine ⟨Envelope.section_nonneg d hu (dir_unit w) hφ hk htr, ?_⟩
  intro t ht
  rw [hd]
  exact Envelope.section_lower d hu (dir_unit w) hφ hk htr
    (show Envelope.line (z : screen u) (w : screen u) t ∈ Envelope.extent φ u from
      image_mono (show {x | φ x < 0} ⊆ {x | φ x ≤ 0} from fun x hx =>
        show φ x ≤ 0 from (show φ x < 0 from hx).le) ht)

end TransverseLines

section DensityIntegrals

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {φ : E → ℝ} {u : E}

def sectionDensity (d : ℕ) (φ : E → ℝ) (u : E) (v : Dir (screen u)) : screen u → ℝ :=
  Envelope.density d φ u (v : screen u)

lemma sectionDensity_continuous (d : ℕ) (φ : E → ℝ) (u : E) (y : screen u) :
    Continuous (fun h => sectionDensity d φ u h y) := by
  by_cases hy : y ∈ Envelope.regular φ u
  · simp only [sectionDensity, Envelope.density, indicator_of_mem hy]
    let x := Envelope.topPoint φ u y
    let a := fderiv ℝ φ x u
    let v := fun h : Dir (screen u) => ((h : screen u) : E)
    let b := fun h => fderiv ℝ φ x (v h)
    let q := fun h => Envelope.radius a (b h)
    let w := fun h => a • v h - b h • u
    have ha : 0 < a := hy.2
    have hv : Continuous v := continuous_subtype_val.comp continuous_subtype_val
    have hb : Continuous b := (fderiv ℝ φ x).continuous.comp hv
    have hq : Continuous q := (continuous_const.add (hb.pow 2)).sqrt
    have hn (h) : q h ≠ 0 := (Envelope.radius_pos (Or.inl ha.ne')).ne'
    have hw : Continuous w := (continuous_const.smul hv).sub (hb.smul continuous_const)
    have hH := (fderiv ℝ (fderiv ℝ φ) x).continuous
    exact ((continuous_const.div hq hn).pow d).mul
      (((hH.comp hw).clm_apply hw).div (hq.pow 3) fun h => pow_ne_zero _ (hn h))
  · simp only [sectionDensity, Envelope.density, indicator_of_notMem hy]
    exact continuous_const

lemma curvature_bound (hφ : ContDiff ℝ ∞ φ) (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hk : IsCompact {x | φ x ≤ 0}) :
    ∃ C : ℝ, ∀ x, φ x = 0 → ‖fderiv ℝ (fderiv ℝ φ) x‖ / ‖gradient φ x‖ ≤ C := by
  have hd := (contDiff_infty_iff_fderiv.mp hφ).2
  have hg : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp hd.continuous
  have hH := (contDiff_infty_iff_fderiv.mp hd).2.continuous
  have hc : ContinuousOn (fun x => ‖fderiv ℝ (fderiv ℝ φ) x‖ / ‖gradient φ x‖) {x | φ x = 0} :=
    hH.norm.continuousOn.div hg.norm.continuousOn fun x hx => (grad_pos (hr x hx)).ne'
  have hz : IsCompact {x | φ x = 0} := hk.of_isClosed_subset
    (isClosed_eq hφ.continuous continuous_const) fun _ h => le_of_eq h
  obtain ⟨C, hC⟩ := bddAbove_def.mp (hz.bddAbove_image hc)
  exact ⟨C, fun x hx => hC _ ⟨x, hx, rfl⟩⟩

variable [MeasurableSpace E] [BorelSpace E]

lemma sectionDensity_integrable (d : ℕ) (hu : ‖u‖ = 1) (hd : dimP u = d + 1)
    (hφ : ContDiff ℝ ∞ φ) (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hk : IsCompact {x | φ x ≤ 0}) :
    Integrable (Function.uncurry (sectionDensity d φ u))
      ((directions (screen u)).prod (volume : Measure (screen u))) := by
  let R := Envelope.regular φ u
  let ρ := directions (screen u)
  have hm := measurable_uncurry_of_continuous_of_measurable
    (u := sectionDensity d φ u) (sectionDensity_continuous d φ u)
    (fun h => Envelope.density_measurable d hu hφ hk (h : screen u))
  have ha : AEStronglyMeasurable (Function.uncurry (sectionDensity d φ u)) (ρ.prod volume) :=
    hm.aestronglyMeasurable
  refine (integrable_prod_iff' ha).mpr ⟨ae_of_all _ (fun y =>
    dir_integrable (sectionDensity_continuous d φ u y)), ?_⟩
  obtain ⟨C, hC⟩ := curvature_bound hφ hr hk
  have hR : volume R ≠ ⊤ :=
    (measure_mono (show R ⊆ Envelope.extent φ u from fun _ hy => hy.1)).trans_lt
      (Envelope.compact_extent hk u).measure_lt_top |>.ne
  have hI : Integrable (R.indicator (fun _ => ρ.real univ * C)) :=
    (integrable_indicator_iff (Envelope.regular_open hu hφ hk).measurableSet).mpr
      (integrableOn_const hR)
  refine hI.mono' hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  change ‖∫ h, ‖sectionDensity d φ u h y‖ ∂ρ‖ ≤ R.indicator (fun _ => ρ.real univ * C) y
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  unfold R
  by_cases hy : y ∈ Envelope.regular φ u
  · have hz := Envelope.topPoint_zero hu hφ.continuous hk hy.1
    rw [indicator_of_mem hy]
    simp only [sectionDensity, Envelope.density, indicator_of_mem hy, Real.norm_eq_abs]
    exact (planar_abs d hu hd (hr _ hz) hy.2).trans
      (mul_le_mul_of_nonneg_left (hC _ hz) measureReal_nonneg)
  · simp only [sectionDensity, Envelope.density, indicator_of_notMem hy, norm_zero,
      integral_zero, le_refl]

end DensityIntegrals

section WeightedProjection

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u : E} {s : Set E}
  {R : Set (screen u)} {X : screen u → E} {W : E → ℝ}

lemma weight_integrable {μ : Measure (screen u)} (hm : μ R ≠ ⊤)
    (hs : IsCompact s) (hR : MeasurableSet R) (hX : ContinuousOn X R)
    (hmap : MapsTo X R s) (hw : ContinuousOn W s) :
    IntegrableOn (fun y => W (X y)) R μ := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hw
  haveI : IsFiniteMeasure (μ.restrict R) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hm.lt_top⟩
  refine Integrable.of_bound ((hw.comp hX hmap).aestronglyMeasurable hR) C ?_
  filter_upwards [self_mem_ae_restrict hR] with y hy using hC _ (hmap hy)

lemma top_preimage {T : Set E} (hR : MeasurableSet R) (hX : ContinuousOn X R)
    (ht : MeasurableSet T) : MeasurableSet (R ∩ X ⁻¹' T) := by
  classical
  let Y := R.piecewise X (fun _ => (0 : E))
  have hm : Measurable Y := hX.measurable_piecewise continuousOn_const hR
  have he : R ∩ X ⁻¹' T = R ∩ Y ⁻¹' T := by
    ext y
    by_cases hy : y ∈ R <;> simp [Y, hy]
  exact he.symm ▸ hR.inter (hm ht)

-- Weighted projection for an arbitrary continuous section X of the
-- projection, with nonnegative weight W on the compact surface s.
lemma weighted_projection {N : E → E} (hu : ‖u‖ = 1)
    (hs : IsCompact s) (hm : surface u s ≠ ⊤) (hN : ContinuousOn N s)
    (hn : ∀ x ∈ s, ‖N x‖ = 1) (hp : ∀ x ∈ s, 0 ≤ inner ℝ (N x) u)
    (hf : ∀ x ∈ s, FlatAt s x (N x)) (hR : MeasurableSet R) (hX : ContinuousOn X R)
    (hmap : MapsTo X R s) (hpr : ∀ y ∈ R, proj u (X y) = y)
    (hw : ContinuousOn W s) (hw0 : ∀ x ∈ s, 0 ≤ W x) :
    (∫ y in R, W (X y) ∂shadow u) ≤ ∫ x in s, W x * inner ℝ (N x) u ∂surface u := by
  let A := fun T : Set E => R ∩ X ⁻¹' T
  have ha (T : Set E) : A T ⊆ proj u '' T :=
    fun y hy => ⟨X y, hy.2, hpr y hy.1⟩
  have hAs : A s = R := Set.Subset.antisymm inter_subset_left (fun _ hy => ⟨hy, hmap hy⟩)
  have hr : shadow u R ≠ ⊤ := measure_ne_top_of_subset (hAs ▸ ha s) (finite_shadow hs.isBounded)
  have hi := weight_integrable hr hs hR hX hmap hw
  let F := fun T : Set E => ∫ y in A T, W (X y) ∂shadow u
  suffices F s ≤ ∫ x in s, W x * inner ℝ (N x) u ∂surface u by simpa only [F, hAs] using this
  refine compact_integral_bound (F := F) hs hm (hw.mul (hN.inner continuousOn_const)) ?_ ?_ ?_
  · simp [F, A]
  · intro B C _ _ _ hC hbc
    have hd : Disjoint (A B) (A C) := Set.disjoint_left.mpr fun _ hb hc =>
      Set.disjoint_left.mp hbc hb.2 hc.2
    have he : A (B ∪ C) = A B ∪ A C := by
      simp only [A, preimage_union, inter_union_distrib_left]
    unfold F
    rw [he, setIntegral_union hd (top_preimage hR hX hC)
      (hi.mono_set inter_subset_left) (hi.mono_set inter_subset_left)]
  · intro x hx b hb
    let a := inner ℝ (N x) u
    obtain ⟨t, ht, ht'⟩ := bigger_than_one
      (f := fun t : ℝ => (W x + (t - 1)) * (a + (t - 1))) (by fun_prop) (b := b)
      (by simpa only [a, sub_self, add_zero] using hb)
    let c := W x + (t - 1)
    let k := a + (t - 1)
    have hc : W x < c := lt_add_of_pos_right _ (sub_pos.mpr ht)
    have hc' : 0 < c := (hw0 x hx).trans_lt hc
    have hk : a < k := lt_add_of_pos_right _ (sub_pos.mpr ht)
    obtain ⟨U, hU, hloc⟩ := upper_patch hu (hn x hx) (hp x hx) (hf x hx) hk
    have hw' : ∀ᶠ y in 𝓝[s] x, W y < c := (hw x hx).eventually (gt_mem_nhds hc)
    refine ⟨U ∩ {y | W y < c}, inter_mem hU hw', ?_⟩
    intro T hT hTs
    have htfin := finite_shadow (u := u) (hs.isBounded.subset hTs)
    have hb' : ∀ y ∈ A T, ‖W (X y)‖ ≤ c := by
      intro y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (hw0 _ (hmap hy.1))]
      exact (show W (X y) < c from (hT hy.2).2).le
    have hbnd := norm_setIntegral_le_of_norm_le_const (μ := shadow u)
      (f := fun y => W (X y)) (s := A T) (measure_ne_top_of_subset (ha T) htfin).lt_top hb'
    calc
      F T ≤ ‖F T‖ := le_abs_self _
      _ ≤ c * (shadow u).real (A T) := hbnd
      _ ≤ c * (shadow u).real (proj u '' T) :=
        mul_le_mul_of_nonneg_left (measureReal_mono (ha T) htfin) hc'.le
      _ ≤ c * (k * (surface u).real T) := mul_le_mul_of_nonneg_left
        (hloc T (hT.trans inter_subset_left) (measure_ne_top_of_subset hTs hm)) hc'.le
      _ ≤ b * (surface u).real T := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ht'.le measureReal_nonneg

variable {φ : E → ℝ}

lemma closed_body (hφ : Continuous φ) (hb : Bornology.IsBounded {x | φ x < 0})
    (hz : IsCompact (φ ⁻¹' {0})) : IsCompact {x | φ x ≤ 0} := by
  refine (hb.isCompact_closure.union hz).of_isClosed_subset
    (isClosed_le hφ continuous_const) ?_
  intro x hx
  exact (show φ x ≤ 0 from hx).lt_or_eq.imp (fun h => subset_closure h) id

lemma compact_zero_of_body (hφ : Continuous φ) (hk : IsCompact {x | φ x ≤ 0}) :
    IsCompact (φ ⁻¹' {0}) :=
  hk.of_isClosed_subset (isClosed_singleton.preimage hφ) fun _ hx => le_of_eq hx

lemma regular_surface (hu : ‖u‖ = 1) (hφ : ContDiff ℝ ∞ φ) (hk : IsCompact {x | φ x ≤ 0}) :
    MapsTo (Envelope.topPoint φ u) (Envelope.regular φ u)
      ((φ ⁻¹' {0}) ∩ {x | freeRay φ x u}) :=
  fun y hy => ⟨Envelope.topPoint_zero hu hφ.continuous hk hy.1,
    fun _ ht => (Envelope.above_top hu hk y ht).le⟩

lemma regular_mass (hu : ‖u‖ = 1) (hφ : ContDiff ℝ ∞ φ)
    (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0) (hk : IsCompact {x | φ x ≤ 0})
    (hm : surface u (φ ⁻¹' {0}) ≠ ⊤) :
    (shadow u).real (Envelope.regular φ u) = (shadow u).real (proj u '' {x | φ x < 0}) := by
  let T := (φ ⁻¹' {0}) ∩ {x | fderiv ℝ φ x u = 0}
  let R := Envelope.regular φ u
  have hsub : T ⊆ φ ⁻¹' {0} := inter_subset_left
  have htk : IsCompact T :=
    (compact_zero_of_body hφ.continuous hk).inter_right (isClosed_eq
      ((contDiff_infty_iff_fderiv.mp hφ).2.continuous.clm_apply continuous_const) continuous_const)
  have he (x) (hx : x ∈ T) : inner ℝ (normal φ x) u = 0 := by
    rw [normal_inner, show fderiv ℝ φ x u = 0 from hx.2, mul_zero]
  have ht := projection_upper hu htk (measure_ne_top_of_subset hsub hm)
    ((normal_continuousOn hφ hr).mono hsub) (fun x hx => normal_unit (hr x hx.1))
    (fun x hx => (he x hx).symm.le) (fun x hx => (zero_flat hφ (hr x hx.1)).mono hsub)
  have ht0 : (shadow u).real (proj u '' T) ≤ 0 := by
    refine ht.trans_eq ?_
    rw [setIntegral_congr_fun htk.measurableSet (g := fun _ => (0 : ℝ)) (fun x hx => he x hx),
      integral_zero]
  have hc : proj u '' {x | φ x < 0} ⊆ R ∪ proj u '' T := by
    intro y hy
    have hy' : y ∈ Envelope.extent φ u :=
      image_mono (show {x | φ x < 0} ⊆ {x | φ x ≤ 0} from fun x hx =>
        show φ x ≤ 0 from (show φ x < 0 from hx).le) hy
    rcases (Envelope.vertical_nonneg hu hφ hk hy').eq_or_lt with h | h
    · exact Or.inr ⟨Envelope.topPoint φ u y, ⟨Envelope.topPoint_zero hu hφ.continuous hk hy',
        h.symm⟩, Envelope.pr_add y _⟩
    · exact Or.inl ⟨hy', h⟩
  have hf := finite_shadow (u := u) (hk.isBounded.subset
    (show {x | φ x < 0} ⊆ {x | φ x ≤ 0} from fun x hx =>
      show φ x ≤ 0 from (show φ x < 0 from hx).le))
  have hR := Envelope.regular_subset hu hφ hk
  refine le_antisymm (measureReal_mono hR hf) ?_
  have hfin := measure_union_ne_top (measure_ne_top_of_subset hR hf)
    (finite_shadow (u := u) htk.isBounded)
  exact (measureReal_mono hc hfin).trans ((measureReal_union_le _ _).trans
    (add_le_of_nonpos_right ht0))

lemma weighted_exit (w : Dir E) (hφ : ContDiff ℝ ∞ φ)
    (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0) (hk : IsCompact {x | φ x ≤ 0})
    (hm : surface (w : E) (φ ⁻¹' {0}) ≠ ⊤)
    (hw : ContinuousOn W (φ ⁻¹' {0})) (hw0 : ∀ x, φ x = 0 → 0 ≤ W x) :
    (∫ y in Envelope.regular φ (w : E), W (Envelope.topPoint φ (w : E) y)
      ∂shadow (w : E)) ≤ ∫ x in φ ⁻¹' {0}, W x * rayWeight φ x w ∂surface (w : E) := by
  let u := (w : E)
  let s := (φ ⁻¹' {0}) ∩ {x | freeRay φ x u}
  have hu : ‖u‖ = 1 := dir_unit w
  have hs : s ⊆ φ ⁻¹' {0} := inter_subset_left
  have hc : IsClosed {x | freeRay φ x u} := freeRay_closed hφ.continuous continuous_id continuous_const
  have hks : IsCompact s := (compact_zero_of_body hφ.continuous hk).inter_right hc
  have hp (x) (hx : x ∈ s) : 0 ≤ inner ℝ (normal φ x) u := by
    rw [normal_inner]
    exact mul_nonneg (inv_pos.mpr (grad_pos (hr x hx.1))).le (freeRay_derivative hφ hx.1 hx.2)
  have hl := weighted_projection hu hks (measure_ne_top_of_subset hs hm)
    ((normal_continuousOn hφ hr).mono hs) (fun x hx => normal_unit (hr x hx.1)) hp
    (fun x hx => (zero_flat hφ (hr x hx.1)).mono hs)
    (Envelope.regular_open hu hφ hk).measurableSet
    (fun _ hy => (Envelope.regular_limit hu hφ hk hy).2.continuousWithinAt)
    (regular_surface hu hφ hk) (fun y _ => Envelope.pr_add y _)
    (hw.mono hs) (fun x hx => hw0 x hx.1)
  refine hl.trans_eq ?_
  have he (x : E) : W x * rayWeight φ x w = {x | freeRay φ x u}.indicator
      (fun x => W x * cosPos (normal φ x) w) x := by
    by_cases h : freeRay φ x (w : E) <;> simp [rayWeight, Set.indicator, u, h]
  simp_rw [he]
  rw [setIntegral_indicator hc.measurableSet]
  exact setIntegral_congr_fun hks.measurableSet fun x hx =>
    congrArg (W x * ·) (max_eq_left (hp x hx)).symm

end WeightedProjection

section MeanProjection

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def secondRatio (A : Set E) (u : Dir E) : ℝ :=
  average (directions (screen (u : E))) (projectionRatio (proj (u : E) '' A))

def goodSections (φ : E → ℝ) (u : E) : Prop :=
  ∀ᵐ v : Dir (screen u) ∂directions (screen u), ∀ᵐ z : screen (v : screen u) ∂volume,
    Slicing.Cuts φ u ((v : screen u) : E) ((z : screen u) : E)

lemma direction_mass (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    0 < (directions E).real univ := by
  letI : NeZero (directions E) := ⟨Measure.toSphere_ne_zero volume⟩
  exact measureReal_univ_pos

lemma direction_avg_nonneg (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (A : Set E) : 0 ≤ average (directions E) (projectionRatio A) := by
  have h := measure_smul_average (directions E) (projectionRatio A)
  rw [smul_eq_mul] at h
  apply nonneg_of_mul_nonneg_right _ (direction_mass E)
  rw [h]
  exact integral_nonneg fun _ => div_nonneg measureReal_nonneg measureReal_nonneg

lemma shadow_scale (u : E) (f : screen u → ℝ) (A : Set (screen u)) :
    (∫ x in A, f x ∂shadow u) =
      (Measure.addHaarScalarFactor (shadow u) volume : ℝ) * (∫ x in A, f x) := by
  have he := Measure.isAddLeftInvariant_eq_smul (shadow u) volume
  conv_lhs => rw [he, Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def,
    smul_eq_mul]

variable {n : ℕ} {φ : Ambient n → ℝ} {u : Ambient n}

lemma mean_continuous (hφ : ContDiff ℝ ∞ φ) (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0) :
    ContinuousOn (meanCurvature φ) (φ ⁻¹' {0}) := by
  have hd := (contDiff_infty_iff_fderiv.mp hφ).2
  have hD := (contDiff_infty_iff_fderiv.mp hd).2.continuous
  have hg : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (Ambient n)).symm.continuous.comp hd.continuous
  have ht : Continuous (fun x => ∑ i : Fin n,
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) :=
    continuous_finsetSum _ fun i _ => (hD.clm_apply continuous_const).clm_apply continuous_const
  unfold meanCurvature
  exact ((ht.mul (hg.norm.pow 2)).sub ((hD.clm_apply hg).clm_apply hg)).continuousOn.div
    (hg.norm.pow 3).continuousOn fun x hx => pow_ne_zero _ (grad_pos (hr x hx)).ne'

lemma density_fiber (d : ℕ) (hu : ‖u‖ = 1) (hd : dimP u = d + 1)
    (hφ : ContDiff ℝ ∞ φ) (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hk : IsCompact {x | φ x ≤ 0}) (y : screen u) :
    (∫ h, sectionDensity d φ u h y ∂directions (screen u)) =
      (directions (screen u)).real univ *
        (Envelope.regular φ u).indicator
          (fun z => meanCurvature φ (Envelope.topPoint φ u z) / (dimP u : ℝ)) y := by
  by_cases hy : y ∈ Envelope.regular φ u
  · simp only [sectionDensity, Envelope.density, indicator_of_mem hy]
    exact planar_average d hu hd (hr _ (Envelope.topPoint_zero hu hφ.continuous hk hy.1)) hy.2
  · simp only [sectionDensity, Envelope.density, indicator_of_notMem hy, integral_zero, mul_zero]

lemma density_sum (d : ℕ) (hu : ‖u‖ = 1) (hd : dimP u = d + 1)
    (hφ : ContDiff ℝ ∞ φ) (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hk : IsCompact {x | φ x ≤ 0}) :
    (∫ h, ∫ y, sectionDensity d φ u h y ∂volume ∂directions (screen u)) =
      (directions (screen u)).real univ *
        (∫ y in Envelope.regular φ u, meanCurvature φ (Envelope.topPoint φ u y) / (dimP u : ℝ)) := by
  rw [integral_integral_swap (sectionDensity_integrable d hu hd hφ hr hk)]
  simp_rw [density_fiber d hu hd hφ hr hk]
  rw [integral_const_mul, integral_indicator (Envelope.regular_open hu hφ hk).measurableSet]

lemma curvature_projection (d : ℕ) (w : Dir (Ambient n)) (hd : dimP (w : Ambient n) = d + 1)
    (hφ : ContDiff ℝ ∞ φ) (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hk : IsCompact {x | φ x ≤ 0}) (hgood : goodSections φ (w : Ambient n)) :
    let u := (w : Ambient n)
    (shadow u).real (Metric.ball 0 1) * secondRatio {x | φ x < 0} w ≤
      ∫ y in Envelope.regular φ u, meanCurvature φ (Envelope.topPoint φ u y) / (dimP u : ℝ)
        ∂shadow u := by
  intro u
  let A := {x | φ x < 0}
  let D := proj u '' A
  let ρ := directions (screen u)
  have hu : ‖u‖ = 1 := dir_unit w
  letI : Nontrivial (screen u) := Module.nontrivial_of_finrank_eq_succ hd
  have hi := sectionDensity_integrable d hu hd hφ hr hk
  have hlow : (∫ h, ballMass (screen u) * projectionRatio D h ∂ρ) ≤
      ∫ h, ∫ y, sectionDensity d φ u h y ∂volume ∂ρ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun h =>
      mul_nonneg (ballMass_pos _).le
        (show 0 ≤ projectionRatio D h from div_nonneg measureReal_nonneg measureReal_nonneg))
      hi.integral_prod_left ?_
    filter_upwards [hgood, hi.prod_right_ae] with v hv hvi
    have hdim : dimP (v : screen u) = d := Nat.add_right_cancel
      ((dimP_add_one (dir_unit v)).trans hd)
    exact density_line_bound d hu hφ hk v hdim hvi hv
  have havg := measure_smul_average ρ (projectionRatio D)
  rw [smul_eq_mul] at havg
  rw [integral_const_mul, ← havg, mul_left_comm, density_sum d hu hd hφ hr hk] at hlow
  have hb := le_of_mul_le_mul_left hlow (direction_mass (screen u))
  rw [shadow_scale, haar_real_open (shadow u) Metric.isOpen_ball, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (NNReal.coe_nonneg _)

def shifted (φ : Ambient n → ℝ) (m c : ℝ) (x : Ambient n) := meanCurvature φ x / m + c

lemma shifted_continuous (hφ : ContDiff ℝ ∞ φ) (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (m c : ℝ) : ContinuousOn (shifted φ m c) (φ ⁻¹' {0}) :=
  ((mean_continuous hφ hr).div_const m).add continuousOn_const

lemma shifted_shadow (d : ℕ) (w : Dir (Ambient n)) (hd : dimP (w : Ambient n) = d + 1)
    (hφ : ContDiff ℝ ∞ φ) (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hk : IsCompact {x | φ x ≤ 0}) (hgood : goodSections φ (w : Ambient n))
    (hm : surface (w : Ambient n) (φ ⁻¹' {0}) ≠ ⊤) (c : ℝ) :
    let u := (w : Ambient n)
    let A := {x | φ x < 0}
    (shadow u).real (Metric.ball 0 1) * (secondRatio A w + c * projectionRatio A w) ≤
      ∫ y in Envelope.regular φ u, shifted φ (dimP u) c (Envelope.topPoint φ u y)
        ∂shadow u := by
  intro u A
  let R := Envelope.regular φ u
  let X := Envelope.topPoint φ u
  have hu : ‖u‖ = 1 := dir_unit w
  have hR : shadow u R ≠ ⊤ :=
    measure_ne_top_of_subset (show R ⊆ Envelope.extent φ u from fun _ h => h.1)
      (Envelope.compact_extent hk u).measure_lt_top.ne
  have hi : IntegrableOn (fun y => meanCurvature φ (X y) / (dimP u : ℝ)) R (shadow u) :=
    weight_integrable (W := fun x => meanCurvature φ x / (dimP u : ℝ)) (X := X)
      hR (compact_zero_of_body hφ.continuous hk) (Envelope.regular_open hu hφ hk).measurableSet
      (fun _ hy => (Envelope.regular_limit hu hφ hk hy).2.continuousWithinAt)
      (fun _ hy => Envelope.topPoint_zero hu hφ.continuous hk hy.1)
      ((mean_continuous hφ hr).div_const _)
  have hi' : IntegrableOn (fun _ => c) R (shadow u) := integrableOn_const hR
  have ho : IsOpen A := isOpen_lt hφ.continuous continuous_const
  unfold shifted
  rw [integral_add hi hi', setIntegral_const, smul_eq_mul, regular_mass hu hφ hr hk hm,
    mul_add, mul_left_comm _ c, ratio_shadow ho w, mul_comm c]
  exact add_le_add (curvature_projection d w hd hφ hr hk hgood) le_rfl

lemma shifted_flux (d : ℕ) (w : Dir (Ambient n)) (hd : dimP (w : Ambient n) = d + 1)
    (hφ : ContDiff ℝ ∞ φ) (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hk : IsCompact {x | φ x ≤ 0}) (hgood : goodSections φ (w : Ambient n))
    {m c : ℝ} (hmd : (dimP (w : Ambient n) : ℝ) = m)
    (hm : μH[m] (φ ⁻¹' {0}) ≠ ⊤) (hm' : μH[m] (Metric.sphere (0 : Ambient n) 1) ≠ ⊤)
    (hc : 0 ≤ c) (hw0 : ∀ x, φ x = 0 → 0 ≤ shifted φ m c x) :
    let A := {x | φ x < 0}
    sphereFlux m w * (secondRatio A w + c * projectionRatio A w) ≤
      ∫ x in φ ⁻¹' {0}, shifted φ m c x * rayWeight φ x w ∂μH[m] := by
  intro A
  subst m
  letI : Nontrivial (screen (w : Ambient n)) := Module.nontrivial_of_finrank_eq_succ hd
  have hB : 0 ≤ secondRatio A w := direction_avg_nonneg (screen (w : Ambient n)) _
  have hP : 0 ≤ projectionRatio A w := div_nonneg measureReal_nonneg measureReal_nonneg
  exact (mul_le_mul_of_nonneg_right (sphere_calibration (dir_unit w) hm')
    (add_nonneg hB (mul_nonneg hc hP))).trans
    ((shifted_shadow d w hd hφ hr hk hgood hm c).trans
      (weighted_exit w hφ hr hk hm (shifted_continuous hφ hr _ c) hw0))

end MeanProjection

section OuterIntegration

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {φ W : E → ℝ}

def weightedRay (φ W : E → ℝ) (x : E) (u : Dir E) : ℝ := W x * rayWeight φ x u

lemma ray_upper (v : Dir E) (hφ : Continuous φ) {x : E} (hr : fderiv ℝ φ x ≠ 0) :
    (∫ u, rayWeight φ x u ∂directions E) ≤ cosMass (v : E) := by
  rw [rayWeight_mass hφ, ← cosMass_eq ((normal_unit hr).trans (dir_unit v).symm)]
  exact setIntegral_le_integral (dir_integrable (cosPos_cont _))
    (ae_of_all _ fun _ => le_max_right _ _)

lemma weighted_avg_le {m : ℝ} (v : Dir E)
    (hφ : ContDiff ℝ ∞ φ) (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hk : IsCompact (φ ⁻¹' {0})) (hm : μH[m] (φ ⁻¹' {0}) ≠ ⊤)
    (hs : μH[m] (Metric.sphere (0 : E) 1) ≠ ⊤)
    (hw : ContinuousOn W (φ ⁻¹' {0})) (hw0 : ∀ x, φ x = 0 → 0 ≤ W x)
    {F : Dir E → ℝ} (hi : Integrable F (directions E))
    (hl : ∀ᵐ u ∂directions E, sphereFlux m u * F u ≤
      ∫ x in φ ⁻¹' {0}, W x * rayWeight φ x u ∂μH[m]) :
    (μH[m] : Measure E).real (Metric.sphere (0 : E) 1) * average (directions E) F ≤
      ∫ x in φ ⁻¹' {0}, W x ∂μH[m] := by
  let Z := φ ⁻¹' {0}
  let μ := (μH[m] : Measure E).restrict Z
  let ρ := directions E
  haveI : IsFiniteMeasure μ := ⟨by
    rw [show μ = (μH[m] : Measure E).restrict Z from rfl, Measure.restrict_apply_univ]
    exact hm.lt_top⟩
  have hW : Integrable W μ :=
    hw.integrableOn_of_subset_isCompact hk hk.measurableSet Subset.rfl hm
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hw
  have hI : Integrable (Function.uncurry (weightedRay φ W)) (μ.prod ρ) := by
    refine (rayWeight_integrable hφ hr hk hm).bdd_mul (c := C)
      (hW.comp_fst ρ).aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := ρ)).ae
      (self_mem_ae_restrict (μ := μH[m]) hk.measurableSet)] with z hz using hC _ hz
  have hlow : sphereFlux m v * (∫ u, F u ∂ρ) ≤
      ∫ u, ∫ x, weightedRay φ W x u ∂μ ∂ρ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hi.const_mul _) hI.integral_prod_right ?_
    filter_upwards [hl] with u h
    rw [sphereFlux_eq m v u]
    exact h
  have hup : (∫ x, ∫ u, weightedRay φ W x u ∂ρ ∂μ) ≤
      (∫ x, W x ∂μ) * cosMass (v : E) := by
    rw [← integral_mul_const]
    refine integral_mono_ae hI.integral_prod_left (hW.mul_const _) ?_
    filter_upwards [self_mem_ae_restrict (μ := μH[m]) hk.measurableSet] with x hx
    change (∫ u, W x * rayWeight φ x u ∂ρ) ≤ W x * cosMass (v : E)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (ray_upper v hφ.continuous (hr x hx)) (hw0 x hx)
  rw [integral_integral_swap hI] at hup
  have havg := measure_smul_average ρ F
  rw [smul_eq_mul] at havg
  apply le_of_mul_le_mul_right _ (cosMass_pos (dir_unit v))
  rw [mul_right_comm, ← sphere_balance m v hs, mul_comm _ (sphereFlux m v), mul_assoc, havg]
  exact hlow.trans hup

end OuterIntegration

-- Only the normalized shadows enter here. A measurable lower function is
-- sufficient. This avoids extra measurability assumptions on a nested
-- family of measures on different subspaces.
def ShadowBound : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A : Set (Ambient n), IsOpen A → Bornology.IsBounded A →
    A.Nonempty → volume A = volume (Metric.ball (0 : Ambient n) 1) → ∀ c : ℝ, 0 ≤ c →
    ∃ F : Dir (Ambient n) → ℝ, Integrable F (directions (Ambient n)) ∧
      1 + c ≤ average (directions (Ambient n)) F ∧
      ∀ᵐ u ∂directions (Ambient n), F u ≤ secondRatio A u + c * projectionRatio A u


-- Reuse the local contact, surface finiteness and scalar supporting-line
-- arguments of the filed R2 by @Qwert-ly. The statement is by @deepqntm.
-- The section method is due to @yxchen-leo.
namespace Baseline

section Contact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- If the second derivative were negative there would be a local maximum too.
lemma second_nonneg_at_min {f g : ℝ → ℝ} {b : ℝ}
    (hm : IsLocalMin f 0) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : HasDerivAt g b 0) : 0 ≤ b := by
  have hfg : deriv f = g := funext fun t => (hf t).deriv
  have hdd : deriv (deriv f) 0 = b := by rw [hfg, hg.deriv]
  by_contra! hb
  have hM : IsLocalMax f 0 :=
    isLocalMax_of_deriv_deriv_neg (hdd.trans_lt hb) hm.deriv_eq_zero (hf 0).continuousAt
  have hlo : ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t := hm
  have hhi : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 := hM
  have he : f =ᶠ[𝓝 (0 : ℝ)] (fun _ => f 0) := by
    filter_upwards [hlo, hhi] with t ht ht' using le_antisymm ht' ht
  have hz : deriv (deriv f) 0 = 0 := by
    rw [he.deriv.deriv_eq]
    simp
  exact hb.ne (hdd.symm.trans hz)

-- A strict quadratic displacement towards the center puts the arc in the ball.
lemma inside_arc {φ : E → ℝ} {x d v : E} {r a : ℝ}
    (hx : φ x = 0) (hr : 0 < r) (hd : ‖d‖ = r)
    (hb : ∀ y ∈ Metric.ball (x + d) r, 0 ≤ φ y)
    (hv : inner ℝ d v = 0) (ha : ‖v‖ ^ 2 / (2 * r ^ 2) < a) :
    IsLocalMin (fun t : ℝ => φ (x + t • v + (t ^ 2 * a) • d)) 0 := by
  have hgap : ‖v‖ ^ 2 < 2 * a * r ^ 2 := by
    linarith only [(div_lt_iff₀ (by positivity : 0 < 2 * r ^ 2)).mp ha]
  have hc : Continuous (fun t : ℝ => t ^ 2 * a ^ 2 * r ^ 2 + ‖v‖ ^ 2) := by fun_prop
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 2 * a ^ 2 * r ^ 2 + ‖v‖ ^ 2 < 2 * a * r ^ 2 :=
    (hc.tendsto 0).eventually (eventually_lt_nhds (by simpa using hgap))
  change ∀ᶠ t in 𝓝 (0 : ℝ),
    φ (x + (0 : ℝ) • v + ((0 : ℝ) ^ 2 * a) • d) ≤ φ (x + t • v + (t ^ 2 * a) • d)
  filter_upwards [hnear] with t ht
  by_cases h0 : t = 0
  · subst t
    exact le_rfl
  have he0 : x + (0 : ℝ) • v + ((0 : ℝ) ^ 2 * a) • d = x := by simp
  rw [he0, hx]
  apply hb
  rw [Metric.mem_ball, dist_eq_norm_sub]
  have he : x + t • v + (t ^ 2 * a) • d - (x + d) =
      (t ^ 2 * a - 1) • d + t • v := by
    rw [sub_smul, one_smul]
    abel
  rw [he]
  have hs : ‖(t ^ 2 * a - 1) • d + t • v‖ ^ 2 < r ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hv]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hd]
    linarith only [mul_lt_mul_of_pos_left ht (sq_pos_of_ne_zero h0)]
  exact lt_of_not_ge fun h => hs.not_ge (pow_le_pow_left₀ hr.le h 2)

lemma arc_contact {φ : E → ℝ} {x d v : E} {r a : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hx : φ x = 0) (hr : 0 < r) (hd : ‖d‖ = r)
    (hb : ∀ y ∈ Metric.ball (x + d) r, 0 ≤ φ y)
    (hv : inner ℝ d v = 0) (ha : ‖v‖ ^ 2 / (2 * r ^ 2) < a) :
    fderiv ℝ φ x v = 0 ∧
      0 ≤ fderiv ℝ (fderiv ℝ φ) x v v + 2 * a * fderiv ℝ φ x d := by
  let q := fun t : ℝ => x + t • v + (t ^ 2 * a) • d
  let u := fun t : ℝ => v + (2 * t * a) • d
  have hq (t : ℝ) : HasDerivAt q (u t) t := by
    have h₁ : HasDerivAt (fun z : ℝ => x + z • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    have h₂ : HasDerivAt (fun z : ℝ => z ^ 2 * a) (2 * t * a) t := by
      simpa using ((hasDerivAt_id' t).fun_pow 2).mul_const a
    exact h₁.add (h₂.smul_const d)
  have hu : HasDerivAt u ((2 * a) • d) 0 := by
    have h : HasDerivAt (fun z : ℝ => 2 * z * a) (2 * a) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const a
    exact (h.smul_const d).const_add v
  have hmin : IsLocalMin (φ ∘ q) 0 := inside_arc hx hr hd hb hv ha
  obtain ⟨h₁, h₂⟩ := contDiff_infty_iff_fderiv.mp hφ
  have hcomp (t : ℝ) : HasDerivAt (φ ∘ q) (fderiv ℝ φ (q t) (u t)) t :=
    (h₁ (q t)).hasFDerivAt.comp_hasDerivAt t (hq t)
  have hD := ((contDiff_infty_iff_fderiv.mp h₂).1 (q 0)).hasFDerivAt.comp_hasDerivAt 0 (hq 0)
  constructor
  · simpa [q, u] using hmin.hasDerivAt_eq_zero (hcomp 0)
  · simpa [Function.comp_def, q, u, map_smul, smul_eq_mul] using
      second_nonneg_at_min hmin hcomp (hD.clm_apply hu)

-- The radial direction is determined by first contact, without a chart of the level set.
lemma tangent_orthogonal {L : E →L[ℝ] ℝ} {d v : E}
    (hL : L ≠ 0) (hd : 0 < ‖d‖)
    (h : ∀ w, inner ℝ d w = 0 → L w = 0) (hv : L v = 0) :
    inner ℝ d v = 0 := by
  have he (w : E) : ‖d‖ ^ 2 * L w = inner ℝ d w * L d := by
    have hw := h ((‖d‖ ^ 2) • w - inner ℝ d w • d) (by
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring)
    simpa only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] using hw
  have hnd : L d ≠ 0 := by
    intro hz
    apply hL
    apply ContinuousLinearMap.ext
    intro w
    have ht := he w
    rw [hz, mul_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ hd.ne')
  have ht := (he v).symm
  rw [hv, mul_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_right hnd

lemma regular_gradient [CompleteSpace E] {φ : E → ℝ} {x : E}
    (h : fderiv ℝ φ x ≠ 0) : gradient φ x ≠ 0 := by
  intro hz
  apply h
  rw [← toDual_gradient, hz, map_zero]

lemma tangent_curvature_lower [CompleteSpace E] {φ : E → ℝ} {x v : E} {r : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hx : φ x = 0) (hreg : fderiv ℝ φ x ≠ 0)
    (hr : 0 < r) (hball : ∃ c, dist c x = r ∧ ∀ y ∈ Metric.ball c r, 0 ≤ φ y)
    (hv : fderiv ℝ φ x v = 0) :
    -(‖v‖ ^ 2 / r) ≤ fderiv ℝ (fderiv ℝ φ) x v v / ‖gradient φ x‖ := by
  obtain ⟨c, hc, hb⟩ := hball
  let d := c - x
  have hd : ‖d‖ = r := by simpa only [dist_eq_norm_sub] using hc
  have he : x + d = c := by
    dsimp [d]
    abel
  rw [← he] at hb
  have ht : inner ℝ d v = 0 := by
    refine tangent_orthogonal hreg (hr.trans_eq hd.symm) ?_ hv
    intro w hw
    exact (arc_contact hφ hx hr hd hb hw (lt_add_one _)).1
  let b := ‖v‖ ^ 2 / (2 * r ^ 2)
  let F := fun a : ℝ => fderiv ℝ (fderiv ℝ φ) x v v + 2 * a * fderiv ℝ φ x d
  have hF : Continuous F := by
    unfold F
    fun_prop
  have hlim : 0 ≤ F b := by
    apply ge_of_tendsto (hF.continuousWithinAt (s := Set.Ioi b) (x := b))
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (arc_contact hφ hx hr hd hb ht ha).2
  have hub : fderiv ℝ φ x d ≤ ‖gradient φ x‖ * r := by
    simpa only [inner_gradient_left, hd] using real_inner_le_norm (gradient φ x) d
  have hb0 : 0 ≤ b := by
    unfold b
    positivity
  have hu : 2 * b * fderiv ℝ φ x d ≤ ‖v‖ ^ 2 / r * ‖gradient φ x‖ := by
    refine (mul_le_mul_of_nonneg_left hub (by positivity : 0 ≤ 2 * b)).trans_eq ?_
    unfold b
    field_simp <;> ring
  rw [le_div_iff₀ (norm_pos_iff.mpr (regular_gradient hreg))]
  unfold F at hlim
  linarith only [hlim, hu]

end Contact

section Trace

variable {n : ℕ}

-- The projected coordinate vectors need not be linearly independent.
-- Contracting a bilinear form against them removes exactly one normal term.
lemma frame_trace {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0)
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let p := fun i : Fin n => e i - (g i / ‖g‖ ^ 2) • g
    (∑ i, B (p i) (p i)) = (∑ i, B (e i) (e i)) - B g g / ‖g‖ ^ 2 := by
  intro e p
  have he : ∑ i, g i • e i = g := e.sum_repr g
  have hne : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hg)
  have hp : ∑ i, g i • p i = 0 := by
    calc
      _ = (∑ i, g i • e i) - (∑ i, g i ^ 2 / ‖g‖ ^ 2) • g := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [p]
        rw [smul_sub, smul_smul, ← mul_div_assoc, ← pow_two]
      _ = 0 := by
        rw [he, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq, div_self hne,
          one_smul, sub_self]
  have act (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (i : Fin n) :
      L (p i) = L (e i) - g i * L g / ‖g‖ ^ 2 := by
    dsimp only [p]
    rw [map_sub, map_smul, smul_eq_mul, div_mul_eq_mul_div]
  have contract (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (v : Fin n → EuclideanSpace ℝ (Fin n)) :
      (∑ i, g i * L (v i) / ‖g‖ ^ 2) = L (∑ i, g i • v i) / ‖g‖ ^ 2 := by
    rw [map_sum, Finset.sum_div]
    simp only [map_smul, smul_eq_mul]
  calc
    _ = (∑ i, B (e i) (e i)) - (∑ i, g i * B.flip g (e i) / ‖g‖ ^ 2) -
        (∑ i, g i * B g (p i) / ‖g‖ ^ 2) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        _ = B (e i) (p i) - g i * B g (p i) / ‖g‖ ^ 2 := act (B.flip (p i)) i
        _ = _ := congrArg (fun a => a - g i * B g (p i) / ‖g‖ ^ 2) (act (B (e i)) i)
    _ = _ := by
      rw [contract (B.flip g) e, contract (B g) p, he, hp, map_zero, zero_div,
        sub_zero, ContinuousLinearMap.flip_apply]

lemma trace_curvature {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : fderiv ℝ φ x ≠ 0) :
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let p := fun i : Fin n => e i - (gradient φ x i / ‖gradient φ x‖ ^ 2) • gradient φ x
    (∑ i, fderiv ℝ (fderiv ℝ φ) x (p i) (p i)) / ‖gradient φ x‖ =
      meanCurvature φ x := by
  intro e p
  let B := fderiv ℝ (fderiv ℝ φ) x
  have ht : (∑ i, B (p i) (p i)) =
      (∑ i, B (e i) (e i)) - B (gradient φ x) (gradient φ x) / ‖gradient φ x‖ ^ 2 :=
    frame_trace (regular_gradient h) B
  have hg := norm_ne_zero_iff.mpr (regular_gradient h)
  change (∑ i, B (p i) (p i)) / ‖gradient φ x‖ = _
  rw [ht]
  unfold meanCurvature
  simp only [B, e, EuclideanSpace.basisFun_apply]
  field_simp <;> ring

-- An unconditional consequence, useful even without any projection inequality.
lemma shifted_curvature_nonneg {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hx : φ x = 0) (hreg : fderiv ℝ φ x ≠ 0) (hr : 0 < r)
    (hball : ∃ c, dist c x = r ∧ ∀ y ∈ Metric.ball c r, 0 ≤ φ y) :
    0 ≤ meanCurvature φ x + ((n : ℝ) - 1) / r := by
  let g := gradient φ x
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let p := fun i : Fin n => e i - (g i / ‖g‖ ^ 2) • g
  have hg : g ≠ 0 := regular_gradient hreg
  have hne : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hg)
  have htan (i : Fin n) : fderiv ℝ φ x (p i) = 0 := by
    rw [← inner_gradient_left]
    change inner ℝ g (e i - (g i / ‖g‖ ^ 2) • g) = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hne]
    exact sub_eq_zero.mpr (EuclideanSpace.inner_basisFun_real (Fin n) g i)
  have hnorm : (∑ i, ‖p i‖ ^ 2) = (n : ℝ) - 1 := by
    have ht : (∑ i, inner ℝ (p i) (p i)) =
        (∑ i, inner ℝ (e i) (e i)) - inner ℝ g g / ‖g‖ ^ 2 :=
      frame_trace hg (innerSL ℝ)
    simpa only [real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one, one_pow,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self hne] using ht
  have hsum : (∑ i : Fin n, -(‖p i‖ ^ 2 / r)) ≤
      ∑ i : Fin n, fderiv ℝ (fderiv ℝ φ) x (p i) (p i) / ‖gradient φ x‖ :=
    Finset.sum_le_sum fun i _ => tangent_curvature_lower hφ hx hreg hr hball (htan i)
  have ht : (∑ i, fderiv ℝ (fderiv ℝ φ) x (p i) (p i)) / ‖gradient φ x‖ =
      meanCurvature φ x := trace_curvature hreg
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_div, hnorm, ht] at hsum
  linarith only [hsum]

end Trace

section Surface

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma compact_level {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hreg : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hbd : Bornology.IsBounded {x | φ x < 0}) : IsCompact (φ ⁻¹' {0}) := by
  refine hbd.isCompact_closure.of_isClosed_subset
    (isClosed_singleton.preimage hφ.continuous) ?_
  intro x hx
  change φ x = 0 at hx
  rw [mem_closure_iff_frequently]
  by_contra hn
  have hm : IsLocalMin φ x := by
    change ∀ᶠ y in 𝓝 x, φ x ≤ φ y
    rw [hx]
    exact (not_frequently.mp hn).mono fun y hy => le_of_not_gt hy
  exact hreg x hx hm.fderiv_eq_zero

lemma large_projection {g z : E} (hg : g ≠ 0)
    (h : |inner ℝ g z| ≤ ‖g‖ / 2 * ‖z‖) :
    ‖z‖ ≤ 2 * ‖(ℝ ∙ g)ᗮ.orthogonalProjectionOnto z‖ := by
  have hp := norm_pos_iff.mpr hg
  have hc : ‖(ℝ ∙ g).starProjection z‖ ≤ ‖z‖ / 2 := by
    rw [Submodule.starProjection_singleton ℝ, norm_smul, Real.norm_eq_abs]
    change |inner ℝ g z / ‖g‖ ^ 2| * ‖g‖ ≤ ‖z‖ / 2
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖g‖)]
    calc
      _ = |inner ℝ g z| / ‖g‖ := by field_simp <;> ring
      _ ≤ _ := (div_le_iff₀ hp).mpr (by linarith only [h])
  change ‖z‖ ≤ 2 * ‖(ℝ ∙ g)ᗮ.starProjection z‖
  rw [Submodule.starProjection_orthogonal_val]
  linarith only [hc, norm_sub_norm_le z ((ℝ ∙ g).starProjection z)]

lemma finite_projected_patch (K : Submodule ℝ E) {s : Set E}
    (hs : Bornology.IsBounded s)
    (h : ∀ y ∈ s, ∀ z ∈ s, ‖y - z‖ ≤ 2 * ‖K.orthogonalProjectionOnto (y - z)‖) :
    μH[(Module.finrank ℝ K : ℝ)] s < ⊤ := by
  let P : s → K := fun y => K.orthogonalProjectionOnto (y : E)
  have hP : AntilipschitzWith 2 P := by
    apply AntilipschitzWith.of_le_mul_dist
    intro y z
    change dist (y : E) (z : E) ≤ ((2 : ℝ≥0) : ℝ) *
      dist (K.orthogonalProjectionOnto (y : E)) (K.orthogonalProjectionOnto (z : E))
    rw [dist_eq_norm_sub, dist_eq_norm_sub, ← map_sub K.orthogonalProjectionOnto]
    simpa using h y y.property z z.property
  have hd : 0 ≤ (Module.finrank ℝ K : ℝ) := Nat.cast_nonneg _
  have he := (isometry_subtype_coe (s := s)).hausdorffMeasure_image (Or.inl hd) Set.univ
  rw [Set.image_univ, Subtype.range_coe] at he
  rw [he]
  refine (hP.le_hausdorffMeasure_image hd Set.univ).trans_lt
    (ENNReal.mul_lt_top ?_ ?_)
  · rw [ENNReal.rpow_natCast]
    exact ENNReal.pow_lt_top ENNReal.coe_lt_top
  · have hsub : P '' Set.univ ⊆ K.orthogonalProjectionOnto '' s := by
      rintro _ ⟨y, _, rfl⟩
      exact ⟨y, y.property, rfl⟩
    exact (measure_mono hsub).trans_lt
      (K.lipschitzWith_orthogonalProjectionOnto.isBounded_image hs).measure_lt_top

lemma hyperplane_dimension {u : E} (hu : u ≠ 0) :
    Module.finrank ℝ (ℝ ∙ u)ᗮ + 1 = Module.finrank ℝ E := by
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu, add_comm] at h
  exact h

-- Use the strong derivative on a whole neighborhood, so the chord estimate is
-- uniform over all pairs of points in the patch.
lemma finite_level {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hreg : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0) (hk : IsCompact (φ ⁻¹' {0})) :
    μH[(Module.finrank ℝ E : ℝ) - 1] (φ ⁻¹' {0}) < ⊤ := by
  apply hk.measure_lt_top_of_nhdsWithin
  intro x hx
  have hg := regular_gradient (hreg x hx)
  let c : ℝ≥0 := ⟨‖gradient φ x‖ / 2, by positivity⟩
  have hc : 0 < c := show (0 : ℝ) < ‖gradient φ x‖ / 2 from
    half_pos (norm_pos_iff.mpr hg)
  have hd : HasStrictFDerivAt φ (fderiv ℝ φ x) x := hφ.hasStrictFDerivAt (by simp)
  obtain ⟨U, hU, happrox⟩ := hd.approximates_deriv_on_nhds (Or.inr hc)
  refine ⟨(φ ⁻¹' {0}) ∩ U, inter_mem_nhdsWithin _ hU, ?_⟩
  have ed : (Module.finrank ℝ E : ℝ) - 1 =
      (Module.finrank ℝ (ℝ ∙ gradient φ x)ᗮ : ℝ) := by
    rw [← hyperplane_dimension hg, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [ed]
  refine finite_projected_patch (ℝ ∙ gradient φ x)ᗮ
    (hk.isBounded.subset Set.inter_subset_left) ?_
  rintro y ⟨hy, hyU⟩ z ⟨hz, hzU⟩
  change φ y = 0 at hy
  change φ z = 0 at hz
  apply large_projection hg
  rw [inner_gradient_left]
  have hh := happrox y hyU z hzU
  rw [hy, hz, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs] at hh
  exact hh

end Surface
section Averages

-- Two supporting lines are enough. No Jensen step for a concave positive power.
lemma reciprocal_support {x : ℝ} (hx : 0 < x) : 2 ≤ x + x⁻¹ := by
  refine le_of_mul_le_mul_left ?_ hx
  linarith only [sq_nonneg (x - 1), mul_inv_cancel₀ hx.ne']

lemma inverse_support {x : ℝ} (hx : 0 < x) (j : ℕ) :
    (j : ℝ) + 1 ≤ j * x + x⁻¹ ^ j := by
  have h := one_add_mul_sub_le_pow (show -1 ≤ x⁻¹ by linarith [inv_pos.mpr hx]) j
  have h' := mul_le_mul_of_nonneg_left (reciprocal_support hx) (by positivity : 0 ≤ (j : ℝ))
  linarith only [h, h']

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]

lemma average_support {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {a b : ℝ} (h : ∀ x, a + b ≤ a * f x + b * g x) :
    a + b ≤ a * average μ f + b * average μ g := by
  have hint := integral_mono (μ := μ) (integrable_const (a + b))
    ((hf.const_mul a).fun_add (hg.const_mul b)) h
  rw [integral_const, integral_add (hf.const_mul a) (hg.const_mul b),
    integral_const_mul, integral_const_mul, smul_eq_mul] at hint
  refine le_of_mul_le_mul_left ?_ (measureReal_univ_pos (μ := μ))
  rw [mul_add (μ.real Set.univ) (a * _) (b * _),
    mul_left_comm (μ.real Set.univ) a, mul_left_comm (μ.real Set.univ) b]
  have hf' := measure_smul_average μ f
  have hg' := measure_smul_average μ g
  rw [smul_eq_mul] at hf' hg'
  rw [hf', hg']
  exact hint

lemma average_of_inverse_bound {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hm : average μ g ≤ 1)
    (h : ∀ x, a + b ≤ a * f x + b * g x) :
    1 ≤ average μ f := by
  refine le_of_mul_le_mul_left ?_ ha
  linarith only [average_support hf hg h, mul_le_mul_of_nonneg_left hm hb]

end Averages

section Shadows

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {A : Set E}

lemma unit_volume_positive (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    0 < volume.real (Metric.ball (0 : E) 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
    measure_ball_ne_top

lemma image_open (K : Submodule ℝ E) (ho : IsOpen A) :
    IsOpen (K.orthogonalProjectionOnto '' A) := by
  have hs : Function.Surjective K.orthogonalProjectionOnto :=
    fun y => ⟨(y : E), Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  exact K.orthogonalProjectionOnto.isOpenMap hs A ho

lemma projection_positive (ho : IsOpen A) (hb : Bornology.IsBounded A)
    (ha : A.Nonempty) (K : Submodule ℝ E) :
    0 < volume.real (K.orthogonalProjectionOnto '' A) / volume.real (Metric.ball (0 : K) 1) :=
  div_pos (ENNReal.toReal_pos ((image_open K ho).measure_pos volume (ha.image _)).ne'
    (K.lipschitzWith_orthogonalProjectionOnto.isBounded_image hb).measure_lt_top.ne)
    (unit_volume_positive K)

end Shadows
end Baseline

section Conditional

lemma lower_average {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {P Q : α → ℝ} (hP : Integrable P μ) (hQ : Integrable Q μ)
    (hp : 1 ≤ average μ P) (hq : 1 ≤ average μ Q) {c : ℝ} (hc : 0 ≤ c) :
    1 + c ≤ average μ (fun x => Q x + c * P x) := by
  have he : average μ (fun x => Q x + c * P x) = average μ Q + c * average μ P := by
    rw [average_eq, average_eq, average_eq, integral_add hQ (hP.const_mul c), integral_const_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [he]
  exact add_le_add hq (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hc)

lemma average_curvature_bound (hs : ShadowBound) {n : ℕ} (hn : 2 ≤ n)
    {φ : Ambient n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hr : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hb : Bornology.IsBounded {x | φ x < 0})
    (hv : volume {x | φ x < 0} = volume (Metric.ball (0 : Ambient n) 1))
    {c : ℝ} (hc : 0 ≤ c) (hw0 : ∀ x, φ x = 0 → 0 ≤ shifted φ ((n : ℝ) - 1) c x) :
    (μH[(n : ℝ) - 1] : Measure (Ambient n)).real (Metric.sphere 0 1) * (1 + c) ≤
      ∫ x in φ ⁻¹' {0}, shifted φ ((n : ℝ) - 1) c x ∂μH[(n : ℝ) - 1] := by
  let E := Ambient n
  let m := (n : ℝ) - 1
  let Z := φ ⁻¹' {0}
  let S := Metric.sphere (0 : E) 1
  have hk := Baseline.compact_level hφ hr hb
  have hfin : μH[m] Z ≠ ⊤ := by
    simpa only [m, Z, finrank_euclideanSpace_fin] using (Baseline.finite_level hφ hr hk).ne
  by_cases hS : μH[m] S = ⊤
  · change (μH[m] : Measure E).real S * (1 + c) ≤ _
    rw [measureReal_def, hS, ENNReal.toReal_top, zero_mul]
    exact integral_nonneg_of_ae ((ae_restrict_iff' hk.measurableSet).mpr
      (ae_of_all _ fun x hx => hw0 x hx))
  letI : Nontrivial E := Module.nontrivial_of_finrank_eq_succ
    (show Module.finrank ℝ E = (n - 1) + 1 by
      rw [finrank_euclideanSpace_fin, Nat.sub_add_cancel (by omega : 1 ≤ n)])
  obtain ⟨v, hv'⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).mpr zero_le_one
  have ho : IsOpen {x | φ x < 0} := isOpen_lt hφ.continuous continuous_const
  have ha : {x | φ x < 0}.Nonempty := by
    apply nonempty_of_measure_ne_zero (μ := volume)
    rw [hv]
    exact (Metric.measure_ball_pos volume (0 : E) zero_lt_one).ne'
  obtain ⟨F, hi, hl, hF⟩ := hs n hn _ ho hb ha hv c hc
  refine (mul_le_mul_of_nonneg_left hl measureReal_nonneg).trans
    (weighted_avg_le ⟨v, hv'⟩ hφ hr hk hfin hS (shifted_continuous hφ hr m c) hw0 hi ?_)
  have hf : μH[(Module.finrank ℝ E : ℝ) - 1] Z ≠ ⊤ := by
    rw [finrank_euclideanSpace_fin]
    exact hfin
  filter_upwards [hF, Slicing.generic_sections hφ hr hf] with u hu hgood
  have he : dimP (u : E) + 1 = n := by
    exact (dimP_add_one (dir_unit u)).trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  have hd : dimP (u : E) = n - 2 + 1 := by omega
  have hmd : (dimP (u : E) : ℝ) = m := by
    have h' : (dimP (u : E) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast he
    unfold m
    linarith only [h']
  have hsp : 0 ≤ sphereFlux m u := integral_nonneg fun x => le_max_right _ _
  exact (mul_le_mul_of_nonneg_left hu hsp).trans
    (shifted_flux (n - 2) u hd hφ hr (closed_body hφ.continuous hb hk) hgood hmd
      hfin hS hc hw0)

-- The following is a conditional result. The input concerns arbitrary
-- bounded open sets and has no smoothness or curvature hypotheses.
theorem from_shadows (hs : ShadowBound) (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : 0 < r)
    (φ : Ambient n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hreg : ∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hb : Bornology.IsBounded {x | φ x < 0})
    (hv : volume {x | φ x < 0} = volume (Metric.ball (0 : Ambient n) 1))
    (hball : ∀ p, φ p = 0 → ∃ c, dist c p = r ∧ ∀ y ∈ Metric.ball c r, 0 ≤ φ y) :
    ((n : ℝ) - 1 + ((n : ℝ) - 1) / r) *
        (μH[(n : ℝ) - 1] (Metric.sphere (0 : Ambient n) 1)).toReal ≤
      ∫ x in φ ⁻¹' {0}, (meanCurvature φ x + ((n : ℝ) - 1) / r) ∂μH[(n : ℝ) - 1] := by
  let m := (n : ℝ) - 1
  have hm : 0 < m := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have he (x : Ambient n) : m * shifted φ m r⁻¹ x = meanCurvature φ x + m / r := by
    rw [shifted, mul_add, mul_div_cancel₀ _ hm.ne', div_eq_mul_inv]
  have hw (x) (hx : φ x = 0) : 0 ≤ shifted φ m r⁻¹ x := by
    apply nonneg_of_mul_nonneg_right _ hm
    rw [he]
    exact Baseline.shifted_curvature_nonneg hφ hx (hreg x hx) hr (hball x hx)
  have hi := average_curvature_bound hs hn hφ hreg hb hv (inv_pos.mpr hr).le hw
  have h := mul_le_mul_of_nonneg_left hi hm.le
  rw [← integral_const_mul] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · rw [measureReal_def]
    dsimp only [m]
    ring
  · exact integral_congr_ae (ae_of_all _ he)

end Conditional
end
end OMA.Mo221591


-- Compact transport for the shadow comparison. The contact potentials
-- minimize the usual dual cost for the pairing of two Euclidean vectors.
namespace OMA.Mo221591.Transport

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K T : Set E} {f g : E → ℝ}

def dual (K : Set E) (f : E → ℝ) (p : E) : ℝ :=
  sSup ((fun x => inner ℝ p x - f x) '' K)

lemma attain (hk : IsCompact K) (hn : K.Nonempty) (hf : ContinuousOn f K) (p : E) :
    ∃ x ∈ K, dual K f p = inner ℝ p x - f x :=
  hk.exists_sSup_image_eq hn ((continuousOn_const.inner continuousOn_id).sub hf)

lemma dual_le (hn : K.Nonempty) {p : E} {a : ℝ}
    (h : ∀ x ∈ K, inner ℝ p x - f x ≤ a) : dual K f p ≤ a :=
  csSup_le (hn.image _) (forall_mem_image.mpr h)

lemma dual_ge (hk : IsCompact K) (hf : BddBelow (f '' K)) {x : E} (hx : x ∈ K) (p : E) :
    inner ℝ p x - f x ≤ dual K f p := by
  refine le_csSup ?_ (mem_image_of_mem (fun x => inner ℝ p x - f x) hx)
  obtain ⟨a, ha⟩ := hk.bddAbove_image (f := fun y => inner ℝ p y)
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨b, hb⟩ := hf
  refine ⟨a - b, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact sub_le_sub (ha (mem_image_of_mem _ hy)) (hb (mem_image_of_mem _ hy))

lemma dual_lipschitz (hk : IsCompact K) (hn : K.Nonempty) (hf : BddBelow (f '' K))
    {C : ℝ≥0} (hC : ∀ x ∈ K, ‖x‖ ≤ C) : LipschitzWith C (dual K f) := by
  have h (p q : E) : dual K f p - dual K f q ≤ (C : ℝ) * dist p q := by
    apply sub_le_iff_le_add.mpr
    apply dual_le hn
    intro x hx
    have hl := (real_inner_le_norm (p - q) x).trans
      (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _))
    rw [inner_sub_left, ← dist_eq_norm_sub] at hl
    linarith only [hl, dual_ge hk hf hx q]
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq, abs_le]
  have h' := h q p
  rw [dist_comm q p] at h'
  exact ⟨by linarith only [h'], h p q⟩

lemma dual_continuous (hk : IsCompact K) (hn : K.Nonempty) (hf : BddBelow (f '' K)) :
    Continuous (dual K f) := by
  obtain ⟨C, hC⟩ := hk.isBounded.exists_norm_le
  exact (dual_lipschitz hk hn hf (C := C.toNNReal)
    (fun x hx => (hC x hx).trans (Real.le_coe_toNNReal C))).continuous

lemma dual_convex (hk : IsCompact K) (hn : K.Nonempty) (hf : BddBelow (f '' K)) :
    ConvexOn ℝ univ (dual K f) := by
  refine ⟨convex_univ, ?_⟩
  intro p _ q _ a b ha hb hab
  apply dual_le hn
  intro x hx
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, smul_eq_mul, smul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left (dual_ge hk hf hx p) ha
  have h₂ := mul_le_mul_of_nonneg_left (dual_ge hk hf hx q) hb
  linarith only [h₁, h₂, congrArg (fun t => t * f x) hab]

lemma dual_dist (hk : IsCompact K) (hn : K.Nonempty) (hf : ContinuousOn f K)
    (hg : ContinuousOn g K) {C : ℝ} (h : ∀ x ∈ K, dist (f x) (g x) ≤ C) (p : E) :
    dist (dual K f p) (dual K g p) ≤ C := by
  obtain ⟨x, hx, he⟩ := attain hk hn hf p
  obtain ⟨y, hy, he'⟩ := attain hk hn hg p
  have ha := dual_ge hk (hk.bddBelow_image hf) hy p
  have hb := dual_ge hk (hk.bddBelow_image hg) hx p
  have hh (z) (hz : z ∈ K) := abs_le.mp (show |f z - g z| ≤ C by
    rw [← Real.dist_eq]; exact h z hz)
  rw [Real.dist_eq, abs_le]
  constructor
  · linarith only [ha, he', (hh y hy).2]
  · linarith only [hb, he, (hh x hx).1]

open Classical in
def extend (g : T →ᵇ ℝ) (y : E) : ℝ := if h : y ∈ T then g ⟨y, h⟩ else 0

lemma extend_of_mem (g : T →ᵇ ℝ) {y : E} (hy : y ∈ T) : extend g y = g ⟨y, hy⟩ := by
  rw [extend, dif_pos hy]

lemma extend_cont (g : T →ᵇ ℝ) : ContinuousOn (extend g) T := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact g.continuous.congr fun y => (extend_of_mem g y.property).symm

def candidates (C : ℝ≥0) (o : T) : Set (T →ᵇ ℝ) :=
  {g | LipschitzWith C g} ∩ {g | g o = 0}

lemma candidates_nonempty (C : ℝ≥0) (o : T) : (candidates C o).Nonempty := by
  refine ⟨0, ?_, rfl⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (0 : ℝ) 0 ≤ _
  rw [dist_self]
  positivity

lemma candidates_closed (C : ℝ≥0) (o : T) : IsClosed (candidates C o) := by
  have hc : Continuous (fun g : T →ᵇ ℝ => (g : T → ℝ)) :=
    BoundedContinuousFunction.continuous_coe
  have h₁ : IsClosed {g : T →ᵇ ℝ | LipschitzWith C g} :=
    (isClosed_setOfPred_lipschitzWith (α := ↥T) (β := ℝ) C).preimage hc
  have h₂ : Continuous (fun g : T →ᵇ ℝ => g o) :=
    (BoundedContinuousFunction.lipschitz_eval_const o).continuous
  exact h₁.inter (isClosed_eq h₂ continuous_const)

lemma candidates_compact (ht : IsCompact T) (C : ℝ≥0) (o : T) :
    IsCompact (candidates C o) := by
  haveI : CompactSpace (↥T) := isCompact_iff_compactSpace.mp ht
  refine BoundedContinuousFunction.arzela_ascoli₂ (Metric.closedBall 0 (C * Metric.diam T))
    (isCompact_closedBall _ _) (candidates C o) (candidates_closed C o) ?_ ?_
  · intro g y hg
    have he := hg.1.dist_le_mul y o
    rw [show g o = 0 from hg.2] at he
    apply Metric.mem_closedBall.mpr
    exact he.trans (mul_le_mul_of_nonneg_left
      (Metric.dist_le_diam_of_mem ht.isBounded y.property o.property) (NNReal.coe_nonneg C))
  · exact (LipschitzWith.uniformEquicontinuous (fun g : candidates C o => ⇑g.val) C
      fun g => g.property.1).equicontinuous

section Minimum

variable [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def cost (μ ν : Measure E) (f g : E → ℝ) := (∫ x, f x ∂μ) + ∫ y, g y ∂ν

lemma supported_integrable (hμ : ∀ᵐ x ∂μ, x ∈ K) (hk : IsCompact K)
    (hf : ContinuousOn f K) : Integrable f μ := by
  have hi := hf.integrableOn_of_subset_isCompact (μ := μ) hk hk.measurableSet
    Subset.rfl (measure_ne_top _ _)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hi

lemma integral_dist_estimate (hf : Integrable f μ) (hg : Integrable g μ)
    {c : ℝ} (hc : ∀ᵐ x ∂μ, dist (f x) (g x) ≤ c) :
    ‖(∫ x, f x ∂μ) - ∫ x, g x ∂μ‖ ≤ c * μ.real univ := by
  rw [← integral_sub hf hg]
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [hc] with x hx
  rwa [dist_eq_norm_sub] at hx

def objective (μ ν : Measure E) (g : T →ᵇ ℝ) :=
  cost μ ν (dual T (extend g)) (extend g)

lemma objective_continuous (hk : IsCompact K) (ht : IsCompact T) (hn : T.Nonempty)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ y ∂ν, y ∈ T) :
    Continuous (objective (T := T) μ ν) := by
  suffices LipschitzWith (μ.real univ + ν.real univ).toNNReal (objective (T := T) μ ν) from
    this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro g h
  have he (y) (hy : y ∈ T) : dist (extend g y) (extend h y) ≤ dist g h := by
    rw [extend_of_mem g hy, extend_of_mem h hy]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  have hd (g : T →ᵇ ℝ) : Integrable (dual T (extend g)) μ :=
    supported_integrable hμ hk (dual_continuous ht hn
      (ht.bddBelow_image (extend_cont g))).continuousOn
  have hx := integral_dist_estimate (hd g) (hd h)
    (ae_of_all _ (dual_dist ht hn (extend_cont g) (extend_cont h) he))
  have hy := integral_dist_estimate (supported_integrable hν ht (extend_cont g))
    (supported_integrable hν ht (extend_cont h))
    (hν.mono fun y hyt => he y hyt)
  rw [dist_eq_norm_sub, objective, objective, cost, cost, add_sub_add_comm,
    Real.coe_toNNReal (μ.real univ + ν.real univ) (add_nonneg measureReal_nonneg measureReal_nonneg)]
  exact (norm_add_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))

def Feasible (K T : Set E) (f g : E → ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ T, inner ℝ x y ≤ f x + g y

def Minimal (K T : Set E) (μ ν : Measure E) (f g : E → ℝ) : Prop :=
  ∀ l m : E → ℝ, Integrable l μ → Integrable m ν → BddBelow (l '' K) →
    Feasible K T l m → cost μ ν f g ≤ cost μ ν l m

structure Optimal (K T : Set E) (μ ν : Measure E) (f g : E → ℝ) : Prop where
  fc : Continuous f
  gc : Continuous g
  convex : ConvexOn ℝ univ g
  feasible : Feasible K T f g
  matched : ∀ x ∈ K, ∃ y ∈ T, f x + g y = inner ℝ x y
  minimal : Minimal K T μ ν f g

lemma cost_shift (he : μ.real univ = ν.real univ) {l m : E → ℝ}
    (hl : Integrable l μ) (hm : Integrable m ν) (b : ℝ) :
    cost μ ν (fun x => l x + b) (fun y => m y - b) = cost μ ν l m := by
  rw [cost, cost, integral_add hl (integrable_const b), integral_sub hm (integrable_const b),
    integral_const, integral_const, he]
  ring

lemma dominates (hk : IsCompact K) (hn : K.Nonempty) (ht : IsCompact T) (o : T)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ y ∂ν, y ∈ T) (he : μ.real univ = ν.real univ)
    {C : ℝ≥0} (hC : ∀ x ∈ K, ‖x‖ ≤ C)
    {l m : E → ℝ} (hl : Integrable l μ) (hm : Integrable m ν)
    (hlo : BddBelow (l '' K)) (h : Feasible K T l m) :
    ∃ b ∈ candidates C o, objective μ ν b ≤ cost μ ν l m := by
  haveI : CompactSpace (↥T) := isCompact_iff_compactSpace.mp ht
  let G := dual K l
  let t := G o
  have hG : LipschitzWith C G := dual_lipschitz hk hn hlo hC
  let b := BoundedContinuousFunction.mkOfCompact
    (⟨fun y : T => G y - t, (hG.continuous.comp continuous_subtype_val).sub continuous_const⟩ :
      ContinuousMap (↥T) ℝ)
  have hb : b ∈ candidates C o := by
    refine ⟨LipschitzWith.of_dist_le_mul ?_, sub_self _⟩
    intro y z
    change dist (G y - t) (G z - t) ≤ _
    rw [dist_sub_right]
    exact hG.dist_le_mul y z
  have hT : T.Nonempty := ⟨o, o.property⟩
  have h₁ : Integrable (dual T (extend b)) μ :=
    supported_integrable hμ hk (dual_continuous ht hT (ht.bddBelow_image (extend_cont b))).continuousOn
  have h₂ := supported_integrable hν ht (extend_cont b)
  refine ⟨b, hb, ?_⟩
  rw [← cost_shift he hl hm t, objective, cost, cost]
  apply add_le_add
  · refine integral_mono_ae h₁ (hl.add (integrable_const t)) ?_
    filter_upwards [hμ] with x hx
    apply dual_le hT
    intro y hy
    rw [extend_of_mem b hy]
    change inner ℝ x y - (G y - t) ≤ l x + t
    have hd : inner ℝ x y - l x ≤ G y := by
      rw [real_inner_comm y x]
      exact dual_ge hk hlo hx _
    linarith only [hd]
  · refine integral_mono_ae h₂ (hm.sub (integrable_const t)) ?_
    filter_upwards [hν] with y hy
    rw [extend_of_mem b hy]
    change G y - t ≤ m y - t
    refine sub_le_sub ?_ le_rfl
    apply dual_le hn
    intro x hx
    rw [real_inner_comm x y]
    linarith only [h x hx y hy]

lemma minimum (hk : IsCompact K) (hn : K.Nonempty) (ht : IsCompact T) (hT : T.Nonempty)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ y ∂ν, y ∈ T) (he : μ.real univ = ν.real univ) :
    ∃ g : E → ℝ, ContinuousOn g T ∧ Minimal K T μ ν (dual T g) g := by
  obtain ⟨o, ho⟩ := hT
  let a : T := ⟨o, ho⟩
  obtain ⟨R, hR⟩ := hk.isBounded.exists_norm_le
  let C := R.toNNReal
  have hC : ∀ x ∈ K, ‖x‖ ≤ C := fun x hx => (hR x hx).trans (Real.le_coe_toNNReal R)
  obtain ⟨b, _, hmin⟩ := (candidates_compact ht C a).exists_isMinOn
    (candidates_nonempty C a) (objective_continuous hk ht ⟨o,ho⟩ hμ hν).continuousOn
  refine ⟨extend b, extend_cont b, ?_⟩
  intro l m hl hm hlo h
  obtain ⟨c, hc, hle⟩ := dominates hk hn ht a hμ hν he hC hl hm hlo h
  exact (isMinOn_iff.mp hmin _ hc).trans hle

theorem optimal_pair (hk : IsCompact K) (hn : K.Nonempty) (ht : IsCompact T) (hT : T.Nonempty)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ y ∂ν, y ∈ T) (he : μ.real univ = ν.real univ) :
    ∃ f g : E → ℝ, Optimal K T μ ν f g := by
  obtain ⟨b, hb, hmin⟩ := minimum hk hn ht hT hμ hν he
  let f := dual T b
  let g := dual K f
  have hc : Continuous f := dual_continuous ht hT (ht.bddBelow_image hb)
  have hbd := hk.bddBelow_image hc.continuousOn
  have hd : Continuous g := dual_continuous hk hn hbd
  have hgb : ∀ y ∈ T, g y ≤ b y := by
    intro y hy
    apply dual_le hn
    intro x _
    rw [real_inner_comm x y]
    exact sub_le_comm.mp (dual_ge ht (ht.bddBelow_image hb) hy x)
  have hfg : Feasible K T f g := by
    intro x hx y _
    rw [real_inner_comm y x]
    exact (sub_le_iff_le_add'.mp (dual_ge hk hbd hx y))
  have hm : ∀ x ∈ K, ∃ y ∈ T, f x + g y = inner ℝ x y := by
    intro x hx
    obtain ⟨y, hy, h⟩ := attain ht hT hb x
    change f x = _ at h
    exact ⟨y, hy, le_antisymm (by linarith only [h, hgb y hy]) (hfg x hx y hy)⟩
  refine ⟨f, g, hc, hd, dual_convex hk hn hbd, hfg, hm, ?_⟩
  intro l m hl hmi hlo h
  refine le_trans ?_ (hmin l m hl hmi hlo h)
  apply add_le_add le_rfl
  exact integral_mono_ae (supported_integrable hν ht hd.continuousOn)
    (supported_integrable hν ht hb) (hν.mono fun _ hy => hgb _ hy)

-- For compact S, perturb f down on S and g up on a neighborhood of its
-- partners. Compactness gives a single positive size for this perturbation.
lemma gap {S U : Set E} (h : Optimal K T μ ν f g) (ht : IsCompact T)
    (hs : IsCompact S) (hsk : S ⊆ K) (ho : IsOpen U)
    (hsub : ∀ x ∈ S, ∀ y ∈ T, f x + g y = inner ℝ x y → y ∈ U) :
    ∃ ε > (0 : ℝ), ∀ x ∈ S, ∀ y ∈ T, y ∉ U → inner ℝ x y + ε ≤ f x + g y := by
  let L := S ×ˢ (T ∩ Uᶜ)
  let F := fun z : E × E => f z.1 + g z.2 - inner ℝ z.1 z.2
  have hc : IsCompact L := hs.prod (ht.inter_right ho.isClosed_compl)
  have hf : Continuous F := ((h.fc.comp continuous_fst).add
    (h.gc.comp continuous_snd)).sub (continuous_fst.inner continuous_snd)
  rcases L.eq_empty_or_nonempty with hL | hL
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx y hy hu
    exact False.elim ((show (x,y) ∉ L by simp [hL]) ⟨hx, hy, hu⟩)
  obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn hL hf.continuousOn
  have hp : 0 < F z := sub_pos.mpr ((h.feasible _ (hsk hz.1) _ hz.2.1).lt_of_ne
    fun he => hz.2.2 (hsub _ hz.1 _ hz.2.1 he.symm))
  refine ⟨F z, hp, ?_⟩
  intro x hx y hy hu
  have hle : F z ≤ f x + g y - inner ℝ x y := isMinOn_iff.mp hmin (x,y) ⟨hx,hy,hu⟩
  linarith only [hle]

lemma mass_open {S U : Set E} (h : Optimal K T μ ν f g)
    (hk : IsCompact K) (ht : IsCompact T)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ y ∂ν, y ∈ T)
    (hs : IsCompact S) (hsk : S ⊆ K) (ho : IsOpen U)
    (hsub : ∀ x ∈ S, ∀ y ∈ T, f x + g y = inner ℝ x y → y ∈ U) :
    μ.real S ≤ ν.real U := by
  obtain ⟨ε, hε, hgap⟩ := gap h ht hs hsk ho hsub
  let a := S.indicator (fun _ => ε)
  let b := U.indicator (fun _ => ε)
  have hf := supported_integrable hμ hk h.fc.continuousOn
  have hg := supported_integrable hν ht h.gc.continuousOn
  have ha : Integrable a μ := (integrable_const _).indicator hs.measurableSet
  have hb : Integrable b ν := (integrable_const _).indicator ho.measurableSet
  have hlo : BddBelow ((fun x => f x - a x) '' K) := by
    obtain ⟨c, hc⟩ := hk.bddBelow_image h.fc.continuousOn
    refine ⟨c - ε, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine sub_le_sub (hc (mem_image_of_mem _ hx)) ?_
    by_cases hxs : x ∈ S
    · exact (indicator_of_mem hxs (fun _ => ε)).le
    · exact (indicator_of_notMem hxs (fun _ => ε)).trans_le hε.le
  have hv : Feasible K T (fun x => f x - a x) (fun y => g y + b y) := by
    intro x hx y hy
    change inner ℝ x y ≤ f x - a x + (g y + b y)
    have hxy := h.feasible x hx y hy
    by_cases hxs : x ∈ S
    · by_cases hyu : y ∈ U
      · rw [show a x = ε from indicator_of_mem hxs _,
          show b y = ε from indicator_of_mem hyu _]
        linarith only [hxy]
      · rw [show a x = ε from indicator_of_mem hxs _,
          show b y = 0 from indicator_of_notMem hyu _]
        linarith only [hgap x hxs y hy hyu]
    · rw [show a x = 0 from indicator_of_notMem hxs _, sub_zero]
      have hby : 0 ≤ b y := by
        by_cases hyu : y ∈ U
        · exact hε.le.trans_eq (indicator_of_mem hyu (fun _ => ε)).symm
        · exact (indicator_of_notMem hyu (fun _ => ε)).symm.le
      linarith only [hxy, hby]
  have hh := h.minimal (fun x => f x - a x) (fun y => g y + b y)
    (hf.sub ha) (hg.add hb) hlo hv
  have he : (∫ x, a x ∂μ) = μ.real S * ε := integral_indicator_const ε hs.measurableSet
  have he' : (∫ x, b x ∂ν) = ν.real U * ε := integral_indicator_const ε ho.measurableSet
  dsimp only [cost] at hh
  rw [integral_sub hf ha, integral_add hg hb, he, he'] at hh
  exact le_of_mul_le_mul_right (by linarith only [hh]) hε

theorem mass_bound {S P : Set E} (h : Optimal K T μ ν f g)
    (hk : IsCompact K) (ht : IsCompact T)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ y ∂ν, y ∈ T)
    (hs : IsCompact S) (hsk : S ⊆ K)
    (hsub : ∀ x ∈ S, ∀ y ∈ T, f x + g y = inner ℝ x y → y ∈ P) :
    μ S ≤ ν P := by
  by_contra! hlt
  obtain ⟨U, hU, ho, hu⟩ := P.exists_isOpen_lt_of_lt (μ S) hlt
  have he := mass_open h hk ht hμ hν hs hsk ho
    (fun x hx y hy hh => hU (hsub x hx y hy hh))
  exact (not_lt_of_ge he) ((ENNReal.toReal_lt_toReal (measure_ne_top _ _)
    (measure_ne_top _ _)).mpr hu)

end Minimum


structure Potential (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  target : Set E
  compact : IsCompact target
  nonempty : target.Nonempty
  tc : Convex ℝ target
  g : E → ℝ
  gc : Continuous g
  convex : ConvexOn ℝ univ g

namespace Potential

variable (d : Potential E)

def score (z p : E) := inner ℝ z p - d.g p - ‖p‖ ^ 2 / 2

lemma exists_best (z : E) : ∃ y ∈ d.target, ∀ p ∈ d.target, d.score z p ≤ d.score z y := by
  have hc : Continuous (d.score z) :=
    ((continuous_const.inner continuous_id).sub d.gc).sub
      ((continuous_norm.pow 2).div_const _)
  obtain ⟨y, hy, hm⟩ := d.compact.exists_isMaxOn d.nonempty hc.continuousOn
  exact ⟨y, hy, isMaxOn_iff.mp hm⟩

def Y (z : E) : E := (d.exists_best z).choose

def X (z : E) : E := z - d.Y z

lemma Y_mem (z : E) : d.Y z ∈ d.target := (d.exists_best z).choose_spec.1

lemma score_le (z : E) {p : E} (hp : p ∈ d.target) :
    d.score z p ≤ d.score z (d.Y z) := (d.exists_best z).choose_spec.2 p hp

lemma pair_add (z : E) : d.X z + d.Y z = z := sub_add_cancel z _

def Supports (x y : E) : Prop :=
  y ∈ d.target ∧ ∀ p ∈ d.target, inner ℝ x (p - y) ≤ d.g p - d.g y

lemma variation (z : E) {p : E} (hp : p ∈ d.target) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    inner ℝ (d.X z) (p - d.Y z) ≤ d.g p - d.g (d.Y z) + t * ‖p - d.Y z‖ ^ 2 / 2 := by
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  have h2 := sub_add_cancel (1 : ℝ) t
  have h3 := d.score_le z (d.tc (d.Y_mem z) hp h1 ht.le h2)
  have h4 := d.convex.2 (mem_univ (d.Y z)) (mem_univ p) h1 ht.le h2
  have hh : (1 - t) • d.Y z + t • p = d.Y z + t • (p - d.Y z) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  unfold score at h3
  rw [hh, inner_add_right, real_inner_smul_right, norm_add_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h3
  rw [hh, smul_eq_mul, smul_eq_mul] at h4
  rw [X, inner_sub_left]
  apply le_of_mul_le_mul_left _ ht
  linarith only [h3, h4]

lemma supports (z : E) : d.Supports (d.X z) (d.Y z) := by
  refine ⟨d.Y_mem z, ?_⟩
  intro p hp
  have hc : Continuous (fun t : ℝ => d.g p - d.g (d.Y z) + t * ‖p - d.Y z‖ ^ 2 / 2) := by
    fun_prop
  have he : inner ℝ (d.X z) (p - d.Y z) ≤
      d.g p - d.g (d.Y z) + 0 * ‖p - d.Y z‖ ^ 2 / 2 := by
    apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi 0) (x := 0))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht'
    exact d.variation z hp ht (le_of_lt ht')
  simpa only [zero_mul, zero_div, add_zero] using he

lemma supports_mono {x y a b : E} (h : d.Supports x y) (h' : d.Supports a b) :
    0 ≤ inner ℝ (x - a) (y - b) := by
  have hl := h.2 _ h'.1
  have hr := h'.2 _ h.1
  rw [inner_sub_right] at hl hr
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  linarith only [hl, hr]

lemma mono (z w : E) : 0 ≤ inner ℝ (d.X z - d.X w) (d.Y z - d.Y w) :=
  d.supports_mono (d.supports z) (d.supports w)

lemma cross {x y a b : E} (h : d.Supports x y) (h' : d.Supports a b)
    (he : inner ℝ (x - a) (y - b) = 0) : d.Supports x b := by
  refine ⟨h'.1, ?_⟩
  intro p hp
  have hl := h.2 _ hp
  have hr := h'.2 _ h.1
  rw [inner_sub_right] at hl hr ⊢
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at he
  linarith only [hl, hr, he]

lemma support_of_contact {x y : E} (h : Feasible K d.target f d.g)
    (hx : x ∈ K) (hy : y ∈ d.target) (he : f x + d.g y = inner ℝ x y) :
    d.Supports x y := by
  refine ⟨hy, fun p hp => ?_⟩
  rw [inner_sub_right]
  linarith only [he, h x hx p hp]

lemma unique_sum {x y : E} (h : d.Supports x y) :
    d.X (x + y) = x ∧ d.Y (x + y) = y := by
  have he : d.X (x + y) - x = -(d.Y (x + y) - y) := by
    rw [X]
    abel
  have hl := d.supports_mono (d.supports (x + y)) h
  rw [he, inner_neg_left, real_inner_self_eq_norm_sq] at hl
  have hy : d.Y (x + y) = y := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (le_of_sq_le_sq (by linarith only [hl]) le_rfl) (norm_nonneg _)))
  exact ⟨by rw [X, hy, add_sub_cancel_right], hy⟩

lemma both_dist (z w : E) :
    dist (d.X z) (d.X w) ≤ dist z w ∧ dist (d.Y z) (d.Y w) ≤ dist z w := by
  have he : d.X z - d.X w + (d.Y z - d.Y w) = z - w := by
    rw [X, X]
    abel
  have h := norm_add_sq_real (d.X z - d.X w) (d.Y z - d.Y w)
  rw [he] at h
  simp only [dist_eq_norm]
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [h, d.mono z w, sq_nonneg ‖d.Y z - d.Y w‖]
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [h, d.mono z w, sq_nonneg ‖d.X z - d.X w‖]

lemma lipX : LipschitzWith 1 d.X := LipschitzWith.of_dist_le_mul fun z w => by
  simpa only [NNReal.coe_one, one_mul] using (d.both_dist z w).1

lemma lipY : LipschitzWith 1 d.Y := LipschitzWith.of_dist_le_mul fun z w => by
  simpa only [NNReal.coe_one, one_mul] using (d.both_dist z w).2

lemma contX : Continuous d.X := d.lipX.continuous
lemma contY : Continuous d.Y := d.lipY.continuous

def envelope (z : E) := d.score z (d.Y z)

lemma supporting (z w : E) :
    inner ℝ (d.Y z) (w - z) ≤ d.envelope w - d.envelope z := by
  have h := d.score_le w (d.Y_mem z)
  rw [real_inner_comm, inner_sub_left]
  unfold envelope score
  unfold score at h
  linarith only [h]

lemma envelope_error (z h : E) :
    ‖d.envelope (z + h) - d.envelope z - inner ℝ (d.Y z) h‖ ≤ ‖h‖ * ‖h‖ := by
  have hi := d.supporting (z + h) z
  have lo := d.supporting z (z + h)
  rw [show z - (z + h) = -h by abel, inner_neg_right] at hi
  rw [add_sub_cancel_left] at lo
  have hn := (d.both_dist (z + h) z).2
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at hn
  have hh := (real_inner_le_norm (d.Y (z + h) - d.Y z) h).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  rw [inner_sub_left] at hh
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr lo)]
  linarith only [hi, hh]

lemma gradient (z : E) : HasFDerivAt d.envelope (innerSL ℝ (d.Y z)) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  exact (d.envelope_error z h).trans (mul_le_mul_of_nonneg_right hh.le (norm_nonneg h))

lemma symmetric_Y {z : E} {B : E →L[ℝ] E} (hb : HasFDerivAt d.Y B z) (v w : E) :
    inner ℝ (B v) w = inner ℝ v (B w) := by
  let L : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have he : HasFDerivAt (L ∘ d.Y) (L.comp B) z := L.hasFDerivAt.comp z hb
  have h := second_derivative_symmetric_of_eventually_of_real
    (f := d.envelope) (Eventually.of_forall d.gradient) he v w
  exact h.trans (real_inner_comm _ _)

lemma directional {F : E → E} {z : E} {C : E →L[ℝ] E}
    (h : HasFDerivAt F C z) (v : E) :
    Tendsto (fun t : ℝ => t⁻¹ • (F (z + t • v) - F z)) (𝓝[>] 0) (𝓝 (C v)) := by
  let q := fun t : ℝ => z + t • v
  have hq : HasDerivAt q v 0 := by
    simpa [q] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have hd : HasDerivAt (F ∘ q) (C v) 0 :=
    h.comp_hasDerivAt_of_eq 0 hq (by simp [q])
  simpa only [Function.comp_apply, q, zero_add, zero_smul, add_zero] using
    hd.tendsto_slope_zero_right

lemma strict_partner {F G : E → E} {z b : E} {C : E →L[ℝ] E}
    (h : HasFDerivAt F C z) (hne : C.det ≠ 0) (hc : Continuous G)
    (hm : ∀ w, 0 ≤ inner ℝ (F w - F z) (G w - b)) : G z = b := by
  obtain ⟨v, hv⟩ := (C.toContinuousLinearEquivOfDetNeZero hne).surjective (b - G z)
  rw [ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply] at hv
  have hg : Tendsto (fun t : ℝ => G (z + t • v) - b) (𝓝[>] 0) (𝓝 (G z - b)) := by
    have hj : Continuous (fun t : ℝ => G (z + t • v) - b) :=
      (hc.comp (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const
    simpa only [zero_smul, add_zero] using (hj.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have hl : 0 ≤ inner ℝ (C v) (G z - b) := by
    apply ge_of_tendsto ((directional h v).inner hg)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [real_inner_smul_left]
    exact mul_nonneg (inv_pos.mpr ht).le (hm _)
  rw [hv, ← neg_sub, inner_neg_left, real_inner_self_eq_norm_sq] at hl
  have he : ‖G z - b‖ ^ 2 = 0 := le_antisymm (by linarith only [hl]) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

abbrev DX (z : E) := fderiv ℝ d.X z
abbrev DY (z : E) := fderiv ℝ d.Y z

def regX := {z | DifferentiableAt ℝ d.X z ∧ (d.DX z).det ≠ 0}
def regY := {z | DifferentiableAt ℝ d.Y z ∧ (d.DY z).det ≠ 0}

lemma unique_Y {z b : E} (hz : z ∈ d.regX) (hb : d.Supports (d.X z) b) : d.Y z = b :=
  strict_partner hz.1.hasFDerivAt hz.2 d.contY fun w =>
    d.supports_mono (d.supports w) hb

lemma unique_X {z a : E} (hz : z ∈ d.regY) (ha : d.Supports a (d.Y z)) : d.X z = a :=
  strict_partner hz.1.hasFDerivAt hz.2 d.contX fun w => by
    rw [real_inner_comm]
    exact d.supports_mono (d.supports w) ha

lemma injX : InjOn d.X d.regX := by
  intro z hz w _ he
  have hy := d.unique_Y hz (b := d.Y w) (he.symm ▸ d.supports w)
  calc z = d.X z + d.Y z := (d.pair_add z).symm
       _ = w := by rw [he, hy, d.pair_add]

lemma injY : InjOn d.Y d.regY := by
  intro z hz w _ he
  have hx := d.unique_X hz (a := d.X w) (he.symm ▸ d.supports w)
  calc z = d.X z + d.Y z := (d.pair_add z).symm
       _ = w := by rw [he, hx, d.pair_add]

lemma equality {z w : E} (hz : z ∈ d.regX) (hy : z ∈ d.regY)
    (he : inner ℝ (d.X z - d.X w) (d.Y z - d.Y w) = 0) : z = w := by
  have h1 := d.unique_Y hz (d.cross (d.supports z) (d.supports w) he)
  have h2 := d.unique_X hy (a := d.X w) (h1.symm ▸ d.supports w)
  calc z = d.X z + d.Y z := (d.pair_add z).symm
       _ = w := by rw [h1, h2, d.pair_add]

lemma derivative_add {z : E} (hx : z ∈ d.regX) (hy : z ∈ d.regY) (v : E) :
    d.DX z v + d.DY z v = v := by
  have hd : HasFDerivAt id (d.DX z + d.DY z) z := by
    rw [show (id : E → E) = fun w => d.X w + d.Y w from funext fun w => (d.pair_add w).symm]
    exact hx.1.hasFDerivAt.add hy.1.hasFDerivAt
  exact DFunLike.congr_fun (hd.unique (hasFDerivAt_id z)) v

lemma derivative_mono {z : E} (hx : z ∈ d.regX) (hy : z ∈ d.regY) (v : E) :
    0 ≤ inner ℝ (d.DX z v) (d.DY z v) := by
  apply ge_of_tendsto ((directional hx.1.hasFDerivAt v).inner (directional hy.1.hasFDerivAt v))
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [real_inner_smul_left, real_inner_smul_right]
  exact mul_nonneg (inv_pos.mpr ht).le (mul_nonneg (inv_pos.mpr ht).le (d.mono _ _))

variable [MeasurableSpace E] [BorelSpace E] {A S : Set E} {ν : Measure E}

lemma regular_measurable (F : E → E) :
    MeasurableSet {z | DifferentiableAt ℝ F z ∧ (fderiv ℝ F z).det ≠ 0} := by
  have hd : Measurable (fun z => (fderiv ℝ F z).det) :=
    ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ F)
  exact (measurableSet_of_differentiableAt ℝ F).inter
    (hd (measurableSet_singleton (0 : ℝ))).compl

lemma image_irregular {F : E → E} (h : LipschitzWith 1 F) :
    volume (F '' {z | DifferentiableAt ℝ F z ∧ (fderiv ℝ F z).det ≠ 0}ᶜ) = 0 := by
  let N := {z | ¬ DifferentiableAt ℝ F z}
  let B := {z | DifferentiableAt ℝ F z ∧ (fderiv ℝ F z).det = 0}
  have hn : volume N = 0 := ae_iff.mp (h.ae_differentiableAt (μ := volume))
  have hn' : volume (F '' N) = 0 := by
    let σ : Measure E := μH[(Module.finrank ℝ E : ℝ)]
    have hz : σ N = 0 := by
      rw [Measure.isAddLeftInvariant_eq_smul σ volume, Measure.smul_apply, hn, smul_zero]
    have hl : σ (F '' N) ≤ (1 : ℝ≥0∞) ^ (Module.finrank ℝ E : ℝ) * σ N := by
      simpa only [ENNReal.coe_one] using
        h.hausdorffMeasure_image_le (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)) N
    have he : σ (F '' N) = 0 := nonpos_iff_eq_zero.mp (by simpa only [hz, mul_zero] using hl)
    rw [Measure.isAddLeftInvariant_eq_smul volume σ, Measure.smul_apply, he, smul_zero]
  have hb : volume (F '' B) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fderiv ℝ F)
      (fun z hz => hz.1.hasFDerivAt.hasFDerivWithinAt) (fun z hz => hz.2)
  apply measure_mono_null _ (measure_union_null hn' hb)
  rintro _ ⟨z, hz, rfl⟩
  by_cases hd : DifferentiableAt ℝ F z
  · exact Or.inr (mem_image_of_mem _ (show z ∈ B from ⟨hd, by
      by_contra he
      exact hz ⟨hd, he⟩⟩))
  · exact Or.inl (mem_image_of_mem _ (show z ∈ N from hd))

def restricted (A : Set E) := d.regX ∩ d.X ⁻¹' A
def both (A : Set E) := d.restricted A ∩ d.regY

lemma restricted_measurable (ha : MeasurableSet A) : MeasurableSet (d.restricted A) :=
  (regular_measurable d.X).inter (d.contX.measurable ha)

lemma both_measurable (ha : MeasurableSet A) : MeasurableSet (d.both A) :=
  (d.restricted_measurable ha).inter (regular_measurable d.Y)

lemma X_image_measurable (hs : MeasurableSet S) (hr : S ⊆ d.regX) :
    MeasurableSet (d.X '' S) :=
  hs.image_of_continuousOn_injOn d.contX.continuousOn (d.injX.mono hr)

lemma Y_image_measurable (hs : MeasurableSet S) (hr : S ⊆ d.regY) :
    MeasurableSet (d.Y '' S) :=
  hs.image_of_continuousOn_injOn d.contY.continuousOn (d.injY.mono hr)

lemma X_image_subset (hs : S ⊆ d.restricted A) : d.X '' S ⊆ A := by
  rintro _ ⟨z, hz, rfl⟩
  exact (hs hz).2

lemma Y_image_subset (S : Set E) : d.Y '' S ⊆ d.target := by
  rintro _ ⟨z, _, rfl⟩
  exact d.Y_mem z

structure Plan (d : Potential E) (A : Set E) (ν : Measure E) : Prop where
  cover : A ⊆ range d.X
  bound : ∀ S ⊆ d.restricted A, MeasurableSet S → volume (d.X '' S) ≤ ν (d.Y '' S)

lemma plan_of_optimal [IsFiniteMeasure ν] [IsFiniteMeasure (volume.restrict A)]
    (ha : MeasurableSet A) (hk : IsCompact K) (hak : A ⊆ K)
    (hν : ∀ᵐ y ∂ν, y ∈ d.target)
    (h : Optimal K d.target (volume.restrict A) ν f d.g) : d.Plan A ν := by
  have hμ : ∀ᵐ x ∂volume.restrict A, x ∈ K :=
    (ae_restrict_mem ha).mono fun _ hx => hak hx
  constructor
  · intro x hx
    obtain ⟨y, hy, he⟩ := h.matched x (hak hx)
    exact ⟨x + y, (d.unique_sum (d.support_of_contact h.feasible (hak hx) hy he)).1⟩
  intro S hs hm
  have hr : S ⊆ d.regX := hs.trans inter_subset_left
  have hxa := d.X_image_subset hs
  by_contra! hlt
  obtain ⟨L, hl, hcl, hlt'⟩ := (d.X_image_measurable hm hr).exists_lt_isCompact hlt
  have hlk := hl.trans (hxa.trans hak)
  have hb : volume.restrict A L ≤ ν (d.Y '' S) := by
    apply mass_bound h hk d.compact hμ hν hcl hlk
    intro x hx y hy he
    obtain ⟨z, hz, rfl⟩ := hl hx
    exact ⟨z, hz, d.unique_Y (hr hz) (d.support_of_contact h.feasible (hlk hx) hy he)⟩
  rw [Measure.restrict_apply hcl.measurableSet, inter_eq_self_of_subset_left (hl.trans hxa)] at hb
  exact hlt'.not_ge hb

lemma X_full (ha : MeasurableSet A) (h : d.Plan A ν) (hac : ν ≪ volume) :
    d.X '' d.both A =ᵐ[volume] A := by
  let B := d.restricted A \ d.regY
  have hm : MeasurableSet B := (d.restricted_measurable ha).diff (regular_measurable d.Y)
  have hb : volume (d.X '' B) = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply (h.bound B sdiff_subset hm).trans
    exact (hac (measure_mono_null (image_mono (show B ⊆ d.regYᶜ from fun _ hz => hz.2))
      (image_irregular d.lipY))).le
  have hn : volume (d.X '' d.regXᶜ) = 0 := image_irregular d.lipX
  apply ae_eq_set.mpr
  constructor
  · rw [sdiff_eq_empty.mpr (d.X_image_subset (show d.both A ⊆ d.restricted A
      from inter_subset_left)), measure_empty]
  apply measure_mono_null _ (measure_union_null hn hb)
  rintro x ⟨hx, hbad⟩
  obtain ⟨z, rfl⟩ := h.cover hx
  by_cases hr : z ∈ d.regX
  · have hres : z ∈ d.restricted A := ⟨hr, hx⟩
    exact Or.inr ⟨z, ⟨hres, fun hy => hbad ⟨z, ⟨hres, hy⟩, rfl⟩⟩, rfl⟩
  · exact Or.inl ⟨z, hr, rfl⟩

lemma Y_full [IsFiniteMeasure ν] (ha : MeasurableSet A)
    (h : d.Plan A ν) (hac : ν ≪ volume) (he : ν univ = volume A) :
    d.Y '' d.both A =ᵐ[ν] univ := by
  have hm := d.both_measurable ha
  apply ae_eq_of_subset_of_measure_ge (subset_univ _)
    _ (d.Y_image_measurable hm inter_subset_right).nullMeasurableSet (measure_ne_top _ _)
  rw [he, ← measure_congr (d.X_full ha h hac)]
  exact h.bound _ inter_subset_left hm

def jX (z : E) : ℝ := |(d.DX z).det|
def jY (z : E) : ℝ := |(d.DY z).det|

lemma jX_measurable : Measurable d.jX :=
  (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ d.X)).norm

lemma jX_nonneg (z : E) : 0 ≤ d.jX z := abs_nonneg _

lemma X_change (hm : MeasurableSet S) (hs : S ⊆ d.regX) :
    ∫ z in S, d.jX z = volume.real (d.X '' S) := by
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (f := d.X) (f' := d.DX) (fun z hz => (hs hz).1.hasFDerivAt.hasFDerivWithinAt)
    (d.injX.mono hs) (fun _ => (1 : ℝ))
  simpa only [jX, setIntegral_const, smul_eq_mul, mul_one] using he.symm

lemma X_int (hm : MeasurableSet S) (hs : S ⊆ d.regX)
    (hf : volume (d.X '' S) ≠ ∞) : IntegrableOn d.jX S := by
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm
    (f := d.X) (f' := d.DX) (fun z hz => (hs hz).1.hasFDerivAt.hasFDerivWithinAt)
    (d.injX.mono hs) (fun _ => (1 : ℝ))).mp (integrableOn_const hf)
  change IntegrableOn (fun z => |(d.DX z).det|) S
  simpa only [smul_eq_mul, mul_one] using hi

lemma Y_change (hm : MeasurableSet S) (hs : S ⊆ d.regY) (b : E → ℝ) :
    (∫ z in S, d.jY z * b (d.Y z)) = ∫ y in d.Y '' S, b y :=
  (integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (f := d.Y) (f' := d.DY) (fun z hz => (hs hz).1.hasFDerivAt.hasFDerivWithinAt)
    (d.injY.mono hs) b).symm

lemma Y_int (hm : MeasurableSet S) (hs : S ⊆ d.regY)
    {b : E → ℝ} (hb : Continuous b) : IntegrableOn (fun z => d.jY z * b (d.Y z)) S :=
  (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm
    (f := d.Y) (f' := d.DY) (fun z hz => (hs hz).1.hasFDerivAt.hasFDerivWithinAt)
    (d.injY.mono hs) b).mp ((hb.continuousOn.integrableOn_compact d.compact).mono_set
      (d.Y_image_subset S))

end Potential

section Density

variable [MeasurableSpace E] [BorelSpace E] {A S : Set E} {W : E → ℝ}

def weighted (T : Set E) (W : E → ℝ) : Measure E :=
  (volume.restrict T).withDensity (fun p => ENNReal.ofReal (W p))

lemma weighted_ac (T : Set E) (W : E → ℝ) : weighted T W ≪ volume :=
  (withDensity_absolutelyContinuous (volume.restrict T) _).trans
    Measure.absolutelyContinuous_restrict

lemma weighted_supported (ht : MeasurableSet T) (W : E → ℝ) :
    ∀ᵐ y ∂weighted T W, y ∈ T :=
  (withDensity_absolutelyContinuous (volume.restrict T) _).ae_le (ae_restrict_mem ht)

lemma weighted_finite (ht : IsCompact T) (hw : Continuous W) :
    IsFiniteMeasure (weighted T W) :=
  isFiniteMeasure_withDensity_ofReal (hw.continuousOn.integrableOn_compact
    (μ := volume) ht).2

lemma weighted_integral (T : Set E) (hw : Continuous W) (hp : ∀ p, 0 ≤ W p) (b : E → ℝ) :
    (∫ p, b p ∂weighted T W) = ∫ p in T, W p * b p := by
  rw [weighted, integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [fun p => ENNReal.toReal_ofReal (hp p), smul_eq_mul]

lemma weighted_set (hw : Continuous W) (hp : ∀ p, 0 ≤ W p) (hm : MeasurableSet S)
    (hs : S ⊆ T) (b : E → ℝ) :
    (∫ p in S, b p ∂weighted T W) = ∫ p in S, W p * b p := by
  rw [weighted, restrict_withDensity hm, Measure.restrict_restrict hm,
    inter_eq_self_of_subset_left hs]
  exact weighted_integral S hw hp b

lemma weighted_mass (T : Set E) (hw : Continuous W) (hp : ∀ p, 0 ≤ W p) :
    (weighted T W).real univ = ∫ p in T, W p := by
  simpa only [integral_const, smul_eq_mul, mul_one] using
    weighted_integral T hw hp (fun _ => (1 : ℝ))

namespace Potential

variable (d : Potential E)

lemma compare (hw : Continuous W) (hp : ∀ p, 0 ≤ W p)
    (h : d.Plan A (weighted d.target W)) (hs : S ⊆ d.both A) (hm : MeasurableSet S) :
    (∫ z in S, d.jX z) ≤ ∫ z in S, d.jY z * W (d.Y z) := by
  have hr := hs.trans (show d.both A ⊆ d.restricted A from inter_subset_left)
  have hy : S ⊆ d.regY := hs.trans inter_subset_right
  have he : (weighted d.target W).real (d.Y '' S) = ∫ p in d.Y '' S, W p := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using
      weighted_set hw hp (d.Y_image_measurable hm hy) (d.Y_image_subset S) (fun _ => (1 : ℝ))
  haveI := weighted_finite d.compact hw
  rw [d.X_change hm (hr.trans inter_subset_left), d.Y_change hm hy, ← he]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (h.bound S hr hm)

lemma jX_int (ha : MeasurableSet A) (hf : volume A ≠ ∞) : IntegrableOn d.jX (d.both A) :=
  d.X_int (d.both_measurable ha) (fun _ hz => hz.1.1)
    (measure_ne_top_of_subset (d.X_image_subset inter_subset_left) hf)

lemma jX_total (ha : MeasurableSet A) (h : d.Plan A (weighted d.target W)) :
    (∫ z in d.both A, d.jX z) = volume.real A := by
  rw [d.X_change (d.both_measurable ha) (fun _ hz => hz.1.1), measureReal_def,
    measure_congr (d.X_full ha h (weighted_ac _ _)), measureReal_def]

lemma jY_total (ha : MeasurableSet A) (hw : Continuous W) (hp : ∀ p, 0 ≤ W p)
    (h : d.Plan A (weighted d.target W)) (he : weighted d.target W univ = volume A) (b : E → ℝ) :
    (∫ z in d.both A, d.jY z * (W (d.Y z) * b (d.Y z))) = ∫ p in d.target, W p * b p := by
  haveI := weighted_finite d.compact hw
  have hm := d.both_measurable ha
  rw [d.Y_change hm inter_subset_right (fun p => W p * b p),
    ← weighted_set hw hp (d.Y_image_measurable hm inter_subset_right) (d.Y_image_subset _) b,
    setIntegral_congr_set (d.Y_full ha h (weighted_ac _ _) he), setIntegral_univ,
    weighted_integral _ hw hp]

lemma density_eq (ha : MeasurableSet A) (hf : volume A ≠ ∞)
    (hw : Continuous W) (hp : ∀ p, 0 ≤ W p)
    (h : d.Plan A (weighted d.target W)) (he : weighted d.target W univ = volume A) :
    d.jX =ᵐ[volume.restrict (d.both A)] (fun z => d.jY z * W (d.Y z)) := by
  have hm := d.both_measurable ha
  have hx := d.jX_int ha hf
  have hy := d.Y_int hm inter_subset_right hw
  have hl : d.jX ≤ᵐ[volume.restrict (d.both A)] (fun z => d.jY z * W (d.Y z)) := by
    apply ae_le_of_forall_setIntegral_le hx hy
    intro U hu _
    rw [Measure.restrict_restrict hu]
    exact d.compare hw hp h inter_subset_right (hu.inter hm)
  apply (integral_eq_iff_of_ae_le hx hy hl).mp
  have ht := d.jY_total ha hw hp h he (fun _ => (1 : ℝ))
  simp only [mul_one] at ht
  rw [d.jX_total ha h, ht, ← weighted_mass d.target hw hp, measureReal_def,
    measureReal_def, he]

lemma pull (ha : MeasurableSet A) (hf : volume A ≠ ∞)
    (hw : Continuous W) (hp : ∀ p, 0 ≤ W p)
    (h : d.Plan A (weighted d.target W)) (he : weighted d.target W univ = volume A) (b : E → ℝ) :
    (∫ z in d.both A, d.jX z * b (d.Y z)) = ∫ p in d.target, W p * b p := by
  rw [← d.jY_total ha hw hp h he b]
  apply integral_congr_ae
  filter_upwards [d.density_eq ha hf hw hp h he] with z hz
  rw [hz, mul_assoc]

end Potential

structure Transfer (d : Potential E) (A T : Set E) (W : E → ℝ) : Prop where
  target_eq : d.target = T
  measurable : MeasurableSet (d.both A)
  integrable : IntegrableOn d.jX (d.both A)
  total : (∫ z in d.both A, d.jX z) = volume.real A
  density : d.jX =ᵐ[volume.restrict (d.both A)] (fun z => d.jY z * W (d.Y z))
  pull : ∀ b : E → ℝ, (∫ z in d.both A, d.jX z * b (d.Y z)) = ∫ p in T, W p * b p

theorem transfer (ha : MeasurableSet A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (ht : IsCompact T) (hT : T.Nonempty) (hc : Convex ℝ T)
    (hw : Continuous W) (hp : ∀ p, 0 ≤ W p) (he : (∫ p in T, W p) = volume.real A) :
    ∃ d : Potential E, Transfer d A T W := by
  have hf : volume A ≠ ∞ := hb.measure_lt_top.ne
  haveI : IsFiniteMeasure (volume.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hf.lt_top⟩
  haveI := weighted_finite ht hw
  have hν := weighted_supported ht.measurableSet W
  have hμ : ∀ᵐ x ∂volume.restrict A, x ∈ closure A :=
    (ae_restrict_mem ha).mono fun _ hx => subset_closure hx
  have hm : (volume.restrict A).real univ = (weighted T W).real univ := by
    rw [measureReal_restrict_apply_univ, weighted_mass _ hw hp, he]
  have hm' : weighted T W univ = volume A := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hf).mp
    exact (weighted_mass _ hw hp).trans he
  obtain ⟨f, g, h⟩ := optimal_pair hb.isCompact_closure hn.closure ht hT hμ hν hm
  let d : Potential E := ⟨T, ht, hT, hc, g, h.gc, h.convex⟩
  have hd : d.Plan A (weighted T W) :=
    d.plan_of_optimal ha hb.isCompact_closure subset_closure hν h
  exact ⟨d, rfl, d.both_measurable ha, d.jX_int ha hf, d.jX_total ha hd,
    d.density_eq ha hf hw hp hd hm', d.pull ha hf hw hp hd hm'⟩

end Density

end

end OMA.Mo221591.Transport

-- Calculus and angular integration for the comparison of shadows.
namespace OMA.Mo221591.Calibration

open MeasureTheory Filter Topology Set Transport
open scoped NNReal ENNReal

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Linear

def update (v : E) (l : E →L[ℝ] ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + l.smulRight v

lemma update_apply (v : E) (l : E →L[ℝ] ℝ) (x : E) :
    update v l x = x + l x • v := rfl

lemma det_update (v : E) (l : E →L[ℝ] ℝ) : (update v l).det = 1 + l v := by
  let b := Module.finBasis ℝ E
  let a := fun i => b.repr v i
  let c := fun i => l (b i)
  have ht : c ⬝ᵥ a = l v := by
    conv_rhs => rw [← b.sum_repr v, map_sum]
    rw [dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
  have hm : LinearMap.toMatrix b b (update v l : E →ₗ[ℝ] E) =
      1 + Matrix.vecMulVec a c := by
    rw [← LinearMap.toMatrix_id b]
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.add_apply, LinearMap.toMatrix_apply,
      Matrix.vecMulVec_apply, ContinuousLinearMap.coe_coe, update_apply,
      map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      LinearMap.id_apply, mul_comm]
  change LinearMap.det (update v l : E →ₗ[ℝ] E) = _
  rw [← LinearMap.det_toMatrix b, hm, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow, ht]

lemma det_comp (F G : E →L[ℝ] E) : (F.comp G).det = F.det * G.det :=
  LinearMap.det_comp (F : E →ₗ[ℝ] E) (G : E →ₗ[ℝ] E)

-- A factor of a real positive operator, with its Euclidean volume factor.
lemma positive_factor {H : E →ₗ[ℝ] E} (hp : H.IsPositive) :
    ∃ L : E →ₗ[ℝ] E, L.normDet ^ 2 = H.det ∧
      ∀ v, ‖L v‖ ^ 2 = inner ℝ v (H v) := by
  let b := hp.isSymmetric.eigenvectorBasis rfl
  let c := hp.isSymmetric.eigenvalues rfl
  let L : E →ₗ[ℝ] E := b.toBasis.constr ℝ (fun i => Real.sqrt (c i) • b i)
  have hl : ∀ i, L (b i) = Real.sqrt (c i) • b i :=
    fun i => b.toBasis.constr_basis ℝ _ i
  have hl' : L.adjoint = L := by
    apply b.toBasis.ext
    intro i
    apply InnerProductSpace.ext_inner_left_basis b.toBasis
    intro j
    rw [LinearMap.adjoint_inner_right, OrthonormalBasis.coe_toBasis,
      hl, hl, real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    split_ifs with he
    · rw [he]
    · simp
  have hh : L.comp L = H := by
    apply b.toBasis.ext
    intro i
    have he : H (b i) = c i • b i := hp.isSymmetric.apply_eigenvectorBasis rfl i
    have hc : 0 ≤ c i := hp.nonneg_eigenvalues rfl i
    rw [LinearMap.comp_apply, OrthonormalBasis.coe_toBasis, hl, map_smul, hl,
      smul_smul, Real.mul_self_sqrt hc, he]
  refine ⟨L, ?_, ?_⟩
  · rw [LinearMap.normDet_eq_abs_det, sq_abs, sq, ← LinearMap.det_comp, hh]
  · intro v
    rw [← hh, LinearMap.comp_apply, ← real_inner_self_eq_norm_sq]
    exact (LinearMap.adjoint_inner_right L v (L v)).symm.trans
      (by rw [hl'])

end Linear

def height (t : ℝ) : ℝ := Real.sqrt (1 + t ^ 2)

lemma height_sq (t : ℝ) : height t ^ 2 = 1 + t ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma height_pos (t : ℝ) : 0 < height t :=
  Real.sqrt_pos.mpr (by positivity)

lemma one_le_height (t : ℝ) : 1 ≤ height t := by
  apply le_of_sq_le_sq _ (height_pos t).le
  rw [height_sq, one_pow]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma height_cont : Continuous height := by
  unfold height
  fun_prop

def beta (n : ℕ) (t : ℝ) : ℝ := 1 / height t ^ (n + 2)

lemma beta_pos (n : ℕ) (t : ℝ) : 0 < beta n t :=
  one_div_pos.mpr (pow_pos (height_pos t) _)

lemma beta_cont (n : ℕ) : Continuous (beta n) :=
  continuous_const.div (height_cont.pow _) fun t => (pow_pos (height_pos t) _).ne'

def spoke (n : ℕ) (p : E) (u : Dir E) : ℝ :=
  height ‖p‖ / height (inner ℝ (u : E) p) ^ n

lemma spoke_pos (n : ℕ) (p : E) (u : Dir E) : 0 < spoke n p u :=
  div_pos (height_pos _) (pow_pos (height_pos _) _)

lemma spoke_cont (n : ℕ) : Continuous (fun q : E × Dir E => spoke n q.1 q.2) :=
  (height_cont.comp continuous_fst.norm).div
    ((height_cont.comp ((continuous_subtype_val.comp continuous_snd).inner continuous_fst)).pow _)
    fun _ => (pow_pos (height_pos _) _).ne'

def kernel (n : ℕ) (L : E →ₗ[ℝ] E) (u : Dir E) : ℝ :=
  L.normDet / ‖L (u : E)‖ ^ n

lemma image_pos {L : E →ₗ[ℝ] E} (hl : 0 < L.normDet) (u : Dir E) :
    0 < ‖L (u : E)‖ := by
  apply norm_pos_iff.mpr
  intro he
  have hz := Angular.linear_injective hl (he.trans (map_zero L).symm)
  exact (norm_ne_zero_iff.mp ((dir_unit u).trans_ne one_ne_zero)) hz

lemma kernel_cont (n : ℕ) {L : E →ₗ[ℝ] E} (hl : 0 < L.normDet) :
    Continuous (kernel n L) :=
  continuous_const.div
    ((L.continuous_of_finiteDimensional.comp continuous_subtype_val).norm.pow n)
    fun u => (pow_pos (image_pos hl u) n).ne'

lemma height_positive (p : E) :
    (update p (innerSL ℝ p) : E →ₗ[ℝ] E).IsPositive := by
  constructor
  · intro x y
    simp only [ContinuousLinearMap.coe_coe, update_apply, innerSL_apply_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm p x, mul_comm (inner ℝ p x)]
  · intro x
    change 0 ≤ inner ℝ (update p (innerSL ℝ p) x) x
    rw [update_apply, inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left,
      innerSL_apply_apply]
    exact add_nonneg (sq_nonneg _) (mul_self_nonneg _)

variable [MeasurableSpace E] [BorelSpace E]

lemma kernel_total [Nontrivial E] {n : ℕ} (he : Module.finrank ℝ E = n)
    {L : E →ₗ[ℝ] E} (hl : 0 < L.normDet) :
    (∫ u, kernel n L u ∂directions E) = (directions E).real univ := by
  have hd : 0 < n := he ▸ Module.finrank_pos
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have h := Angular.weighted_integral k he he hl (f := fun _ => (1 : ℝ))
    (fun _ _ _ => rfl) (integrableOn_const measure_ball_ne_top)
  simpa only [kernel, Angular.weighted, ← mul_div_assoc, mul_one, integral_const, smul_eq_mul]
    using h

lemma spoke_total [Nontrivial E] {n : ℕ} (he : Module.finrank ℝ E = n) (p : E) :
    (∫ u, spoke n p u ∂directions E) = (directions E).real univ := by
  obtain ⟨L, hd, hl⟩ := positive_factor (height_positive p)
  change L.normDet ^ 2 = (update p (innerSL ℝ p)).det at hd
  rw [det_update, innerSL_apply_apply, real_inner_self_eq_norm_sq] at hd
  have hL := (sq_eq_sq₀ L.normDet_nonneg (height_pos ‖p‖).le).mp (hd.trans (height_sq _).symm)
  have hv (u : Dir E) : ‖L (u : E)‖ = height (inner ℝ (u : E) p) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (height_pos _).le).mp
    rw [hl, ContinuousLinearMap.coe_coe, update_apply, inner_add_right, real_inner_smul_right,
      innerSL_apply_apply, real_inner_self_eq_norm_sq, dir_unit, one_pow, height_sq,
      real_inner_comm (u : E) p, sq]
  rw [← kernel_total he (show 0 < L.normDet by rw [hL]; exact height_pos _)]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by rw [kernel, hL, hv, spoke]

def weight (n : ℕ) (s : ℝ) (p : E) := beta n ‖p‖ / s ^ n

lemma weight_pos (n : ℕ) {s : ℝ} (hs : 0 < s) (p : E) : 0 < weight n s p :=
  div_pos (beta_pos _ _) (pow_pos hs _)

lemma weight_cont (n : ℕ) (s : ℝ) : Continuous (weight n s (E := E)) :=
  ((beta_cont _).comp continuous_norm).div_const _

lemma radial_same (n : ℕ) (s R : ℝ) (u v : Dir E) :
    (∫ p in Metric.closedBall (0 : E) R, weight n s p * spoke n p u) =
      ∫ p in Metric.closedBall (0 : E) R, weight n s p * spoke n p v := by
  let e : E ≃ₗᵢ[ℝ] E := (ℝ ∙ ((u : E) - (v : E)))ᗮ.reflection
  have he : e (u : E) = v := Submodule.reflection_sub ((dir_unit u).trans (dir_unit v).symm)
  have hi := e.measurePreserving.setIntegral_preimage_emb
    (e.continuous.measurableEmbedding e.injective)
    (fun p => weight n s p * spoke n p v) (Metric.closedBall 0 R)
  rw [e.preimage_closedBall, map_zero] at hi
  refine Eq.trans ?_ hi
  apply integral_congr_ae
  filter_upwards with p
  change weight n s p * spoke n p u = weight n s (e p) * spoke n (e p) v
  unfold weight spoke
  rw [← he, e.inner_map_map, e.norm_map]

lemma radial_total [Nontrivial E] {n : ℕ} (he : Module.finrank ℝ E = n)
    (s R : ℝ) (u : Dir E) :
    (∫ p in Metric.closedBall (0 : E) R, weight n s p * spoke n p u) =
      ∫ p in Metric.closedBall (0 : E) R, weight n s p := by
  let T := Metric.closedBall (0 : E) R
  let F := fun p : E => fun v : Dir E => weight n s p * spoke n p v
  have hc : Continuous (Function.uncurry F) :=
    ((weight_cont _ _).comp continuous_fst).mul (spoke_cont _)
  have hi : Integrable (Function.uncurry F) ((volume.restrict T).prod (directions E)) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hc.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_univ)
  apply mul_left_cancel₀ (direction_mass E).ne'
  calc
    _ = ∫ _ : Dir E, ∫ p in T, F p u ∂volume ∂directions E := by rw [integral_const, smul_eq_mul]
    _ = ∫ v : Dir E, ∫ p in T, F p v ∂volume ∂directions E :=
      integral_congr_ae (Eventually.of_forall fun v => radial_same n s R u v)
    _ = ∫ p in T, ∫ v, F p v ∂directions E := (integral_integral_swap hi).symm
    _ = _ := by
      simp_rw [F, integral_const_mul, spoke_total he]
      rw [integral_mul_const, mul_comm]

-- The line integral is bounded by the mass of the unit-ball sections.
lemma beta_arc (m : ℕ) (t : ℝ) :
    HasDerivAt (fun x => Envelope.arc m 1 x) (beta (m + 1) t) t := by
  have hd := Envelope.arc_deriv m (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id' t) zero_lt_one
  have hh : Envelope.radius 1 t = height t := by simp [Envelope.radius, height]
  simpa only [beta, hh, mul_zero, sub_zero, mul_one, one_mul, div_pow,
    one_pow, div_mul_div_comm, ← pow_add] using hd

lemma beta_bound (m : ℕ) {R : ℝ} (hr : 0 ≤ R) :
    (∫ t in Icc (-R) R, beta (m + 1) t) ≤ Envelope.total m := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => Envelope.arc m 1 x) (f' := beta (m + 1))
    (fun x _ => beta_arc m x) ((beta_cont _).intervalIntegrable (-R) R)
  rw [intervalIntegral.integral_of_le (neg_le_self hr)] at he
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, he]
  exact (sub_le_self _ (Envelope.arc_mem m 1 (-R)).1).trans (Envelope.arc_mem m 1 R).2

def compression (t : ℝ) := t / height t

lemma compression_pos {t : ℝ} (ht : 0 < t) : 0 < compression t := div_pos ht (height_pos _)

lemma compression_deriv (t : ℝ) :
    HasDerivAt compression (1 / height t ^ 3) t := by
  have hd : HasDerivAt height (t / height t) t := by
    have hh : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).fun_pow 2))
    have he : t / height t = 2 * t / (2 * height t) :=
      (mul_div_mul_left t (height t) (by norm_num : (2 : ℝ) ≠ 0)).symm
    rw [he]
    exact hh.sqrt (show (1 : ℝ) + t ^ 2 ≠ 0 by positivity)
  have hh := (hasDerivAt_id' t).fun_div hd (height_pos t).ne'
  have he : (1 * height t - t * (t / height t)) / height t ^ 2 = 1 / height t ^ 3 := by
    have hp := height_pos t
    field_simp
    nlinarith only [height_sq t]
  rw [he] at hh
  exact hh

lemma radial_primitive {n : ℕ} (hn : 0 < n) (t : ℝ) :
    HasDerivAt (fun x => compression x ^ n / (n : ℝ)) (t ^ (n - 1) * beta n t) t := by
  have hd := ((compression_deriv t).pow n).div_const (n : ℝ)
  have he : ((n : ℝ) * compression t ^ (n - 1) * (1 / height t ^ 3)) / (n : ℝ) =
      t ^ (n - 1) * beta n t := by
    have h : (n : ℝ) ≠ 0 := by positivity
    rw [mul_assoc, mul_div_cancel_left₀ _ h, compression, div_pow, div_mul_div_comm,
      mul_one, ← pow_add, show n - 1 + 3 = n + 2 by omega, beta]
    ring
  rw [he] at hd
  exact hd

lemma radial_interval {n : ℕ} (hn : 0 < n) {R : ℝ} (hr : 0 < R) :
    (∫ t in Ioc 0 R, t ^ (n - 1) * beta n t) = compression R ^ n / (n : ℝ) := by
  have hc : Continuous (fun t : ℝ => t ^ (n - 1) * beta n t) :=
    (continuous_id.pow _).mul (beta_cont _)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => radial_primitive hn x) (hc.intervalIntegrable 0 R)
  rw [intervalIntegral.integral_of_le hr.le] at he
  simpa only [show compression 0 = 0 by simp [compression], zero_pow hn.ne', zero_div, sub_zero]
    using he

lemma radial_mass [Nontrivial E] {n : ℕ} (he : Module.finrank ℝ E = n)
    {R : ℝ} (hr : 0 < R) :
    (∫ p in Metric.closedBall (0 : E) R, beta n ‖p‖) = ballMass E * compression R ^ n := by
  have hn : 0 < n := he ▸ Module.finrank_pos
  have hi := integral_fun_norm_addHaar (volume : Measure E) ((Iic R).indicator (beta n))
  have hu : (fun p : E => (Iic R).indicator (beta n) ‖p‖) =
      (Metric.closedBall (0 : E) R).indicator (fun p => beta n ‖p‖) := by
    funext p
    simp [indicator, Metric.mem_closedBall]
  have hu' : (fun t : ℝ => t ^ (n - 1) • (Iic R).indicator (beta n) t) =
      (Iic R).indicator (fun t => t ^ (n - 1) * beta n t) := by
    funext t
    by_cases ht : t ∈ Iic R <;> simp [ht]
  rw [hu, integral_indicator Metric.isClosed_closedBall.measurableSet, he, hu',
    setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, radial_interval hn hr] at hi
  rw [hi, ballMass, nsmul_eq_mul, smul_eq_mul]
  have h : (n : ℝ) ≠ 0 := by positivity
  field_simp <;> ring

lemma compression_limit : Tendsto compression atTop (𝓝 1) := by
  have hc : Continuous (fun t : ℝ => 1 / height t) :=
    continuous_const.div height_cont fun _ => (height_pos _).ne'
  have ht : Tendsto (fun t : ℝ => 1 / height t⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, height, zero_pow (by norm_num : 2 ≠ 0), add_zero,
      Real.sqrt_one, div_one] using (hc.tendsto 0).comp tendsto_inv_atTop_zero
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  apply (sq_eq_sq₀ (one_div_pos.mpr (height_pos _)).le (compression_pos ht).le).mp
  rw [compression, div_pow, div_pow, height_sq, height_sq, one_pow, inv_pow]
  field_simp <;> ring

lemma weight_mass [Nontrivial E] {n : ℕ} (he : Module.finrank ℝ E = n)
    {R a : ℝ} (hr : 0 < R) (ha : 0 < a) :
    (∫ p in Metric.closedBall (0 : E) R, weight n (a * compression R) p) =
      ballMass E / a ^ n := by
  unfold weight
  rw [integral_div, radial_mass he hr, mul_pow, mul_div_mul_right _ _
    (pow_pos (compression_pos hr) _).ne']

lemma supply [Nontrivial E] {A : Set E} (ho : IsOpen A) (hb : Bornology.IsBounded A)
    (hn : A.Nonempty) {n : ℕ} (he : Module.finrank ℝ E = n) {a R : ℝ}
    (ha : 0 < a) (hv : ballMass E / a ^ n = volume.real A) (hr : 0 < R) :
    ∃ d : Potential E, Transfer d A (Metric.closedBall 0 R) (weight n (a * compression R)) :=
  transfer ho.measurableSet hb hn (isCompact_closedBall _ _)
    ⟨0, Metric.mem_closedBall_self hr.le⟩ (convex_closedBall _ _) (weight_cont _ _)
    (fun p => (weight_pos _ (mul_pos ha (compression_pos hr)) p).le)
    ((weight_mass he hr ha).trans hv)

section Linearizations

-- When both derivatives are invertible, the target differential factors
-- through the source differential by a positive definite operator.
lemma relative (d : Potential E) {z : E} (hx : z ∈ d.regX) (hy : z ∈ d.regY) :
    ∃ H : E →L[ℝ] E, (H : E →ₗ[ℝ] E).IsPositive ∧ H.comp (d.DX z) = d.DY z := by
  let e := (d.DX z).toContinuousLinearEquivOfDetNeZero hx.2
  let H := (d.DY z).comp (e.symm : E →L[ℝ] E)
  have he (v : E) : e v = d.DX z v :=
    ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply _ _ _
  have hh (v : E) : H (e v) = d.DY z v := by
    change d.DY z (e.symm (e v)) = _
    rw [e.symm_apply_apply]
  refine ⟨H, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    obtain ⟨v, rfl⟩ := e.surjective x
    obtain ⟨w, rfl⟩ := e.surjective y
    have ha : e v = v - d.DY z v := by
      rw [he, eq_sub_iff_add_eq, d.derivative_add hx hy]
    have hb : e w = w - d.DY z w := by
      rw [he, eq_sub_iff_add_eq, d.derivative_add hx hy]
    change inner ℝ (H (e v)) (e w) = inner ℝ (e v) (H (e w))
    rw [hh, hh, ha, hb, inner_sub_right, inner_sub_left, d.symmetric_Y hy.1.hasFDerivAt v w]
  · intro x
    obtain ⟨v, rfl⟩ := e.surjective x
    change 0 ≤ inner ℝ (H (e v)) (e v)
    rw [hh, he, real_inner_comm]
    exact d.derivative_mono hx hy v
  · ext v
    rw [ContinuousLinearMap.comp_apply, ← he, hh]

def mix (d : Potential E) (u : Dir E) (z : E) :=
  d.X z + inner ℝ (u : E) (d.Y z - d.X z) • (u : E)

lemma mix_cont (d : Potential E) : Continuous (Function.uncurry (mix d)) := by
  let c : Continuous (fun p : Dir E × E => (p.1 : E)) :=
    continuous_subtype_val.comp continuous_fst
  exact (d.contX.comp continuous_snd).add
    ((c.inner ((d.contY.sub d.contX).comp continuous_snd)).smul c)

lemma mix_axis (d : Potential E) (u : Dir E) (z : E) :
    inner ℝ (u : E) (mix d u z) = inner ℝ (u : E) (d.Y z) := by
  rw [mix, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, dir_unit,
    inner_sub_right, one_pow, mul_one]
  abel

lemma mix_proj (d : Potential E) (u : Dir E) (z : E) :
    proj (u : E) (mix d u z) = proj (u : E) (d.X z) := by
  apply Subtype.ext
  rw [proj_val (dir_unit u), proj_val (dir_unit u), mix_axis, mix, inner_sub_right, sub_smul]
  abel

lemma mix_inj (d : Potential E) (u : Dir E) (A : Set E) : InjOn (mix d u) (d.both A) := by
  intro z hz w _ h
  have he : inner ℝ (u : E) (d.Y z - d.Y w) = 0 := by
    rw [inner_sub_right, ← mix_axis, ← mix_axis d u w, h, sub_self]
  have hv : d.X z - d.X w =
      inner ℝ (u : E) (d.Y w - d.X w) • (u : E) -
      inner ℝ (u : E) (d.Y z - d.X z) • (u : E) := by
    unfold mix at h
    rw [sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm] using h
  apply d.equality hz.1.1 hz.2
  rw [hv, inner_sub_left, real_inner_smul_left, real_inner_smul_left, he, mul_zero,
    mul_zero, sub_self]

abbrev Dmix (d : Potential E) (u : Dir E) (z : E) := fderiv ℝ (mix d u) z

lemma mix_diff (d : Potential E) (u : Dir E) {z : E} (hx : z ∈ d.regX) (hy : z ∈ d.regY) :
    HasFDerivAt (mix d u)
      (d.DX z + ((innerSL ℝ (u : E)).comp (d.DY z - d.DX z)).smulRight (u : E)) z :=
  hx.1.hasFDerivAt.add
    (((innerSL ℝ (u : E)).hasFDerivAt.comp z (hy.1.hasFDerivAt.sub hx.1.hasFDerivAt)).smul_const
      (u : E))

lemma mix_det (d : Potential E) (u : Dir E) {z : E} (hx : z ∈ d.regX) (hy : z ∈ d.regY)
    {H : E →L[ℝ] E} (he : H.comp (d.DX z) = d.DY z) :
    (Dmix d u z).det = inner ℝ (u : E) (H (u : E)) * (d.DX z).det := by
  let l := (innerSL ℝ (u : E)).comp (H - ContinuousLinearMap.id ℝ E)
  have hm : Dmix d u z = (update (u : E) l).comp (d.DX z) := by
    rw [Dmix, (mix_diff d u hx hy).fderiv, ← he]
    ext x <;> rfl
  have hl : 1 + l (u : E) = inner ℝ (u : E) (H (u : E)) := by
    change 1 + inner ℝ (u : E) (H (u : E) - (u : E)) = _
    rw [inner_sub_right, real_inner_self_eq_norm_sq, dir_unit, one_pow]
    ring
  rw [hm, det_comp, det_update, hl]

lemma mix_factor (d : Potential E) {z : E} (hx : z ∈ d.regX) (hy : z ∈ d.regY) :
    ∃ L : E →ₗ[ℝ] E, 0 < L.normDet ∧ L.normDet ^ 2 * d.jX z = d.jY z ∧
      ∀ u : Dir E, |(Dmix d u z).det| = ‖L (u : E)‖ ^ 2 * d.jX z := by
  obtain ⟨H, hp, he⟩ := relative d hx hy
  obtain ⟨L, hL, hl⟩ := positive_factor hp
  change L.normDet ^ 2 = H.det at hL
  have hd : L.normDet ^ 2 * d.jX z = d.jY z := by
    unfold Potential.jX Potential.jY
    rw [← he, det_comp, abs_mul, ← hL, abs_of_nonneg (sq_nonneg L.normDet)]
  have hpos : 0 < L.normDet := by
    refine L.normDet_nonneg.lt_of_ne ?_
    intro hz
    have : 0 < d.jY z := abs_pos.mpr hy.2
    rw [← hd, ← hz] at this
    norm_num at this
  refine ⟨L, hpos, hd, fun u => ?_⟩
  have hL' : ‖L (u : E)‖ ^ 2 = inner ℝ (u : E) (H (u : E)) := hl _
  rw [mix_det d u hx hy he, abs_mul, ← hL', abs_of_nonneg (sq_nonneg ‖L (u : E)‖)] <;> rfl

def flux (n : ℕ) (d : Potential E) (u : Dir E) (z : E) :=
  |(Dmix d u z).det| * beta n (inner ℝ (u : E) (d.Y z))

lemma flux_nonneg (n : ℕ) (d : Potential E) (u : Dir E) (z : E) :
    0 ≤ flux n d u z := mul_nonneg (abs_nonneg _) (beta_pos _ _).le

lemma flux_measurable (n : ℕ) (d : Potential E) : Measurable (Function.uncurry (flux n d)) := by
  have hd := measurable_fderiv_with_param ℝ (mix_cont d)
  have hc : Continuous (fun p : Dir E × E => beta n (inner ℝ (p.1 : E) (d.Y p.2))) :=
    (beta_cont n).comp
      ((continuous_subtype_val.comp continuous_fst).inner (d.contY.comp continuous_snd))
  exact (ContinuousLinearMap.continuous_det.measurable.comp hd).norm.mul hc.measurable

end Linearizations

section Cylinders

variable {A : Set E} {R : ℝ}

def cylinder (A : Set E) (u : Dir E) (I : Set ℝ) : Set E :=
  {x | proj (u : E) x ∈ proj (u : E) '' A ∧ inner ℝ (u : E) x ∈ I}

lemma axial (u : Dir E) (p : screen (u : E) × ℝ) :
    inner ℝ (u : E) (Slicing.assemble (u : E) p) = p.2 := by
  have hp : inner ℝ (u : E) (p.1 : E) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.1.property
  change inner ℝ (u : E) ((p.1 : E) + p.2 • (u : E)) = _
  rw [inner_add_right, real_inner_smul_right, hp, real_inner_self_eq_norm_sq, dir_unit,
    one_pow, mul_one, zero_add]

lemma assemble_emb (u : Dir E) : MeasurableEmbedding (Slicing.assemble (u : E)) := by
  apply (Slicing.assemble (u : E)).continuous_of_finiteDimensional.measurableEmbedding
  intro p q h
  apply Prod.ext
  · exact (Slicing.proj_assemble _ p).symm.trans
      ((congrArg (proj (u : E)) h).trans (Slicing.proj_assemble _ q))
  · exact (axial u p).symm.trans ((congrArg (inner ℝ (u : E)) h).trans (axial u q))

lemma cylinder_pre (A : Set E) (u : Dir E) (I : Set ℝ) :
    Slicing.assemble (u : E) ⁻¹' cylinder A u I = (proj (u : E) '' A) ×ˢ I := by
  ext p
  change (Slicing.π₀ (u : E) (Slicing.assemble (u : E) p) ∈ proj (u : E) '' A ∧
    inner ℝ (u : E) (Slicing.assemble (u : E) p) ∈ I) ↔ _
  rw [Slicing.proj_assemble, axial] <;> rfl

lemma cylinder_volume (A : Set E) (u : Dir E) (I : Set ℝ) :
    volume (cylinder A u I) = volume (proj (u : E) '' A) * volume I := by
  rw [← (assemble_preserving (dir_unit u)).measure_preimage_emb (assemble_emb u),
    cylinder_pre, Measure.prod_prod]

lemma cylinder_integral (A : Set E) (u : Dir E) (I : Set ℝ) (b : ℝ → ℝ) :
    (∫ x in cylinder A u I, b (inner ℝ (u : E) x)) =
      volume.real (proj (u : E) '' A) * ∫ t in I, b t := by
  rw [← (assemble_preserving (dir_unit u)).setIntegral_preimage_emb (assemble_emb u)
    (fun x => b (inner ℝ (u : E) x)), cylinder_pre, ← Measure.prod_restrict]
  simp_rw [axial]
  rw [integral_fun_snd, measureReal_restrict_apply_univ, smul_eq_mul]

lemma shadow_bdd (hb : Bornology.IsBounded A) (u : Dir E) :
    Bornology.IsBounded (proj (u : E) '' A) :=
  (screen (u : E)).lipschitzWith_orthogonalProjectionOnto.isBounded_image hb

lemma cylinder_int (hb : Bornology.IsBounded A) (u : Dir E) (n : ℕ) (R : ℝ) :
    IntegrableOn (fun x => beta n (inner ℝ (u : E) x)) (cylinder A u (Icc (-R) R)) := by
  have hf : volume (cylinder A u (Icc (-R) R)) ≠ ∞ := by
    rw [cylinder_volume]
    exact ENNReal.mul_ne_top (shadow_bdd hb u).measure_lt_top.ne isCompact_Icc.measure_lt_top.ne
  apply Measure.integrableOn_of_bounded (M := 1) hf
    ((beta_cont n).comp (continuous_const.inner continuous_id)).aestronglyMeasurable
  filter_upwards with x
  change ‖beta n (inner ℝ (u : E) x)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_pos (beta_pos _ _), beta, div_le_iff₀ (pow_pos (height_pos _) _),
    one_mul]
  exact one_le_pow₀ (one_le_height _)

lemma mix_range {d : Potential E} (ht : d.target = Metric.closedBall 0 R) (u : Dir E) :
    mix d u '' d.both A ⊆ cylinder A u (Icc (-R) R) := by
  rintro _ ⟨z, hz, rfl⟩
  constructor
  · rw [mix_proj]
    exact mem_image_of_mem _ hz.1.2
  · have hy := d.Y_mem z
    rw [ht, Metric.mem_closedBall, dist_zero_right] at hy
    rw [mix_axis]
    exact abs_le.mp ((abs_real_inner_le_norm _ _).trans (by rwa [dir_unit, one_mul]))

lemma flux_change {d : Potential E} (hm : MeasurableSet (d.both A)) (n : ℕ) (u : Dir E) :
    (∫ z in d.both A, flux n d u z) =
      ∫ x in mix d u '' d.both A, beta n (inner ℝ (u : E) x) := by
  have hd : ∀ z ∈ d.both A, HasFDerivWithinAt (mix d u) (Dmix d u z) (d.both A) z :=
    fun _ hz => (mix_diff d u hz.1.1 hz.2).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hm hd (mix_inj d u A)]
  simp only [flux, mix_axis, smul_eq_mul]

lemma flux_int {d : Potential E} (hm : MeasurableSet (d.both A))
    (hb : Bornology.IsBounded A) (ht : d.target = Metric.closedBall 0 R) (n : ℕ) (u : Dir E) :
    IntegrableOn (flux n d u) (d.both A) := by
  have hd : ∀ z ∈ d.both A, HasFDerivWithinAt (mix d u) (Dmix d u z) (d.both A) z :=
    fun _ hz => (mix_diff d u hz.1.1 hz.2).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hd
    (mix_inj d u A) (fun x => beta n (inner ℝ (u : E) x))).mp
    ((cylinder_int hb u n R).mono_set (mix_range ht u))
  change IntegrableOn (fun z => |(Dmix d u z).det| * beta n (inner ℝ (u : E) (d.Y z))) (d.both A)
  simpa only [mix_axis, smul_eq_mul] using hi

lemma shadow_total (A : Set E) (u : Dir E) :
    volume.real (proj (u : E) '' A) * Envelope.total (dimP (u : E)) =
      ballMass E * projectionRatio A u := by
  change _ = ballMass E * (volume.real (proj (u : E) '' A) / ballMass (screen (u : E)))
  rw [← total_mass (dir_unit u), mul_assoc, mul_div_cancel₀ _ (ballMass_pos _).ne', mul_comm]

lemma flux_le {d : Potential E} (hm : MeasurableSet (d.both A)) (hb : Bornology.IsBounded A)
    (hr : 0 < R) (ht : d.target = Metric.closedBall 0 R)
    {n : ℕ} (he : Module.finrank ℝ E = n) (u : Dir E) :
    (∫ z in d.both A, flux n d u z) ≤ ballMass E * projectionRatio A u := by
  rw [flux_change hm, ← shadow_total]
  calc
    _ ≤ ∫ x in cylinder A u (Icc (-R) R), beta n (inner ℝ (u : E) x) :=
      setIntegral_mono_set (cylinder_int hb u n R)
        (Eventually.of_forall fun _ => (beta_pos _ _).le) (mix_range ht u).eventuallyLE
    _ = volume.real (proj (u : E) '' A) * ∫ t in Icc (-R) R, beta n t :=
      cylinder_integral A u _ (beta n)
    _ ≤ _ := by
      rw [← (dimP_add_one (dir_unit u)).trans he]
      exact mul_le_mul_of_nonneg_left (beta_bound _ hr.le) measureReal_nonneg

lemma projected_mem (u : Dir E) (x : E) :
    proj (u : E) x ∈ proj (u : E) '' A ↔ ∃ t : ℝ, x + t • (u : E) ∈ A := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hv := congrArg (fun z : screen (u : E) => (z : E)) he
    change (proj (u : E) y : E) = (proj (u : E) x : E) at hv
    rw [proj_val (dir_unit u), proj_val (dir_unit u)] at hv
    refine ⟨inner ℝ (u : E) y - inner ℝ (u : E) x, ?_⟩
    have hh : x + (inner ℝ (u : E) y - inner ℝ (u : E) x) • (u : E) = y := by
      rw [sub_smul, show x + (inner ℝ (u : E) y • (u : E) - inner ℝ (u : E) x • (u : E)) =
        (x - inner ℝ (u : E) x • (u : E)) + inner ℝ (u : E) y • (u : E) by abel,
        ← hv, sub_add_cancel]
    rwa [hh]
  · rintro ⟨t, ht⟩
    have hz : proj (u : E) (u : E) = 0 :=
      Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero (𝕜 := ℝ) _
    exact ⟨_, ht, by rw [map_add, map_smul, hz, smul_zero, add_zero]⟩

lemma cylinders_open (ho : IsOpen A) :
    IsOpen {p : Dir E × E | p.2 ∈ cylinder A p.1 (Ioo (-1) 1)} := by
  let V := fun t : ℝ => {p : Dir E × E | p.2 + t • (p.1 : E) ∈ A}
  have hv : ∀ t, IsOpen (V t) := fun t =>
    ho.preimage (continuous_snd.add (continuous_const.smul (continuous_subtype_val.comp
      continuous_fst)))
  have hc : Continuous (fun p : Dir E × E => inner ℝ (p.1 : E) p.2) :=
    (continuous_subtype_val.comp continuous_fst).inner continuous_snd
  have he : {p : Dir E × E | p.2 ∈ cylinder A p.1 (Ioo (-1) 1)} =
      (⋃ t, V t) ∩ (fun p : Dir E × E => inner ℝ (p.1 : E) p.2) ⁻¹' Ioo (-1) 1 := by
    ext p
    simp only [mem_setOf_eq, cylinder, projected_mem, mem_inter_iff, mem_iUnion,
      mem_preimage, V]
  rw [he]
  exact (isOpen_iUnion hv).inter (isOpen_Ioo.preimage hc)

lemma projection_measurable (ho : IsOpen A) : Measurable (projectionRatio A) := by
  have hm : Measurable (fun u : Dir E => volume.real (cylinder A u (Ioo (-1) 1))) :=
    (measurable_measure_prodMk_left (ν := (volume : Measure E))
      (cylinders_open ho).measurableSet).ennreal_toReal
  have he : projectionRatio A = fun u : Dir E =>
      volume.real (cylinder A u (Ioo (-1) 1)) / 2 *
        Envelope.total (Module.finrank ℝ E - 1) / ballMass E := by
    funext u
    have hd : Module.finrank ℝ E - 1 = dimP (u : E) := by
      rw [← dimP_add_one (dir_unit u), Nat.add_sub_cancel]
    have hv : volume.real (cylinder A u (Ioo (-1) 1)) =
        volume.real (proj (u : E) '' A) * 2 := by
      rw [measureReal_def, cylinder_volume, ENNReal.toReal_mul, Real.volume_Ioo, measureReal_def]
      norm_num
    rw [hv, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0), hd, shadow_total,
      mul_div_cancel_left₀ _ (ballMass_pos E).ne']
  rw [he]
  exact ((hm.div_const _).mul_const _).div_const _

lemma ratio_ball (u : Dir E) (z : screen (u : E)) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball z r) =
      r ^ (Module.finrank ℝ E - 1) * ballMass (screen (u : E)) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← dimP_add_one (dir_unit u), Nat.add_sub_cancel] <;> rfl

lemma ratio_upper (hb : Bornology.IsBounded A) : ∃ C : ℝ, ∀ u, projectionRatio A u ≤ C := by
  obtain ⟨R, hR, he⟩ := hb.exists_pos_norm_lt
  refine ⟨R ^ (Module.finrank ℝ E - 1), fun u => ?_⟩
  have hs : proj (u : E) '' A ⊆ Metric.ball 0 R := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact ((screen (u : E)).norm_orthogonalProjectionOnto_apply_le x).trans_lt (he x hx)
  apply (div_le_iff₀ (ballMass_pos (screen (u : E)))).mpr
  exact (measureReal_mono hs measure_ball_ne_top).trans_eq (ratio_ball u _ hR)

lemma ratio_lower_power (ho : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty) :
    ∃ r : ℝ, 0 < r ∧ ∀ u, r ^ (Module.finrank ℝ E - 1) ≤ projectionRatio A u := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨r, hr, ha⟩ := Metric.isOpen_iff.mp ho x hx
  refine ⟨r, hr, fun u => ?_⟩
  have hs : Metric.ball (proj (u : E) x) r ⊆ proj (u : E) '' A := by
    intro z hz
    let y := z - proj (u : E) x
    refine ⟨x + (y : E), ha ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      rwa [Metric.mem_ball, dist_eq_norm] at hz
    · rw [map_add, show proj (u : E) (y : E) = y from
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y]
      dsimp only [y]
      abel
  apply (le_div_iff₀ (ballMass_pos (screen (u : E)))).mpr
  exact (ratio_ball u _ hr).symm.trans_le
    (measureReal_mono hs (shadow_bdd hb u).measure_lt_top.ne)

lemma ratio_lower (ho : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, c ≤ projectionRatio A u := by
  obtain ⟨r, hr, hl⟩ := ratio_lower_power ho hb hn
  exact ⟨_, pow_pos hr _, hl⟩

lemma ratio_int (ho : IsOpen A) (hb : Bornology.IsBounded A) :
    Integrable (projectionRatio A) (directions E) := by
  obtain ⟨C, hc⟩ := ratio_upper hb
  apply (integrable_const C).mono' (projection_measurable ho).aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg
    (show 0 ≤ projectionRatio A u from div_nonneg measureReal_nonneg measureReal_nonneg)]
  exact hc u

lemma inverse_int (ho : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty) :
    Integrable (fun u => 1 / projectionRatio A u) (directions E) := by
  obtain ⟨c, hc, hl⟩ := ratio_lower ho hb hn
  apply (integrable_const (1 / c)).mono'
    (measurable_const.div (projection_measurable ho)).aestronglyMeasurable
  filter_upwards with u
  change ‖1 / projectionRatio A u‖ ≤ 1 / c
  rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (hc.trans_le (hl u)))]
  exact one_div_le_one_div_of_le hc (hl u)

end Cylinders

section Arithmetic

-- Arithmetic-geometric mean for two equal entries and n-2 unit entries.
lemma two_entries {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (n : ℝ) * t ^ 2 ≤ ((n : ℝ) - 2) + 2 * t ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h0 : n ≠ 0 := by omega
    have h : 0 ≤ (t ^ n - t) * (t - 1) := by
      rcases le_total t 1 with he | he
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_of_le_one ht he h0))
          (sub_nonpos.mpr he)
      · exact mul_nonneg (sub_nonneg.mpr (le_self_pow₀ he h0)) (sub_nonneg.mpr he)
    rw [Nat.cast_succ, pow_succ t n]
    linarith only [ih, h, sq_nonneg (t - 1)]

lemma scalar_core {n : ℕ} (hn : 2 ≤ n) {s r a j t : ℝ} (hs : 0 < s) (hr : 0 < r)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (ht2 : t ^ 2 * a = s * r) (htn : t ^ n * r = j)
    (q : ℝ) :
    2 * s * q * r ≤ q ^ 2 * a + s / n * (((n : ℝ) - 2) * r + 2 * j) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : t ^ 2 * (s * r) ≤ s / n * (((n : ℝ) - 2) * r + 2 * j) := by
    rw [← htn, div_mul_eq_mul_div, le_div_iff₀ hn']
    linarith only [mul_le_mul_of_nonneg_right (two_entries hn ht) (mul_pos hs hr).le]
  have he : 2 * s * q * r = 2 * q * (t ^ 2 * a) := by rw [ht2]; ring
  rw [← ht2] at hl
  rw [he]
  linarith only [hl, mul_nonneg (sq_nonneg (q - t ^ 2)) ha]

lemma scalar {n : ℕ} (hn : 2 ≤ n) {s P l b D : ℝ}
    (hs : 0 < s) (hp : 0 < P) (hl : 0 < l) (hb : 0 < b) (hd : 0 < D)
    (he : D ^ 2 = s ^ n * P ^ (n + 2)) (q : ℝ) :
    2 * s * q * (P / l ^ n) ≤ q ^ 2 * (b ^ 2 * (1 / l ^ (n + 2))) +
      s / n * (((n : ℝ) - 2) * (P / l ^ n) + 2 * (D / b ^ n)) := by
  let t := Real.sqrt (s * P) * l / b
  have ht : 0 < t := by unfold t; positivity
  have hr : Real.sqrt (s * P) ^ 2 = s * P := Real.sq_sqrt (mul_pos hs hp).le
  have h2 : t ^ 2 * (b ^ 2 * (1 / l ^ (n + 2))) = s * (P / l ^ n) := by
    rw [pow_add l n 2, show t ^ 2 = s * P * l ^ 2 / b ^ 2 by unfold t; rw [div_pow, mul_pow, hr]]
    field_simp <;> ring
  have hD : Real.sqrt (s * P) ^ n * P = D := by
    apply (sq_eq_sq₀ (by positivity) hd.le).mp
    rw [mul_pow, ← pow_mul, mul_comm n, pow_mul, hr, mul_pow, he, pow_add, mul_assoc]
  have hN : t ^ n * (P / l ^ n) = D / b ^ n := by
    rw [show t ^ n = Real.sqrt (s * P) ^ n * l ^ n / b ^ n by unfold t; rw [div_pow, mul_pow],
      ← hD]
    field_simp <;> ring
  exact scalar_core hn hs (div_pos hp (pow_pos hl _)) (by positivity) ht.le h2 hN q

end Arithmetic

section Comparison

variable {n : ℕ} {d : Potential E} {A : Set E} {s R : ℝ} {q : Dir E → ℝ}

def quadraticTerm (n : ℕ) (d : Potential E) (q : Dir E → ℝ) (u : Dir E) (z : E) :=
  q u ^ 2 * flux n d u z

def linearTerm (n : ℕ) (d : Potential E) (q : Dir E → ℝ) (u : Dir E) (z : E) :=
  q u * (d.jX z * spoke n (d.Y z) u)

def remainder (n : ℕ) (s c : ℝ) (p : E) (L : E →ₗ[ℝ] E) (u : Dir E) :=
  s / n * (((n : ℝ) - 2) * spoke n p u + 2 * kernel n L u) * c

lemma factor_weight {z : E} (hx : z ∈ d.regX) (hs : 0 < s)
    (he : d.jX z = d.jY z * weight n s (d.Y z)) {L : E →ₗ[ℝ] E}
    (hl : L.normDet ^ 2 * d.jX z = d.jY z) :
    L.normDet ^ 2 = s ^ n * height ‖d.Y z‖ ^ (n + 2) := by
  have h0 : 0 < d.jX z := abs_pos.mpr hx.2
  have hp := height_pos ‖d.Y z‖
  rw [← hl, weight, beta, div_div, ← mul_div_assoc, mul_one,
    eq_div_iff (mul_ne_zero (pow_ne_zero _ hp.ne') (pow_ne_zero _ hs.ne'))] at he
  apply mul_right_cancel₀ h0.ne'
  linarith only [he]

lemma point_estimate (hn : 2 ≤ n) (hs : 0 < s) {z : E} (hx : z ∈ d.regX)
    (he : d.jX z = d.jY z * weight n s (d.Y z)) {L : E →ₗ[ℝ] E}
    (hp : 0 < L.normDet) (hl : L.normDet ^ 2 * d.jX z = d.jY z)
    (hf : ∀ u : Dir E, |(Dmix d u z).det| = ‖L (u : E)‖ ^ 2 * d.jX z)
    (q : Dir E → ℝ) (u : Dir E) :
    2 * s * linearTerm n d q u z ≤
      quadraticTerm n d q u z + remainder n s (d.jX z) (d.Y z) L u := by
  have hv := scalar hn hs (height_pos ‖d.Y z‖) (height_pos (inner ℝ (u : E) (d.Y z)))
    (image_pos hp u) hp (factor_weight hx hs he hl) (q u)
  unfold linearTerm quadraticTerm remainder flux kernel spoke
  rw [hf, beta]
  linarith only [mul_le_mul_of_nonneg_right hv (d.jX_nonneg z)]

lemma spoke_cont_right (n : ℕ) (p : E) : Continuous (spoke n p) :=
  (spoke_cont n).comp (continuous_const.prodMk continuous_id)

lemma spoke_cont_left (n : ℕ) (u : Dir E) : Continuous (fun p => spoke n p u) :=
  (spoke_cont n).comp (continuous_id.prodMk continuous_const)

lemma remainder_int (n : ℕ) (s c : ℝ) (p : E) {L : E →ₗ[ℝ] E} (hl : 0 < L.normDet) :
    Integrable (remainder n s c p L) (directions E) :=
  dir_integrable ((continuous_const.mul
    ((continuous_const.mul (spoke_cont_right n p)).add
      (continuous_const.mul (kernel_cont n hl)))).mul continuous_const)

lemma remainder_total [Nontrivial E] (he : Module.finrank ℝ E = n) (s c : ℝ) (p : E)
    {L : E →ₗ[ℝ] E} (hl : 0 < L.normDet) :
    (∫ u, remainder n s c p L u ∂directions E) = s * (directions E).real univ * c := by
  have hn : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < n from he ▸ Module.finrank_pos).ne'
  have a := dir_integrable (spoke_cont_right n p)
  have b := dir_integrable (kernel_cont n hl)
  unfold remainder
  rw [integral_mul_const, integral_const_mul,
    integral_add (a.const_mul ((n : ℝ) - 2)) (b.const_mul 2),
    integral_const_mul, integral_const_mul, spoke_total he, kernel_total he hl]
  field_simp <;> ring

lemma angular_estimate [Nontrivial E] (hn : 2 ≤ n) (he : Module.finrank ℝ E = n) (hs : 0 < s)
    {z : E} (hz : z ∈ d.both A)
    (hw : d.jX z = d.jY z * weight n s (d.Y z))
    (hl : Integrable (fun u => linearTerm n d q u z) (directions E))
    (hq : Integrable (fun u => quadraticTerm n d q u z) (directions E)) :
    2 * s * (∫ u, linearTerm n d q u z ∂directions E) ≤
      (∫ u, quadraticTerm n d q u z ∂directions E) + s * (directions E).real univ * d.jX z := by
  obtain ⟨L, hp, hL, hf⟩ := mix_factor d hz.1.1 hz.2
  have hi := remainder_int n s (d.jX z) (d.Y z) hp
  rw [← remainder_total he s (d.jX z) (d.Y z) hp, ← integral_add hq hi,
    ← integral_const_mul]
  exact integral_mono (hl.const_mul _) (hq.add hi)
    (point_estimate hn hs hz.1.1 hw hp hL hf q)

lemma joint_integrable {F : Dir E → E → ℝ} (hm : Measurable (Function.uncurry F))
    (h0 : ∀ u z, 0 ≤ F u z) {S : Set E} (hi : ∀ u, IntegrableOn (F u) S)
    {B : Dir E → ℝ} (hb : Integrable B (directions E)) (hl : ∀ u, (∫ z in S, F u z) ≤ B u) :
    Integrable (Function.uncurry F) ((directions E).prod (volume.restrict S)) := by
  have hc := hm.aestronglyMeasurable (μ := (directions E).prod (volume.restrict S))
  refine (integrable_prod_iff hc).mpr ⟨Eventually.of_forall hi, ?_⟩
  apply hb.mono' hc.norm.integral_prod_right'
  filter_upwards with u
  change ‖∫ z in S, ‖F u z‖‖ ≤ B u
  have he : (∫ z in S, ‖F u z‖) = ∫ z in S, F u z :=
    integral_congr_ae (Eventually.of_forall fun z => Real.norm_of_nonneg (h0 u z))
  rw [he, Real.norm_of_nonneg (integral_nonneg (h0 u))]
  exact hl u

lemma quadratic_bound (hb : Bornology.IsBounded A) (hr : 0 < R)
    (he : Module.finrank ℝ E = n)
    (h : Transfer d A (Metric.closedBall 0 R) (weight n s)) (q : Dir E → ℝ) (u : Dir E) :
    (∫ z in d.both A, quadraticTerm n d q u z) ≤ ballMass E * (q u ^ 2 * projectionRatio A u) := by
  unfold quadraticTerm
  rw [integral_const_mul, mul_left_comm (ballMass E)]
  exact mul_le_mul_of_nonneg_left (flux_le h.measurable hb hr h.target_eq he u) (sq_nonneg _)

lemma quadratic_int (hb : Bornology.IsBounded A) (hr : 0 < R)
    (he : Module.finrank ℝ E = n) (h : Transfer d A (Metric.closedBall 0 R) (weight n s))
    (hq : Measurable q) (hi : Integrable (fun u => q u ^ 2 * projectionRatio A u) (directions E)) :
    Integrable (Function.uncurry (quadraticTerm n d q))
      ((directions E).prod (volume.restrict (d.both A))) := by
  refine joint_integrable ?_ (fun u z => mul_nonneg (sq_nonneg _) (flux_nonneg n d u z))
    (fun u => Integrable.const_mul (flux_int h.measurable hb h.target_eq n u) (q u ^ 2))
    (hi.const_mul (ballMass E)) (quadratic_bound hb hr he h q)
  exact ((hq.comp measurable_fst).pow_const 2).mul (flux_measurable n d)

lemma linear_value [Nontrivial E] (he : Module.finrank ℝ E = n)
    (h : Transfer d A (Metric.closedBall 0 R) (weight n s))
    (q : Dir E → ℝ) (u : Dir E) :
    (∫ z in d.both A, linearTerm n d q u z) = q u * volume.real A := by
  have ht := h.pull (fun _ => (1 : ℝ))
  simp only [mul_one, h.total] at ht
  unfold linearTerm
  rw [integral_const_mul, h.pull (fun p => spoke n p u), radial_total he s R u, ht]

lemma linear_int [Nontrivial E] (he : Module.finrank ℝ E = n)
    (h : Transfer d A (Metric.closedBall 0 R) (weight n s))
    (hq : Measurable q) (h0 : ∀ u, 0 ≤ q u) (hi : Integrable q (directions E)) :
    Integrable (Function.uncurry (linearTerm n d q))
      ((directions E).prod (volume.restrict (d.both A))) := by
  refine joint_integrable ?_
    (fun u z => mul_nonneg (h0 u) (mul_nonneg (d.jX_nonneg z) (spoke_pos _ _ _).le))
    ?_ (hi.mul_const (volume.real A)) (fun u => (linear_value he h q u).le)
  · have hs : Continuous (fun p : Dir E × E => spoke n (d.Y p.2) p.1) :=
      (spoke_cont n).comp ((d.contY.comp continuous_snd).prodMk continuous_fst)
    exact (hq.comp measurable_fst).mul ((d.jX_measurable.comp measurable_snd).mul hs.measurable)
  · intro u
    have hc : Continuous (fun p : E => weight n s p * spoke n p u) :=
      (weight_cont n s).mul (spoke_cont_left n u)
    have hh := d.Y_int h.measurable inter_subset_right hc
    apply (Integrable.const_mul hh (q u)).congr
    filter_upwards [h.density] with z hz
    rw [hz, mul_assoc (d.jY z)]

lemma comparison_finite [Nontrivial E] (hn : 2 ≤ n) (he : Module.finrank ℝ E = n)
    (hb : Bornology.IsBounded A) (hs : 0 < s) (hr : 0 < R)
    (h : Transfer d A (Metric.closedBall 0 R) (weight n s))
    (hq : Measurable q) (h0 : ∀ u, 0 ≤ q u) (hl : Integrable q (directions E))
    (hi : Integrable (fun u => q u ^ 2 * projectionRatio A u) (directions E)) :
    s * volume.real A * (2 * average (directions E) q - 1) ≤
      ballMass E * average (directions E) (fun u => q u ^ 2 * projectionRatio A u) := by
  have hL := linear_int he h hq h0 hl
  have hQ := quadratic_int hb hr he h hq hi
  let m := (directions E).real univ
  have h1 : (∫ z in d.both A, 2 * s *
        (∫ u, linearTerm n d q u z ∂directions E)) ≤
      ∫ z in d.both A, (∫ u, quadraticTerm n d q u z ∂directions E) + s * m * d.jX z := by
    refine integral_mono_ae (hL.integral_prod_right.const_mul _)
      (hQ.integral_prod_right.add (Integrable.const_mul h.integrable _)) ?_
    filter_upwards [ae_restrict_mem h.measurable, h.density, hL.prod_left_ae, hQ.prod_left_ae]
      with z hz hw h1 h2
    exact angular_estimate hn he hs hz hw h1 h2
  have hQi : Integrable (fun z => ∫ u, quadraticTerm n d q u z ∂directions E)
      (volume.restrict (d.both A)) := hQ.integral_prod_right
  rw [integral_const_mul, integral_add hQi (Integrable.const_mul h.integrable (s * m)),
    integral_const_mul, h.total, ← integral_integral_swap hL, ← integral_integral_swap hQ] at h1
  have h2 : (∫ u, ∫ z in d.both A, quadraticTerm n d q u z ∂volume ∂directions E) ≤
      ∫ u, ballMass E * (q u ^ 2 * projectionRatio A u) ∂directions E :=
    integral_mono hQ.integral_prod_left (hi.const_mul _) (quadratic_bound hb hr he h q)
  simp_rw [linear_value he h] at h1
  rw [integral_mul_const] at h1
  rw [integral_const_mul] at h2
  have hm := direction_mass E
  have ha : m * average (directions E) q = ∫ u, q u ∂directions E :=
    measure_smul_average (directions E) q
  have hb' : m * average (directions E) (fun u => q u ^ 2 * projectionRatio A u) =
      ∫ u, q u ^ 2 * projectionRatio A u ∂directions E :=
    measure_smul_average (directions E) _
  rw [← ha] at h1
  rw [← hb'] at h2
  apply le_of_mul_le_mul_left _ (show 0 < m from hm)
  linarith only [h1, h2]

theorem comparison [Nontrivial E] (hn : 2 ≤ n) (he : Module.finrank ℝ E = n)
    (ho : IsOpen A) (hb : Bornology.IsBounded A) (hnA : A.Nonempty)
    {a : ℝ} (ha : 0 < a) (hv : ballMass E / a ^ n = volume.real A)
    (hq : Measurable q) (h0 : ∀ u, 0 ≤ q u) (hl : Integrable q (directions E))
    (hi : Integrable (fun u => q u ^ 2 * projectionRatio A u) (directions E)) :
    a * volume.real A * (2 * average (directions E) q - 1) ≤
      ballMass E * average (directions E) (fun u => q u ^ 2 * projectionRatio A u) := by
  have ht : Tendsto (fun R : ℝ => a * compression R * volume.real A *
      (2 * average (directions E) q - 1)) atTop
      (𝓝 (a * volume.real A * (2 * average (directions E) q - 1))) := by
    simpa only [mul_one] using
      (((compression_limit.const_mul a).mul_const (volume.real A)).mul_const
        (2 * average (directions E) q - 1))
  apply le_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hr
  obtain ⟨d, hd⟩ := supply ho hb hnA he ha hv hr
  exact comparison_finite hn he hb (mul_pos ha (compression_pos hr)) hr hd hq h0 hl hi

end Comparison

section Consequences

variable {A : Set E} {k n : ℕ}

lemma ordinary [Nontrivial E] (hn : 2 ≤ n) (he : Module.finrank ℝ E = n)
    (ho : IsOpen A) (hb : Bornology.IsBounded A) (ha : A.Nonempty)
    {a : ℝ} (hp : 0 < a) (hv : ballMass E / a ^ n = volume.real A) :
    a * volume.real A ≤ ballMass E * average (directions E) (projectionRatio A) := by
  letI : NeZero (directions E) := ⟨Measure.toSphere_ne_zero volume⟩
  have hi : Integrable (fun u => (1 : ℝ) ^ 2 * projectionRatio A u) (directions E) := by
    simpa only [one_pow, one_mul] using ratio_int ho hb
  have hh := comparison hn he ho hb ha hp hv (q := fun _ => (1 : ℝ))
    measurable_const (fun _ => zero_le_one) (integrable_const _) hi
  norm_num only [average_const, one_pow, one_mul, mul_one, show (2 : ℝ) - 1 = 1 by norm_num] at hh
  exact hh

lemma inverse [Nontrivial E] (hn : 2 ≤ n) (he : Module.finrank ℝ E = n)
    (ho : IsOpen A) (hb : Bornology.IsBounded A) (ha : A.Nonempty)
    (hv : volume.real A = ballMass E) :
    average (directions E) (fun u => 1 / projectionRatio A u) ≤ 1 := by
  let q := fun u => 1 / projectionRatio A u
  have hp (u : Dir E) : 0 < projectionRatio A u :=
    Baseline.projection_positive ho hb ha (screen (u : E))
  have h0 : ∀ u, 0 ≤ q u := fun u => (one_div_pos.mpr (hp u)).le
  have hi : Integrable q (directions E) := inverse_int ho hb ha
  have hm : Measurable q := measurable_const.div (projection_measurable ho)
  have hq : (fun u => q u ^ 2 * projectionRatio A u) = q := by
    funext u
    have h := hp u
    unfold q
    field_simp
  have hw : ballMass E / (1 : ℝ) ^ n = volume.real A := by rw [one_pow, div_one, hv]
  have hh := comparison hn he ho hb ha zero_lt_one hw hm h0 hi (by rw [hq]; exact hi)
  rw [hq, one_mul, hv] at hh
  have hx := le_of_mul_le_mul_left hh (ballMass_pos E)
  change average (directions E) q ≤ 1
  linarith only [hx]

lemma support (he : Module.finrank ℝ E = k + 1) (ho : IsOpen A)
    (hb : Bornology.IsBounded A) (ha : A.Nonempty) :
    (k : ℝ) + 1 + k ≤ ((k : ℝ) + 1) * average (directions E) (projectionRatio A) +
      k * (1 / (volume.real A / ballMass E)) := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_eq_succ he
  by_cases hk : k = 0
  · subst k
    obtain ⟨u, hu⟩ := exists_le_average (Measure.toSphere_ne_zero volume) (ratio_int ho hb)
    obtain ⟨r, _, hr⟩ := ratio_lower_power ho hb ha
    have h := hr u
    rw [he, Nat.add_sub_cancel, pow_zero] at h
    simpa only [Nat.cast_zero, zero_add, add_zero, zero_mul, one_mul] using h.trans hu
  have hn : 2 ≤ k + 1 := by omega
  have hM : 0 < volume.real A :=
    ENNReal.toReal_pos (ho.measure_pos volume ha).ne' hb.measure_lt_top.ne
  have hV := div_pos (ballMass_pos E) hM
  let a := (ballMass E / volume.real A) ^ (((k + 1 : ℕ) : ℝ)⁻¹)
  have hp : 0 < a := Real.rpow_pos_of_pos hV _
  have hx : a ^ (k + 1) = ballMass E / volume.real A :=
    Real.rpow_inv_natCast_pow hV.le (Nat.succ_ne_zero _)
  have hv : ballMass E / a ^ (k + 1) = volume.real A := by
    rw [hx, div_div_cancel₀ (ballMass_pos E).ne']
  have hy : a⁻¹ ^ k ≤ average (directions E) (projectionRatio A) := by
    apply le_of_mul_le_mul_left _ (ballMass_pos E)
    have hh := ordinary hn he ho hb ha hp hv
    refine le_trans (le_of_eq ?_) hh
    rw [← hv, pow_succ a k, inv_pow]
    field_simp <;> ring
  have h1 : 1 + ((k : ℝ) + 1) * (a - 1) ≤ 1 / (volume.real A / ballMass E) := by
    rw [one_div_div, ← hx, ← Nat.cast_succ]
    exact one_add_mul_sub_le_pow (by linarith only [hp]) _
  have h2 := (Baseline.inverse_support hp k).trans (add_le_add le_rfl hy)
  linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (k : ℝ) + 1)]

theorem shadows : ShadowBound := by
  intro n hn A ho hb ha hv c hc
  let E := Ambient n
  let k := n - 2
  have he : Module.finrank ℝ E = k + 2 := by
    rw [finrank_euclideanSpace_fin, Nat.sub_add_cancel hn]
  letI : Nontrivial E := Module.nontrivial_of_finrank_eq_succ he
  let ρ := directions E
  letI : NeZero ρ := ⟨Measure.toSphere_ne_zero (volume : Measure E)⟩
  let P := projectionRatio A
  let I := fun u => 1 / P u
  let D := (k : ℝ) + 1
  let Q := fun u => (D + k - (k : ℝ) * I u) / D
  have hd : 0 < D := by unfold D; positivity
  have hV : volume.real A = ballMass E := by
    rw [ballMass, measureReal_def, measureReal_def, hv]
  have hP : Integrable P ρ := ratio_int ho hb
  have hI : Integrable I ρ := inverse_int ho hb ha
  have hQ : Integrable Q ρ :=
    ((integrable_const _).sub (hI.const_mul (k : ℝ))).div_const D
  have hm : 1 ≤ average ρ P := by
    have h := ordinary (show 2 ≤ k + 2 by omega) he ho hb ha zero_lt_one
      (by rw [one_pow, div_one, hV])
    rw [one_mul, hV] at h
    exact le_of_mul_le_mul_left ((mul_one _).le.trans h) (ballMass_pos E)
  have hi : average ρ I ≤ 1 := inverse (by omega : 2 ≤ k + 2) he ho hb ha hV
  have hq : 1 ≤ average ρ Q := by
    apply Baseline.average_of_inverse_bound hQ hI hd (Nat.cast_nonneg k) hi
    intro u
    simp only [Q, mul_div_cancel₀ _ hd.ne', sub_add_cancel, le_refl]
  refine ⟨fun u => Q u + c * P u, hQ.fun_add (hP.const_mul c),
    lower_average hP hQ hm hq hc, Eventually.of_forall fun u => ?_⟩
  apply add_le_add _ le_rfl
  have hk : dimP (u : E) = k + 1 := Nat.add_right_cancel ((dimP_add_one (dir_unit u)).trans he)
  have hh : D + k ≤ D * secondRatio A u + k * I u :=
    support hk (open_shadow ho _) (shadow_bdd hb u) (ha.image _)
  apply (div_le_iff₀ hd).mpr
  rw [mul_comm _ D]
  exact sub_le_iff_le_add.mpr hh

end Consequences

end

end OMA.Mo221591.Calibration

theorem OMA.solution : type_of% @OMA.S_mo_221591.main :=
  OMA.Mo221591.from_shadows OMA.Mo221591.Calibration.shadows
