import OMAReductions.R_wpc_illumination_conjecture_R1_H2_R2

-- Reduction wpc-illumination-conjecture.R1.H2.R2.H2.R1 of step wpc-illumination-conjecture.R1.H2.R2.H2
-- Credit: @sbkoth

/-
Reduces the 4-dimensional origin-symmetric Hadwiger-Levi covering conjecture by proving
Boltyanski's smooth-body theorem in Lean: every origin-symmetric compact convex body K
in R^4 with nonempty interior and unique supporting hyperplane (up to positive scalar)
at every boundary point is covered by 6 <= 15 strictly smaller homothetic copies of itself
(via Hahn-Banach separation with 5 simplex directions + compactness + 1 interior homothet).

The remaining non-smooth bodies are split into:
- H1: strictly convex non-smooth origin-symmetric bodies in R^4.
- H2: non-strictly-convex non-smooth origin-symmetric non-parallelepiped bodies in R^4.
-/

namespace OMA.R_wpc_illumination_conjecture_R1_H2_R2_H2_R1

open OMA.S_wpc_illumination_conjecture (CoveredBy IsParallelepiped)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private noncomputable def simplexDir : Fin 5 → E4
  | ⟨0, _⟩ => EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  | ⟨1, _⟩ => EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
  | ⟨2, _⟩ => EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
  | ⟨3, _⟩ => EuclideanSpace.single (3 : Fin 4) (1 : ℝ)
  | ⟨4, _⟩ => -(EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
                EuclideanSpace.single (1 : Fin 4) (1 : ℝ) +
                EuclideanSpace.single (2 : Fin 4) (1 : ℝ) +
                EuclideanSpace.single (3 : Fin 4) (1 : ℝ))

private lemma sum_simplexDir : (∑ i : Fin 5, simplexDir i) = 0 := by
  simp only [Fin.sum_univ_five, simplexDir]
  abel

private lemma exists_neg_on_simplexDir {f : E4 →L[ℝ] ℝ} (hf : f ≠ 0) :
    ∃ i : Fin 5, f (simplexDir i) < 0 := by
  by_contra h
  push Not at h
  have hsum : ∑ i : Fin 5, f (simplexDir i) = 0 := by
    rw [← map_sum, sum_simplexDir, map_zero]
  have hall : ∀ i : Fin 5, f (simplexDir i) = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp hsum i (Finset.mem_univ i)
  apply hf
  ext x
  have hx : x = ∑ j : Fin 4, x j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum]
  simp only [zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  have hj : f (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    fin_cases j
    · exact hall ⟨0, by omega⟩
    · exact hall ⟨1, by omega⟩
    · exact hall ⟨2, by omega⟩
    · exact hall ⟨3, by omega⟩
  rw [hj, mul_zero]

private lemma zero_mem_interior_of_symm {K : Set E4}
    (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hsym : ∀ x : E4, x ∈ K ↔ -x ∈ K) : (0 : E4) ∈ interior K := by
  obtain ⟨z, hz⟩ := hint
  have hneg : -z ∈ interior K := by
    have hKeq : (fun x : E4 => -x) ⁻¹' K = K := by
      ext x
      exact (hsym x).symm
    have hpre : -z ∈ (Homeomorph.neg E4) ⁻¹' interior K := by simpa using hz
    rw [(Homeomorph.neg E4).preimage_interior] at hpre
    have : (Homeomorph.neg E4) ⁻¹' K = K := hKeq
    rwa [this] at hpre
  have h0 : (0 : E4) = (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (-z) := by
    simp
  rw [h0]
  exact hconv.interior (by exact hz) (by exact hneg) (by norm_num) (by norm_num) (by norm_num)

private lemma exists_inward_dir_of_smooth {K : Set E4}
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (hint : (interior K).Nonempty)
    (hsmooth : ∀ x ∈ frontier K, ∀ (f g : E4 →L[ℝ] ℝ),
      f ≠ 0 → g ≠ 0 → (∀ y ∈ K, f y ≤ f x) → (∀ y ∈ K, g y ≤ g x) →
      ∃ c : ℝ, 0 < c ∧ g = c • f)
    {x : E4} (hx : x ∈ frontier K) :
    ∃ (i : Fin 5) (t : ℝ), 0 < t ∧ x + t • simplexDir i ∈ interior K := by
  have hxK : x ∈ K := hcomp.isClosed.closure_eq ▸ hx.1
  have hxnot : x ∉ interior K := hx.2
  -- First obtain some nonzero supporting functional f at x.
  obtain ⟨f, u0, hf_lt, hf_le⟩ :=
    geometric_hahn_banach_open hconv.interior isOpen_interior (convex_singleton x)
      (Set.disjoint_singleton_right.mpr hxnot)
  have hcl : closure (interior K) = K := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint, hcomp.isClosed.closure_eq]
  have hf_K : ∀ y ∈ K, f y ≤ u0 := by
    intro y hy
    rw [← hcl] at hy
    exact closure_minimal (fun z hz => (hf_lt z hz).le) (isClosed_le f.continuous continuous_const) hy
  have hf_eq : f x = u0 := le_antisymm (hf_K x hxK) (hf_le x (Set.mem_singleton x))
  have hf_ne : f ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := hint
    have := hf_lt z hz
    simp only [h0, zero_apply] at this
    have := hf_le x (Set.mem_singleton x)
    simp only [h0, zero_apply] at this
    linarith
  have hf_supp : ∀ y ∈ K, f y ≤ f x := fun y hy => by rw [hf_eq]; exact hf_K y hy
  -- Pick a simplex direction with f (v i) < 0.
  obtain ⟨i, hfi⟩ := exists_neg_on_simplexDir hf_ne
  refine ⟨i, ?_⟩
  by_contra hno
  push Not at hno
  -- The closed ray R = {x + t • v i | 0 ≤ t} is convex and disjoint from interior K.
  let R : Set E4 := {z | ∃ t : ℝ, 0 ≤ t ∧ z = x + t • simplexDir i}
  have hR_conv : Convex ℝ R := by
    rintro _ ⟨t1, ht1, rfl⟩ _ ⟨t2, ht2, rfl⟩ a b ha hb hab
    refine ⟨a * t1 + b * t2, by nlinarith, ?_⟩
    calc
      a • (x + t1 • simplexDir i) + b • (x + t2 • simplexDir i)
          = (a + b) • x + (a * t1 + b * t2) • simplexDir i := by
            simp [smul_add, add_smul, smul_smul]; abel
      _ = x + (a * t1 + b * t2) • simplexDir i := by rw [hab, one_smul]
  have hdisj : Disjoint (interior K) R := by
    rw [Set.disjoint_left]
    rintro z hz ⟨t, ht, rfl⟩
    by_cases ht0 : t = 0
    · simp only [ht0, zero_smul, add_zero] at hz
      exact hxnot hz
    · exact hno t (lt_of_le_of_ne ht (Ne.symm ht0)) hz
  obtain ⟨g, u, hg_lt, hg_le⟩ :=
    geometric_hahn_banach_open hconv.interior isOpen_interior hR_conv hdisj
  have hg_K : ∀ y ∈ K, g y ≤ u := by
    intro y hy
    rw [← hcl] at hy
    exact closure_minimal (fun z hz => (hg_lt z hz).le) (isClosed_le g.continuous continuous_const) hy
  have hxR : x ∈ R := ⟨0, le_rfl, by simp⟩
  have hg_eq : g x = u := le_antisymm (hg_K x hxK) (hg_le x hxR)
  have hg_ne : g ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := hint
    have h1 := hg_lt z hz
    have h2 := hg_le x hxR
    simp only [h0, zero_apply] at h1 h2
    linarith
  have hg_supp : ∀ y ∈ K, g y ≤ g x := fun y hy => by rw [hg_eq]; exact hg_K y hy
  have h1R : x + (1 : ℝ) • simplexDir i ∈ R := ⟨1, zero_le_one, rfl⟩
  have hgv_nonneg : 0 ≤ g (simplexDir i) := by
    have := hg_le _ h1R
    rw [map_add, one_smul, ← hg_eq] at this
    linarith
  obtain ⟨c, hcpos, rfl⟩ := hsmooth x hx f g hf_ne hg_ne hf_supp hg_supp
  simp only [smul_apply, smul_eq_mul] at hgv_nonneg
  nlinarith

private lemma interior_mem_of_ray {K : Set E4} (hconv : Convex ℝ K)
    {x v : E4} {r t : ℝ} (hx : x ∈ K) (ht : x + t • v ∈ interior K)
    (hrpos : 0 < r) (hrt : r ≤ t) : x + r • v ∈ interior K := by
  have htpos : 0 < t := lt_of_lt_of_le hrpos hrt
  have hratio_pos : 0 < r / t := div_pos hrpos htpos
  have hratio_le : r / t ≤ 1 := (div_le_one htpos).mpr hrt
  have heq : x + r • v = (1 - r / t) • x + (r / t) • (x + t • v) := by
    rw [smul_add, smul_smul]
    have : r / t * t = r := div_mul_cancel₀ r (ne_of_gt htpos)
    rw [this, ← add_assoc, ← add_smul]
    simp
  rw [heq]
  exact hconv.combo_self_interior_mem_interior hx ht (by linarith) hratio_pos (by ring)

private lemma scale_mem_interior_mono {K : Set E4} (hconv : Convex ℝ K)
    (h0 : (0 : E4) ∈ interior K) {y : E4} {s1 s2 : ℝ}
    (hs1 : 0 < s1) (hs12 : s1 ≤ s2)
    (hy : y ∈ (fun x => s1 • x) '' interior K) :
    y ∈ (fun x => s2 • x) '' interior K := by
  obtain ⟨z, hz, rfl⟩ := hy
  have hs2 : 0 < s2 := lt_of_lt_of_le hs1 hs12
  refine ⟨(s1 / s2) • z, ?_, ?_⟩
  · have h := hconv.interior hz h0 (div_nonneg hs1.le hs2.le)
      (sub_nonneg.mpr ((div_le_one hs2).mpr hs12)) (add_sub_cancel (s1 / s2) 1)
    simpa using h
  · dsimp only; rw [smul_smul, mul_div_cancel₀ _ (ne_of_gt hs2)]

private lemma exists_scale_mem_interior {K : Set E4} (_h0 : (0 : E4) ∈ interior K)
    {y : E4} (hy : y ∈ interior K) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, y ∈ (fun x => s • x) '' interior K := by
  have hcont : Continuous (fun c : ℝ => c • y) := continuous_id.smul continuous_const
  have hopen : IsOpen ((fun c : ℝ => c • y) ⁻¹' interior K) := isOpen_interior.preimage hcont
  have h1 : (1 : ℝ) ∈ (fun c : ℝ => c • y) ⁻¹' interior K := by simpa using hy
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen 1 h1
  let c : ℝ := 1 + δ / 2
  have hc_gt : 1 < c := by dsimp [c]; linarith
  have hc_mem : c • y ∈ interior K := by
    apply hball
    simp only [Metric.mem_ball, Real.dist_eq, c]
    rw [show 1 + δ / 2 - 1 = δ / 2 by ring, abs_of_pos (by linarith)]
    linarith
  have hcpos : 0 < c := by linarith
  refine ⟨c⁻¹, ⟨inv_pos.mpr hcpos, inv_lt_one_of_one_lt₀ hc_gt⟩, ⟨c • y, hc_mem, ?_⟩⟩
  dsimp only; rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hcpos), one_smul]

private lemma smooth_coveredBy_15 {K : Set E4}
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (hint : (interior K).Nonempty)
    (hsym : ∀ x : E4, x ∈ K ↔ -x ∈ K)
    (hsmooth : ∀ x ∈ frontier K, ∀ (f g : E4 →L[ℝ] ℝ),
      f ≠ 0 → g ≠ 0 → (∀ y ∈ K, f y ≤ f x) → (∀ y ∈ K, g y ≤ g x) →
      ∃ c : ℝ, 0 < c ∧ g = c • f) :
    CoveredBy K (2 ^ 4 - 1) := by
  have h0 : (0 : E4) ∈ interior K := zero_mem_interior_of_symm hconv hint hsym
  have hfront_comp : IsCompact (frontier K) :=
    hcomp.of_isClosed_subset isClosed_frontier (by
      intro x hx; rw [← hcomp.isClosed.closure_eq]; exact hx.1)
  -- Step 1: Extract uniform r > 0 such that every x ∈ frontier K has some i with x + r • v i ∈ int K.
  have hopen_r : ∀ (i : Fin 5) (t : ℝ), IsOpen {x : E4 | x + t • simplexDir i ∈ interior K} :=
    fun i t => isOpen_interior.preimage (continuous_id.add continuous_const)
  have hcov_r : frontier K ⊆
      ⋃ p : {p : Fin 5 × ℝ // 0 < p.2}, {x : E4 | x + p.1.2 • simplexDir p.1.1 ∈ interior K} := by
    intro x hx
    obtain ⟨i, t, htpos, hmem⟩ := exists_inward_dir_of_smooth hconv hcomp hint hsmooth hx
    exact Set.mem_iUnion.mpr ⟨⟨(i, t), htpos⟩, hmem⟩
  obtain ⟨Fr, hFr⟩ := hfront_comp.elim_finite_subcover
    (fun p : {p : Fin 5 × ℝ // 0 < p.2} => {x : E4 | x + p.1.2 • simplexDir p.1.1 ∈ interior K})
    (fun p => hopen_r p.1.1 p.1.2) hcov_r
  have hFr_ne : Fr.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp only [hemp, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.subset_empty_iff] at hFr
    -- Compact nonempty set in E4 has nonempty frontier.
    have hK_ne : K.Nonempty := hint.mono interior_subset
    have hnot_univ : K ≠ Set.univ := by
      intro hu
      rw [hu] at hcomp
      have hnc : ¬ CompactSpace E4 := not_compactSpace_iff.mpr (by infer_instance : NoncompactSpace E4)
      exact hnc ⟨by simpa [isCompact_univ_iff] using hcomp⟩
    have hfr_ne : (frontier K).Nonempty := by
      by_contra hfe
      rw [Set.not_nonempty_iff_eq_empty] at hfe
      have hclop : IsClopen K := isClopen_iff_frontier_eq_empty.mpr hfe
      rcases isClopen_iff.mp hclop with h1 | h2
      · exact hK_ne.ne_empty h1
      · exact hnot_univ h2
    exact hfr_ne.ne_empty hFr
  let r : ℝ := (Fr.image (fun p => p.1.2)).min' (hFr_ne.image _)
  have hrpos : 0 < r := by
    have hmem := Finset.min'_mem (Fr.image (fun p => p.1.2)) (hFr_ne.image _)
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem
    dsimp [r]; rw [← hp]; exact p.2
  have hfront_r : ∀ x ∈ frontier K, ∃ i : Fin 5, x + r • simplexDir i ∈ interior K := by
    intro x hx
    have hx' := hFr hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hx'
    obtain ⟨p, hpFr, hp_mem⟩ := hx'
    have hle : r ≤ p.1.2 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hpFr)
    have hxK : x ∈ K := hcomp.isClosed.closure_eq ▸ hx.1
    exact ⟨p.1.1, interior_mem_of_ray hconv hxK hp_mem hrpos hle⟩
  -- Step 2: Extract uniform s ∈ (0, 1) covering frontier K by 5 translates s • int K - r • v i.
  let U : Fin 5 → ℝ → Set E4 :=
    fun i s => (fun z => s • z - r • simplexDir i) '' interior K
  have hU_open : ∀ i s, s ≠ 0 → IsOpen (U i s) := by
    intro i s hs
    let e : E4 ≃ₜ E4 :=
      (Homeomorph.smulOfNeZero s hs).trans (Homeomorph.subRight (r • simplexDir i))
    have : U i s = e '' interior K := by
      ext y; simp [U, e, Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply]
    rw [this]
    exact e.isOpenMap _ isOpen_interior
  have hcov_s : frontier K ⊆
      ⋃ p : {p : Fin 5 × ℝ // p.2 ∈ Set.Ioo (0 : ℝ) 1}, U p.1.1 p.1.2 := by
    intro x hx
    obtain ⟨i, hxi⟩ := hfront_r x hx
    obtain ⟨s, hs, ⟨z, hz, hz_eq⟩⟩ := exists_scale_mem_interior h0 hxi
    refine Set.mem_iUnion.mpr ⟨⟨(i, s), hs⟩, ⟨z, hz, ?_⟩⟩
    dsimp only at hz_eq ⊢
    rw [hz_eq]; abel
  obtain ⟨Fs, hFs⟩ := hfront_comp.elim_finite_subcover
    (fun p : {p : Fin 5 × ℝ // p.2 ∈ Set.Ioo (0 : ℝ) 1} => U p.1.1 p.1.2)
    (fun p => hU_open p.1.1 p.1.2 (ne_of_gt p.2.1)) hcov_s
  let s : ℝ := if h : Fs.Nonempty then (Fs.image (fun p => p.1.2)).max' (h.image _) else (1 / 2 : ℝ)
  have hs_mem : s ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [s]
    split_ifs with h
    · have hm := Finset.max'_mem (Fs.image (fun p => p.1.2)) (h.image _)
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hm
      rw [← hp]; exact p.2
    · constructor <;> norm_num
  have hfront_cov : frontier K ⊆ ⋃ i : Fin 5, U i s := by
    intro x hx
    have hx' := hFs hx
    simp only [Set.mem_iUnion] at hx'
    obtain ⟨p, hpFs, hp_mem⟩ := hx'
    have hFs_ne : Fs.Nonempty := ⟨p, hpFs⟩
    have hle : p.1.2 ≤ s := by
      dsimp [s]; rw [dif_pos hFs_ne]
      exact Finset.le_max' (Fs.image (fun p => p.1.2)) _ (Finset.mem_image_of_mem (fun p => p.1.2) hpFs)
    refine Set.mem_iUnion.mpr ⟨p.1.1, ?_⟩
    obtain ⟨z, hz, rfl⟩ := hp_mem
    have hscaled : p.1.2 • z ∈ (fun w => s • w) '' interior K :=
      scale_mem_interior_mono hconv h0 p.2.1 hle ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hw_eq⟩ := hscaled
    exact ⟨w, hw, by dsimp only at hw_eq ⊢; rw [hw_eq]⟩
  -- Step 3: Cover the remaining compact subset of interior K by one homothet t • K.
  let V : Set E4 := ⋃ i : Fin 5, U i s
  have hV_open : IsOpen V := isOpen_iUnion fun i => hU_open i s (ne_of_gt hs_mem.1)
  have hrem_comp : IsCompact (K \ V) := hcomp.diff hV_open
  have hrem_sub : K \ V ⊆ interior K := by
    rintro x ⟨hxK, hxV⟩
    by_contra hnot
    exact hxV (hfront_cov ⟨subset_closure hxK, hnot⟩)
  have hcov_t : K \ V ⊆ ⋃ t : {t : ℝ // t ∈ Set.Ioo (0 : ℝ) 1}, (fun w => t.1 • w) '' interior K := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := exists_scale_mem_interior h0 (hrem_sub hx)
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hxt⟩
  obtain ⟨Ft, hFt⟩ := hrem_comp.elim_finite_subcover
    (fun t : {t : ℝ // t ∈ Set.Ioo (0 : ℝ) 1} => (fun w => t.1 • w) '' interior K)
    (fun t => (Homeomorph.smulOfNeZero t.1 (ne_of_gt t.2.1)).isOpenMap _ isOpen_interior) hcov_t
  let t : ℝ := if h : Ft.Nonempty then (Ft.image (fun p => p.1)).max' (h.image _) else (1 / 2 : ℝ)
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [t]
    split_ifs with h
    · have hm := Finset.max'_mem (Ft.image (fun p => p.1)) (h.image _)
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hm
      rw [← hp]; exact p.2
    · constructor <;> norm_num
  have hrem_cov : K \ V ⊆ (fun w => t • w) '' K := by
    intro x hx
    have hx' := hFt hx
    simp only [Set.mem_iUnion] at hx'
    obtain ⟨p, hpFt, hp_mem⟩ := hx'
    have hFt_ne : Ft.Nonempty := ⟨p, hpFt⟩
    have hle : p.1 ≤ t := by
      dsimp [t]; rw [dif_pos hFt_ne]
      exact Finset.le_max' (Ft.image (fun p => p.1)) _ (Finset.mem_image_of_mem (fun p => p.1) hpFt)
    obtain ⟨w, hw, hw_eq⟩ := scale_mem_interior_mono hconv h0 p.2.1 hle hp_mem
    exact ⟨w, interior_subset hw, hw_eq⟩
  -- Assemble 15 homothets: indices 0..4 cover frontier K, indices 5..14 repeat t • K.
  refine ⟨fun i => if i.val < 5 then s else t,
          fun i => if h : i.val < 5 then -(r • simplexDir ⟨i.val, h⟩) else 0,
          ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs <;> exact ⟨by linarith [hs_mem.1, ht_mem.1], by linarith [hs_mem.2, ht_mem.2]⟩
  · intro x hxK
    by_cases hxV : x ∈ V
    · simp only [V, Set.mem_iUnion, U] at hxV
      obtain ⟨i, z, hz, rfl⟩ := hxV
      refine Set.mem_iUnion.mpr ⟨⟨i.val, by omega⟩, ⟨z, interior_subset hz, ?_⟩⟩
      simp only [i.isLt, ↓reduceIte, ↓reduceDIte]
      abel
    · obtain ⟨w, hw, rfl⟩ := hrem_cov ⟨hxK, hxV⟩
      refine Set.mem_iUnion.mpr ⟨⟨5, by omega⟩, ⟨w, hw, ?_⟩⟩
      simp

/-- Non-smooth, strictly convex origin-symmetric bodies in ℝ⁴ are covered by 15 smaller homothets. -/
def H1 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), Convex ℝ K → IsCompact K →
    (interior K).Nonempty → (∀ x : EuclideanSpace ℝ (Fin 4), x ∈ K ↔ -x ∈ K) →
    ¬ IsParallelepiped K →
    (∃ x ∈ frontier K, ∃ f g : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ,
      f ≠ 0 ∧ g ≠ 0 ∧ (∀ y ∈ K, f y ≤ f x) ∧ (∀ y ∈ K, g y ≤ g x) ∧
      ∀ c : ℝ, 0 < c → g ≠ c • f) →
    StrictConvex ℝ K →
    CoveredBy K (2 ^ 4 - 1)

/-- Non-smooth, not strictly convex origin-symmetric non-parallelepiped bodies in ℝ⁴ are covered by 15 smaller homothets. -/
def H2 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), Convex ℝ K → IsCompact K →
    (interior K).Nonempty → (∀ x : EuclideanSpace ℝ (Fin 4), x ∈ K ↔ -x ∈ K) →
    ¬ IsParallelepiped K →
    (∃ x ∈ frontier K, ∃ f g : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ,
      f ≠ 0 ∧ g ≠ 0 ∧ (∀ y ∈ K, f y ≤ f x) ∧ (∀ y ∈ K, g y ≤ g x) ∧
      ∀ c : ℝ, 0 < c → g ≠ c • f) →
    ¬ StrictConvex ℝ K →
    CoveredBy K (2 ^ 4 - 1)

theorem main : H1 → H2 → OMA.R_wpc_illumination_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 K hconv hcomp hint hsym hnp
  by_cases hsmooth : ∀ x ∈ frontier K, ∀ (f g : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ),
      f ≠ 0 → g ≠ 0 → (∀ y ∈ K, f y ≤ f x) → (∀ y ∈ K, g y ≤ g x) →
      ∃ c : ℝ, 0 < c ∧ g = c • f
  · exact smooth_coveredBy_15 hconv hcomp hint hsym hsmooth
  · push Not at hsmooth
    by_cases hsc : StrictConvex ℝ K
    · exact h1 K hconv hcomp hint hsym hnp hsmooth hsc
    · exact h2 K hconv hcomp hint hsym hnp hsmooth hsc

end OMA.R_wpc_illumination_conjecture_R1_H2_R2_H2_R1
