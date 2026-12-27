import OMAReductions.R_opg_fat_4_polytopes_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_opg_fat_4_polytopes
open scoped BigOperators RealInnerProductSpace

namespace Fat4PolytopeH1

private abbrev En (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev E3 := En 3
private abbrev E2 := En 2

/-! ### Section 1: General Finite-Dimensional Polytope and Subspace Lemmas -/

private lemma isExposed_iff_inner {n : ℕ} {P F : Set (En n)} (hne : F.Nonempty) :
    IsExposed ℝ P F ↔ ∃ a : En n, F = {x | x ∈ P ∧ ∀ y ∈ P, ⟪a, y⟫ ≤ ⟪a, x⟫} := by
  constructor
  · intro hF
    obtain ⟨l, hl⟩ := hF hne
    refine ⟨(InnerProductSpace.toDual ℝ (En n)).symm l, ?_⟩
    have hl_eq : ∀ x : En n, l x = ⟪(InnerProductSpace.toDual ℝ (En n)).symm l, x⟫ := fun x => by
      have h := congrArg (fun f : StrongDual ℝ (En n) => f x)
        ((InnerProductSpace.toDual ℝ (En n)).apply_symm_apply l)
      exact h.symm
    ext x
    rw [hl]
    simp only [Set.mem_ofPred_eq, hl_eq]
  · rintro ⟨a, ha⟩ _
    exact ⟨innerSL ℝ a, ha⟩

private lemma exposed_eq_convexHull_inter {n : ℕ} {S : Finset (En n)} {F : Set (En n)}
    (hF : IsExposed ℝ (convexHull ℝ (S : Set (En n))) F) (hne : F.Nonempty) :
    F = convexHull ℝ ((S : Set (En n)) ∩ F) := by
  classical
  have hconvF : Convex ℝ F := hF.convex (convex_convexHull ℝ _)
  have hcoe : ((S.filter (fun x => x ∈ F) : Finset (En n)) : Set (En n)) =
      (S : Set (En n)) ∩ F := by
    ext x; simp
  rw [← hcoe]
  apply Set.Subset.antisymm
  · intro x hxF
    obtain ⟨l, hl⟩ := hF hne
    have hxP : x ∈ convexHull ℝ (S : Set (En n)) := hF.subset hxF
    have hmax : ∀ y ∈ convexHull ℝ (S : Set (En n)), l y ≤ l x := by
      have hx' : x ∈ {z | z ∈ convexHull ℝ (S : Set (En n)) ∧
          ∀ y ∈ convexHull ℝ (S : Set (En n)), l y ≤ l z} := by rwa [← hl]
      exact hx'.2
    rw [Finset.mem_convexHull'] at hxP ⊢
    obtain ⟨w, hw0, hw1, hsum⟩ := hxP
    have hzero : ∀ y ∈ S, y ∉ F → w y = 0 := by
      intro y hyS hyF
      have hyP : y ∈ convexHull ℝ (S : Set (En n)) := subset_convexHull ℝ (S : Set (En n)) hyS
      have hlt : l y < l x := by
        rcases lt_or_eq_of_le (hmax y hyP) with h | h
        · exact h
        · exfalso
          apply hyF
          rw [hl]
          exact ⟨hyP, fun z hz => (hmax z hz).trans_eq h.symm⟩
      have hsum0 : ∑ z ∈ S, w z * (l x - l z) = 0 := by
        have hlx : l x = ∑ z ∈ S, w z * l z := by
          rw [← hsum, map_sum]
          refine Finset.sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul]
        have h1 : ∑ z ∈ S, w z * (l x - l z) =
            (∑ z ∈ S, w z) * l x - ∑ z ∈ S, w z * l z := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        rw [h1, hw1, one_mul, hlx, sub_self]
      have hnn : ∀ z ∈ S, 0 ≤ w z * (l x - l z) := fun z hz =>
        mul_nonneg (hw0 z hz) (sub_nonneg.mpr (hmax z (subset_convexHull ℝ _ hz)))
      have hy0 : w y * (l x - l y) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 y hyS
      exact (mul_eq_zero.mp hy0).resolve_right (sub_ne_zero.mpr (ne_of_gt hlt))
    refine ⟨w, fun y hy => hw0 y (Finset.mem_filter.mp hy).1, ?_, ?_⟩
    · rw [← hw1]
      refine Finset.sum_subset (Finset.filter_subset _ S) fun y hyS hnot => ?_
      exact hzero y hyS (fun hyF => hnot (Finset.mem_filter.mpr ⟨hyS, hyF⟩))
    · rw [← hsum]
      refine Finset.sum_subset (Finset.filter_subset _ S) fun y hyS hnot => ?_
      rw [hzero y hyS (fun hyF => hnot (Finset.mem_filter.mpr ⟨hyS, hyF⟩)), zero_smul]
  · rw [hcoe]
    exact convexHull_min Set.inter_subset_right hconvF

private lemma exposed_singleton_mem {n : ℕ} {S : Finset (En n)} {v : En n}
    (hv : IsExposed ℝ (convexHull ℝ (S : Set (En n))) {v}) : v ∈ S := by
  have hEq := exposed_eq_convexHull_inter hv (Set.singleton_nonempty v)
  have hne : ((S : Set (En n)) ∩ {v}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, convexHull_empty] at hEq
    exact Set.singleton_ne_empty v hEq
  obtain ⟨y, hyS, hyv⟩ := hne
  exact (Set.mem_singleton_iff.mp hyv) ▸ hyS

private lemma exists_vertex_minimal {n : ℕ} (S : Finset (En n)) :
    ∃ V : Finset (En n), V ⊆ S ∧
      convexHull ℝ (V : Set (En n)) = convexHull ℝ (S : Set (En n)) ∧
      (∀ v : En n, IsExposed ℝ (convexHull ℝ (S : Set (En n))) {v} ↔ v ∈ V) := by
  classical
  let cands : Finset (Finset (En n)) :=
    S.powerset.filter (fun T => convexHull ℝ (T : Set (En n)) = convexHull ℝ (S : Set (En n)))
  have hS_mem : S ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, rfl⟩
  obtain ⟨V, hV_mem, hV_min⟩ := cands.exists_min_image Finset.card ⟨S, hS_mem⟩
  have hVsub : V ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hV_mem).1
  have hVeq : convexHull ℝ (V : Set (En n)) = convexHull ℝ (S : Set (En n)) :=
    (Finset.mem_filter.mp hV_mem).2
  refine ⟨V, hVsub, hVeq, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · rw [← hVeq] at hv
    exact exposed_singleton_mem hv
  · have hv_notin : v ∉ convexHull ℝ ((V.erase v : Finset (En n)) : Set (En n)) := by
      intro hv_in
      have heq_erase : convexHull ℝ ((V.erase v : Finset (En n)) : Set (En n)) =
          convexHull ℝ (S : Set (En n)) := by
        apply Set.Subset.antisymm
        · rw [← hVeq]
          exact convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset v V))
        · rw [← hVeq]
          refine convexHull_min ?_ (convex_convexHull ℝ _)
          intro x hx
          by_cases hxv : x = v
          · exact hxv ▸ hv_in
          · exact subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hxv, hx⟩)
      have herase_mem : V.erase v ∈ cands :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset v V) hVsub),
           heq_erase⟩
      have hcard_le := hV_min (V.erase v) herase_mem
      have hcard_lt : (V.erase v).card < V.card := Finset.card_erase_lt_of_mem hv
      omega
    have hK_conv : Convex ℝ (convexHull ℝ ((V.erase v : Finset (En n)) : Set (En n))) :=
      convex_convexHull ℝ _
    have hK_closed : IsClosed (convexHull ℝ ((V.erase v : Finset (En n)) : Set (En n))) :=
      ((V.erase v).finite_toSet.isCompact_convexHull ℝ).isClosed
    obtain ⟨f, u, hfv, hfu⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hv_notin
    intro _
    refine ⟨-f, ?_⟩
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, neg_apply, neg_le_neg_iff]
    constructor
    · intro hxv
      rw [hxv]
      refine ⟨hVeq ▸ subset_convexHull ℝ (V : Set (En n)) hv, fun y hy => ?_⟩
      rw [← hVeq, Finset.mem_convexHull'] at hy
      obtain ⟨w, hw0, hw1, hsum⟩ := hy
      have hfy : f y = ∑ z ∈ V, w z * f z := by
        rw [← hsum, map_sum]
        refine Finset.sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul]
      rw [hfy]
      have hle : ∀ z ∈ V, f v ≤ f z := fun z hz => by
        by_cases hzv : z = v
        · exact hzv ▸ le_rfl
        · exact le_of_lt (lt_trans hfv (hfu z (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hzv, hz⟩))))
      calc f v = (∑ z ∈ V, w z) * f v := by rw [hw1, one_mul]
        _ = ∑ z ∈ V, w z * f v := Finset.sum_mul _ _ _
        _ ≤ ∑ z ∈ V, w z * f z := Finset.sum_le_sum fun z hz =>
            mul_le_mul_of_nonneg_left (hle z hz) (hw0 z hz)
    · rintro ⟨hxP, hmin⟩
      have hfx : f x ≤ f v := hmin v (hVeq ▸ subset_convexHull ℝ (V : Set (En n)) hv)
      rw [← hVeq, Finset.mem_convexHull'] at hxP
      obtain ⟨w, hw0, hw1, hsum⟩ := hxP
      have hfx_sum : f x = ∑ z ∈ V, w z * f z := by
        rw [← hsum, map_sum]
        refine Finset.sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul]
      have hle_z : ∀ z ∈ V, f v ≤ f z := fun z hz => by
        by_cases hzv : z = v
        · exact hzv ▸ le_rfl
        · exact le_of_lt (lt_trans hfv (hfu z (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hzv, hz⟩))))
      have hsum_zero : ∑ z ∈ V, w z * (f z - f v) = 0 := by
        have h1 : ∑ z ∈ V, w z * (f z - f v) =
            (∑ z ∈ V, w z * f z) - (∑ z ∈ V, w z) * f v := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        have hsum_ge : f v ≤ ∑ z ∈ V, w z * f z := by
          calc f v = ∑ z ∈ V, w z * f v := by rw [← Finset.sum_mul, hw1, one_mul]
            _ ≤ ∑ z ∈ V, w z * f z := Finset.sum_le_sum fun z hz =>
                mul_le_mul_of_nonneg_left (hle_z z hz) (hw0 z hz)
        rw [h1, hw1, one_mul]; linarith
      have hw_zero : ∀ z ∈ V, z ≠ v → w z = 0 := by
        intro z hz hzv
        have hpos : 0 < f z - f v := sub_pos.mpr
          (lt_trans hfv (hfu z (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hzv, hz⟩))))
        have hnn : ∀ y ∈ V, 0 ≤ w y * (f y - f v) := fun y hy =>
          mul_nonneg (hw0 y hy) (sub_nonneg.mpr (hle_z y hy))
        have hz0 : w z * (f z - f v) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero z hz
        exact (mul_eq_zero.mp hz0).resolve_right (ne_of_gt hpos)
      have hwv : w v = 1 := by
        rw [← hw1, Finset.sum_eq_single v (fun z hz hzv => hw_zero z hz hzv) (fun h => absurd hv h)]
      rw [← hsum, Finset.sum_eq_single v (fun z hz hzv => by rw [hw_zero z hz hzv, zero_smul])
        (fun h => absurd hv h), hwv, one_smul]

private lemma facesOfDim_finite {n : ℕ} (S : Finset (En n)) (k : ℕ) :
    {F : Set (En n) | IsExposed ℝ (convexHull ℝ (S : Set (En n))) F ∧ F.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ F).direction = k}.Finite := by
  classical
  let P := convexHull ℝ (S : Set (En n))
  let φ : Set (En n) → Finset (En n) := fun F => S.filter (fun x => x ∈ F)
  have hinj : Set.InjOn φ {F : Set (En n) | IsExposed ℝ P F ∧ F.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ F).direction = k} := by
    intro F₁ hF₁ F₂ hF₂ heq
    have h1 := exposed_eq_convexHull_inter hF₁.1 hF₁.2.1
    have h2 := exposed_eq_convexHull_inter hF₂.1 hF₂.2.1
    have hcoe : ∀ F : Set (En n), ((φ F : Finset (En n)) : Set (En n)) =
        (S : Set (En n)) ∩ F := fun F => by ext x; simp [φ]
    rw [h1, h2, ← hcoe F₁, ← hcoe F₂, heq]
  refine Set.Finite.of_finite_image ?_ hinj
  exact (S.powerset.finite_toSet).subset fun _ ⟨F, _, hF⟩ => by
    rw [← hF, Finset.mem_coe, Finset.mem_powerset]
    exact Finset.filter_subset _ S

private lemma exists_not_mem_finset_submodules {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : Finset (Submodule ℝ X)) (hT : ∀ W ∈ T, W ≠ ⊤) :
    ∃ x : X, ∀ W ∈ T, x ∉ W := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, fun W hW => by simp at hW⟩
  | @insert W₀ s hnot ih =>
    obtain ⟨y, hy⟩ := ih (fun W hW => hT W (Finset.mem_insert_of_mem hW))
    have hW₀_ne : W₀ ≠ ⊤ := hT W₀ (Finset.mem_insert_self W₀ s)
    obtain ⟨x, hx⟩ : ∃ x : X, x ∉ W₀ := by
      by_contra hall
      push Not at hall
      exact hW₀_ne (Submodule.eq_top_iff'.mpr hall)
    have hbad_fin : ∀ W ∈ insert W₀ s, {t : ℝ | y + t • x ∈ W}.Finite := by
      intro W hW
      refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ => ?_
      by_contra hne
      have hdiff : (t₁ - t₂) • x ∈ W := by
        have h := W.sub_mem ht₁ ht₂
        have heq : (y + t₁ • x) - (y + t₂ • x) = (t₁ - t₂) • x := by
          rw [sub_smul]; abel
        rwa [heq] at h
      have hxW : x ∈ W := by
        have h := W.smul_mem (t₁ - t₂)⁻¹ hdiff
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at h
      have hyW : y ∈ W := by
        have h := W.sub_mem ht₁ (W.smul_mem t₁ hxW)
        rwa [add_sub_cancel_right] at h
      rcases Finset.mem_insert.mp hW with rfl | hWs
      · exact hx hxW
      · exact hy W hWs hyW
    have hunion_fin : (⋃ W ∈ insert W₀ s, {t : ℝ | y + t • x ∈ W}).Finite :=
      (Finset.finite_toSet _).biUnion fun W hW => hbad_fin W hW
    obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hunion_fin).nonempty
    refine ⟨y + t • x, fun W hW hmem => ht.2 (Set.mem_biUnion hW hmem)⟩

/-! ### Section 2: 3D Polytope Facet-Vertex Bound via Generic Projection and Ray-Hit Double Counting -/

private lemma exposed_singleton_ne_combo {n : ℕ} {P : Set (En n)} {v x y : En n}
    (hv : IsExposed ℝ P {v}) (hx : x ∈ P) (hy : y ∈ P) (hxv : x ≠ v) (hyv : y ≠ v)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    v ≠ (1 - t) • x + t • y := by
  obtain ⟨l, hl⟩ := hv (Set.singleton_nonempty v)
  have hmax : ∀ z ∈ P, l z ≤ l v := by
    have hv' : v ∈ {z | z ∈ P ∧ ∀ w ∈ P, l w ≤ l z} := by rw [← hl]; exact Set.mem_singleton v
    exact hv'.2
  have hlx : l x < l v := by
    rcases lt_or_eq_of_le (hmax x hx) with h | h
    · exact h
    · exfalso
      have : x ∈ ({v} : Set (En n)) := by
        rw [hl]; exact ⟨hx, fun z hz => (hmax z hz).trans_eq h.symm⟩
      exact hxv (Set.mem_singleton_iff.mp this)
  have hly : l y < l v := by
    rcases lt_or_eq_of_le (hmax y hy) with h | h
    · exact h
    · exfalso
      have : y ∈ ({v} : Set (En n)) := by
        rw [hl]; exact ⟨hy, fun z hz => (hmax z hz).trans_eq h.symm⟩
      exact hyv (Set.mem_singleton_iff.mp this)
  intro heq
  have hlv : l v = (1 - t) * l x + t * l y := by
    conv_lhs => rw [heq]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hlt1 : (1 - t) * l x < (1 - t) * l v := mul_lt_mul_of_pos_left hlx (by linarith)
  have hlt2 : t * l y < t * l v := mul_lt_mul_of_pos_left hly ht0
  linarith

private lemma card_ge_three_of_vectorSpan_finrank_two {n : ℕ} {T : Finset (En n)}
    (hdim : Module.finrank ℝ (vectorSpan ℝ (T : Set (En n))) = 2) :
    3 ≤ T.card := by
  classical
  have hne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, vectorSpan_empty, finrank_bot] at hdim
    omega
  obtain ⟨v₀, hv₀⟩ := hne
  let U : Finset (En n) := (T.erase v₀).image (fun w => w - v₀)
  have hspan : vectorSpan ℝ (T : Set (En n)) ≤ Submodule.span ℝ (U : Set (En n)) := by
    rw [show vectorSpan ℝ (T : Set (En n)) =
      Submodule.span ℝ ((T : Set (En n)) -ᵥ (T : Set (En n))) from rfl, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change x - y ∈ Submodule.span ℝ (U : Set (En n))
    have hmem : ∀ z ∈ T, z - v₀ ∈ Submodule.span ℝ (U : Set (En n)) := fun z hz => by
      by_cases hzv : z = v₀
      · rw [hzv, sub_self]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzv, hz⟩, rfl⟩))
    have hxy : x - y = (x - v₀) - (y - v₀) := by abel
    rw [hxy]
    exact Submodule.sub_mem _ (hmem x hx) (hmem y hy)
  have hle1 : Module.finrank ℝ (vectorSpan ℝ (T : Set (En n))) ≤
      Module.finrank ℝ (Submodule.span ℝ (U : Set (En n))) := Submodule.finrank_mono hspan
  have hle2 : Module.finrank ℝ (Submodule.span ℝ (U : Set (En n))) ≤ U.card :=
    finrank_span_finset_le_card U
  have hle3 : U.card ≤ (T.erase v₀).card := Finset.card_image_le
  have hcard : (T.erase v₀).card + 1 = T.card := Finset.card_erase_add_one hv₀
  omega

private lemma linear_eq_zero_of_const_on_open {g : E2 →ₗ[ℝ] ℝ} {c : ℝ} {U : Set E2}
    (hU : IsOpen U) (hne : U.Nonempty) (hconst : ∀ p ∈ U, g p = c) :
    g = 0 ∧ c = 0 := by
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU p₀ hp₀
  have hg0 : g = 0 := by
    ext w
    simp only [LinearMap.zero_apply]
    by_cases hw : w = 0
    · rw [hw, map_zero]
    · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let δ : ℝ := r / (2 * ‖w‖)
      have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
      have hmem : p₀ + δ • w ∈ U := by
        apply hr_sub
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδ_pos)]
        have hcalc : δ * ‖w‖ = r / 2 := by
          dsimp only [δ]
          field_simp [ne_of_gt hnw]
        rw [hcalc]
        linarith
      have h1 : g (p₀ + δ • w) = c := hconst _ hmem
      have h2 : g p₀ = c := hconst p₀ hp₀
      rw [map_add, map_smul, smul_eq_mul, h2] at h1
      have h3 : δ * g w = 0 := by linarith
      exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt hδ_pos)
  have hc0 : c = 0 := by
    have h2 : g p₀ = c := hconst p₀ hp₀
    rw [hg0, LinearMap.zero_apply] at h2
    exact h2.symm
  exact ⟨hg0, hc0⟩

private lemma combo_mem_interior_of_linIndep {C : Set E2} (hC : Convex ℝ C)
    {v₀ v₁ v₂ : E2} (hv₀ : v₀ ∈ C) (hv₁ : v₁ ∈ C) (hv₂ : v₂ ∈ C)
    (hind : ∀ α β : ℝ, α • (v₁ - v₀) + β • (v₂ - v₀) = 0 → α = 0 ∧ β = 0)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (htsum : t₀ + t₁ < 1) :
    v₀ + t₀ • (v₁ - v₀) + t₁ • (v₂ - v₀) ∈ interior C := by
  let a : E2 := v₁ - v₀
  let b : E2 := v₂ - v₀
  let L : (Fin 2 → ℝ) →ₗ[ℝ] E2 :=
    { toFun := fun x => x 0 • a + x 1 • b
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have h0 : x 0 • a + x 1 • b = 0 := hx
    obtain ⟨h00, h01⟩ := hind (x 0) (x 1) h0
    ext i
    fin_cases i
    · exact h00
    · exact h01
  have hLbij : Function.Bijective L := by
    have hrank : Module.finrank ℝ (Fin 2 → ℝ) = Module.finrank ℝ E2 := by
      rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin]
    exact ⟨hLinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hLinj⟩
  let e : (Fin 2 → ℝ) ≃L[ℝ] E2 := (LinearEquiv.ofBijective L hLbij).toContinuousLinearEquiv
  let f : (Fin 2 → ℝ) ≃ₜ E2 := e.toHomeomorph.trans (Homeomorph.addLeft v₀)
  let U : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {x : Fin 2 → ℝ | 0 < x 0} := isOpen_lt continuous_const (continuous_apply 0)
    have h2 : IsOpen {x : Fin 2 → ℝ | 0 < x 1} := isOpen_lt continuous_const (continuous_apply 1)
    have h3 : IsOpen {x : Fin 2 → ℝ | x 0 + x 1 < 1} :=
      isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const
    exact h1.inter (h2.inter h3)
  have hsub : f '' U ⊆ C := by
    rintro _ ⟨x, ⟨hx0, hx1, hxsum⟩, rfl⟩
    let s : ℝ := x 0 + x 1
    have hs_pos : 0 < s := by linarith
    have hp12 : (x 0 / s) • v₁ + (x 1 / s) • v₂ ∈ C :=
      hC hv₁ hv₂ (div_nonneg (le_of_lt hx0) (le_of_lt hs_pos))
        (div_nonneg (le_of_lt hx1) (le_of_lt hs_pos))
        (by rw [← add_div, div_self (ne_of_gt hs_pos)])
    have hp : (1 - s) • v₀ + s • ((x 0 / s) • v₁ + (x 1 / s) • v₂) ∈ C :=
      hC hv₀ hp12 (by linarith) (le_of_lt hs_pos) (by ring)
    have heq : f x = (1 - s) • v₀ + s • ((x 0 / s) • v₁ + (x 1 / s) • v₂) := by
      change v₀ + (x 0 • (v₁ - v₀) + x 1 • (v₂ - v₀)) = _
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hs_pos),
        mul_div_cancel₀ _ (ne_of_gt hs_pos), smul_sub, smul_sub, sub_smul, one_smul]
      dsimp only [s]
      rw [add_smul]
      abel
    rwa [heq]
  have hmem : v₀ + t₀ • a + t₁ • b ∈ f '' U := by
    refine ⟨![t₀, t₁], ⟨ht₀, ht₁, htsum⟩, ?_⟩
    change v₀ + (t₀ • a + t₁ • b) = v₀ + t₀ • a + t₁ • b
    abel
  exact mem_interior.mpr ⟨f '' U, hsub, f.isOpenMap U hU_open, hmem⟩

private theorem three_dim_facets_le_two_mul_card (S : Finset E3)
    (hspan : affineSpan ℝ (S : Set E3) = ⊤) :
    {G : Set E3 | IsExposed ℝ (convexHull ℝ (S : Set E3)) G ∧ G.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ G).direction = 2}.ncard ≤ 2 * S.card := by
  classical
  obtain ⟨V, hVsub, hVeq, hVmin⟩ := exists_vertex_minimal S
  suffices hVbound : {G : Set E3 | IsExposed ℝ (convexHull ℝ (V : Set E3)) G ∧ G.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ G).direction = 2}.ncard ≤ 2 * V.card by
    rw [← hVeq]
    exact le_trans hVbound (Nat.mul_le_mul_left 2 (Finset.card_le_card hVsub))
  have hVspan : affineSpan ℝ (V : Set E3) = ⊤ := by
    have h1 : affineSpan ℝ (convexHull ℝ (V : Set E3)) = affineSpan ℝ (V : Set E3) :=
      affineSpan_convexHull (V : Set E3)
    have h2 : affineSpan ℝ (convexHull ℝ (S : Set E3)) = affineSpan ℝ (S : Set E3) :=
      affineSpan_convexHull (S : Set E3)
    rw [← h1, hVeq, h2, hspan]
  let Q : Set E3 := convexHull ℝ (V : Set E3)
  have hminV : ∀ v : E3, IsExposed ℝ Q {v} ↔ v ∈ V := fun v => by
    change IsExposed ℝ (convexHull ℝ (V : Set E3)) {v} ↔ v ∈ V
    rw [hVeq]; exact hVmin v
  let facetSet : Set (Set E3) :=
    {G : Set E3 | IsExposed ℝ Q G ∧ G.Nonempty ∧ Module.finrank ℝ (affineSpan ℝ G).direction = 2}
  have hF_fin : facetSet.Finite := facesOfDim_finite V 2
  let ℱ : Finset (Set E3) := hF_fin.toFinset
  have hℱ_mem : ∀ G, G ∈ ℱ ↔ G ∈ facetSet := fun G => hF_fin.mem_toFinset
  have hℱ_card : facetSet.ncard = ℱ.card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext G; exact (hℱ_mem G).symm
  rw [hℱ_card]
  have hex_normal : ∀ G ∈ ℱ, ∃ (a : E3) (c : ℝ),
      a ≠ 0 ∧ (∀ x ∈ Q, ⟪a, x⟫ ≤ c) ∧ (∀ x ∈ Q, x ∈ G ↔ ⟪a, x⟫ = c) := by
    intro G hG
    have hGf : G ∈ facetSet := (hℱ_mem G).mp hG
    obtain ⟨a, ha⟩ := (isExposed_iff_inner hGf.2.1).mp hGf.1
    obtain ⟨x₀, hx₀⟩ := hGf.2.1
    have hx₀_mem : x₀ ∈ {x | x ∈ Q ∧ ∀ y ∈ Q, ⟪a, y⟫ ≤ ⟪a, x⟫} := by rwa [← ha]
    have ha_ne0 : a ≠ 0 := by
      intro ha0
      have hGQ : G = Q := by
        ext x; rw [ha]; simp [ha0]
      have hVsubG : (V : Set E3) ⊆ G := hGQ ▸ subset_convexHull ℝ (V : Set E3)
      have htop : affineSpan ℝ G = ⊤ := top_le_iff.mp (hVspan ▸ affineSpan_mono ℝ hVsubG)
      have hdim3 : Module.finrank ℝ (affineSpan ℝ G).direction = 3 := by
        rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
      have hdim2 := hGf.2.2
      omega
    refine ⟨a, ⟪a, x₀⟫, ha_ne0, hx₀_mem.2, fun x hxQ => ?_⟩
    rw [ha]
    simp only [Set.mem_ofPred_eq, hxQ, true_and]
    exact ⟨fun hmax => le_antisymm (hx₀_mem.2 x hxQ) (hmax x₀ hx₀_mem.1),
      fun heq y hyQ => (hx₀_mem.2 y hyQ).trans_eq heq.symm⟩
  choose nG cG hnG_ne hnG_le hnG_iff using hex_normal
  let badFacet : Finset (Submodule ℝ E3) :=
    ℱ.attach.image fun G => (Submodule.span ℝ {nG G.1 G.2})ᗮ
  let badPair : Finset (Submodule ℝ E3) :=
    ((V ×ˢ V).filter fun p => p.1 ≠ p.2).image fun p => Submodule.span ℝ {p.1 - p.2}
  let badDir : Finset (Submodule ℝ E3) := insert ⊥ (badFacet ∪ badPair)
  have hbadDir_proper : ∀ W ∈ badDir, W ≠ ⊤ := by
    intro W hW
    rcases Finset.mem_insert.mp hW with rfl | hW'
    · intro htop
      have h0 : Module.finrank ℝ (⊥ : Submodule ℝ E3) = 0 := finrank_bot ℝ E3
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at h0
      omega
    · rcases Finset.mem_union.mp hW' with hWf | hWp
      · obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp hWf
        intro htop
        have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {nG G.1 G.2})
        rw [finrank_span_singleton (hnG_ne G.1 G.2), htop, finrank_top,
          finrank_euclideanSpace_fin] at hsum
        omega
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hWp
        intro htop
        have hpne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hp).2
        have h1 : Module.finrank ℝ (Submodule.span ℝ {p.1 - p.2}) = 1 :=
          finrank_span_singleton hpne
        rw [htop, finrank_top, finrank_euclideanSpace_fin] at h1
        omega
  obtain ⟨d, hd_good⟩ := exists_not_mem_finset_submodules badDir hbadDir_proper
  have hd_ne0 : d ≠ 0 := fun h0 =>
    hd_good ⊥ (Finset.mem_insert_self _ _) (by rw [h0]; exact Submodule.zero_mem _)
  have hd2_ne0 : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd_ne0)
  have hd_inner_ne0 : ∀ (G : Set E3) (hG : G ∈ ℱ), ⟪nG G hG, d⟫ ≠ 0 := by
    intro G hG hzero
    apply hd_good ((Submodule.span ℝ {nG G hG})ᗮ)
      (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨G, hG⟩, Finset.mem_attach _ _, rfl⟩)))
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hzero
  let Ud : Submodule ℝ E3 := (Submodule.span ℝ {d})ᗮ
  have hUd_dim : Module.finrank ℝ Ud = 2 := by
    have hsum : Module.finrank ℝ (Submodule.span ℝ {d}) + Module.finrank ℝ Ud =
        Module.finrank ℝ E3 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {d})
    rw [finrank_span_singleton hd_ne0, finrank_euclideanSpace_fin] at hsum
    omega
  let φ : Ud ≃ₗᵢ[ℝ] E2 := ((stdOrthonormalBasis ℝ Ud).reindex (finCongr hUd_dim)).repr
  let ht : E3 → ℝ := fun x => ⟪d, x⟫ / ‖d‖ ^ 2
  have hperp_mem : ∀ x : E3, x - ht x • d ∈ Ud := fun x => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    dsimp only [ht]
    rw [div_mul_cancel₀ _ hd2_ne0, sub_self]
  let proj : E3 →ₗ[ℝ] Ud :=
    { toFun := fun x => ⟨x - ht x • d, hperp_mem x⟩
      map_add' := fun x y => by
        apply Subtype.ext
        simp only [Submodule.coe_add, ht, inner_add_right, add_div, add_smul]
        abel
      map_smul' := fun c x => by
        apply Subtype.ext
        simp only [SetLike.val_smul, RingHom.id_apply, ht, inner_smul_right, mul_div_assoc,
          smul_sub, smul_smul] }
  let π : E3 →ₗ[ℝ] E2 := φ.toLinearMap.comp proj
  have hdecomp : ∀ x : E3, (φ.symm (π x) : E3) + ht x • d = x := fun x => by
    change (φ.symm (φ (proj x)) : E3) + ht x • d = x
    rw [φ.symm_apply_apply]
    exact sub_add_cancel x (ht x • d)
  have hπ_inj_V : ∀ v₁ ∈ V, ∀ v₂ ∈ V, π v₁ = π v₂ → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ hEq
    by_contra hne
    have hproj : proj v₁ = proj v₂ := φ.injective hEq
    have hval : v₁ - ht v₁ • d = v₂ - ht v₂ • d := congrArg Subtype.val hproj
    have hdiff : v₁ - v₂ = (ht v₁ - ht v₂) • d := by
      rw [sub_smul]
      calc v₁ - v₂ = (v₁ - ht v₁ • d) - (v₂ - ht v₂ • d) + (ht v₁ • d - ht v₂ • d) := by abel
        _ = ht v₁ • d - ht v₂ • d := by rw [hval, sub_self, zero_add]
    have htne : ht v₁ - ht v₂ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hdiff
      exact hne (sub_eq_zero.mp hdiff)
    have hd_in : d ∈ Submodule.span ℝ {v₁ - v₂} := by
      rw [Submodule.mem_span_singleton]
      refine ⟨(ht v₁ - ht v₂)⁻¹, ?_⟩
      rw [hdiff, smul_smul, inv_mul_cancel₀ htne, one_smul]
    exact hd_good (Submodule.span ℝ {v₁ - v₂})
      (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(v₁, v₂),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv₁, hv₂⟩, hne⟩, rfl⟩)))
      hd_in
  let hG : ∀ G ∈ ℱ, E2 → ℝ := fun G hG p =>
    (cG G hG - ⟪nG G hG, (φ.symm p : E3)⟫) / ⟪nG G hG, d⟫
  have hinner_decomp : ∀ (G : Set E3) (hG' : G ∈ ℱ) (x : E3),
      ⟪nG G hG', x⟫ = ⟪nG G hG', (φ.symm (π x) : E3)⟫ + ht x * ⟪nG G hG', d⟫ := by
    intro G hG' x
    conv_lhs => rw [← hdecomp x]
    rw [inner_add_right, inner_smul_right]
  have hG_eq_iff : ∀ (G : Set E3) (hG' : G ∈ ℱ) (x : E3),
      x ∈ Q → (x ∈ G ↔ ht x = hG G hG' (π x)) := by
    intro G hG' x hxQ
    rw [hnG_iff G hG' x hxQ, hinner_decomp G hG' x]
    have hne : ⟪nG G hG', d⟫ ≠ 0 := hd_inner_ne0 G hG'
    dsimp only [hG]
    constructor
    · intro h
      rw [eq_div_iff hne]
      linarith
    · intro h
      have h1 := (eq_div_iff hne).mp h
      linarith
  have hG_upper : ∀ (G : Set E3) (hG' : G ∈ ℱ), 0 < ⟪nG G hG', d⟫ →
      ∀ x ∈ Q, ht x ≤ hG G hG' (π x) := by
    intro G hG' hpos x hxQ
    have hle := hnG_le G hG' x hxQ
    rw [hinner_decomp G hG' x] at hle
    dsimp only [hG]
    rw [le_div_iff₀ hpos]
    linarith
  have hG_lower : ∀ (G : Set E3) (hG' : G ∈ ℱ), ⟪nG G hG', d⟫ < 0 →
      ∀ x ∈ Q, hG G hG' (π x) ≤ ht x := by
    intro G hG' hneg x hxQ
    have hle := hnG_le G hG' x hxQ
    rw [hinner_decomp G hG' x] at hle
    dsimp only [hG]
    rw [div_le_iff_of_neg hneg]
    linarith
  have hπ_inj_G : ∀ (G : Set E3) (hG' : G ∈ ℱ) {x y : E3},
      x ∈ G → y ∈ G → π x = π y → x = y := by
    intro G hG' x y hx hy hπeq
    have hxQ : x ∈ Q := ((hℱ_mem G).mp hG').1.subset hx
    have hyQ : y ∈ Q := ((hℱ_mem G).mp hG').1.subset hy
    have htx : ht x = hG G hG' (π x) := (hG_eq_iff G hG' x hxQ).mp hx
    have hty : ht y = hG G hG' (π y) := (hG_eq_iff G hG' y hyQ).mp hy
    rw [← hdecomp x, ← hdecomp y, hπeq, htx, hty, hπeq]
  have hhemi_disj : ∀ (G₁ : Set E3) (hG₁ : G₁ ∈ ℱ) (G₂ : Set E3) (hG₂ : G₂ ∈ ℱ),
      0 < ⟪nG G₁ hG₁, d⟫ * ⟪nG G₂ hG₂, d⟫ →
      (interior (π '' G₁) ∩ interior (π '' G₂)).Nonempty → G₁ = G₂ := by
    intro G₁ hG₁ G₂ hG₂ hsame hne
    let U : Set E2 := interior (π '' G₁) ∩ interior (π '' G₂)
    have hU_open : IsOpen U := isOpen_interior.inter isOpen_interior
    have hEq_on_U : ∀ p ∈ U, hG G₁ hG₁ p = hG G₂ hG₂ p := by
      intro p ⟨hp1, hp2⟩
      obtain ⟨x₁, hx₁G, hx₁p⟩ := interior_subset hp1
      obtain ⟨x₂, hx₂G, hx₂p⟩ := interior_subset hp2
      have hx₁Q : x₁ ∈ Q := ((hℱ_mem G₁).mp hG₁).1.subset hx₁G
      have hx₂Q : x₂ ∈ Q := ((hℱ_mem G₂).mp hG₂).1.subset hx₂G
      have ht₁ : ht x₁ = hG G₁ hG₁ p := hx₁p ▸ (hG_eq_iff G₁ hG₁ x₁ hx₁Q).mp hx₁G
      have ht₂ : ht x₂ = hG G₂ hG₂ p := hx₂p ▸ (hG_eq_iff G₂ hG₂ x₂ hx₂Q).mp hx₂G
      rcases mul_pos_iff.mp hsame with ⟨h1pos, h2pos⟩ | ⟨h1neg, h2neg⟩
      · have hle1 : ht x₁ ≤ hG G₂ hG₂ p := hx₁p ▸ hG_upper G₂ hG₂ h2pos x₁ hx₁Q
        have hle2 : ht x₂ ≤ hG G₁ hG₁ p := hx₂p ▸ hG_upper G₁ hG₁ h1pos x₂ hx₂Q
        linarith
      · have hle1 : hG G₂ hG₂ p ≤ ht x₁ := hx₁p ▸ hG_lower G₂ hG₂ h2neg x₁ hx₁Q
        have hle2 : hG G₁ hG₁ p ≤ ht x₂ := hx₂p ▸ hG_lower G₁ hG₁ h1neg x₂ hx₂Q
        linarith
    let g_diff : E2 →ₗ[ℝ] ℝ :=
      { toFun := fun p =>
          ⟪nG G₁ hG₁, (φ.symm p : E3)⟫ / ⟪nG G₁ hG₁, d⟫ -
          ⟪nG G₂ hG₂, (φ.symm p : E3)⟫ / ⟪nG G₂ hG₂, d⟫
        map_add' := fun p q => by
          simp only [map_add, Submodule.coe_add, inner_add_right, add_div]; ring
        map_smul' := fun r p => by
          simp only [map_smul, SetLike.val_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul,
            mul_div_assoc]; ring }
    let c_diff : ℝ := cG G₁ hG₁ / ⟪nG G₁ hG₁, d⟫ - cG G₂ hG₂ / ⟪nG G₂ hG₂, d⟫
    have hconst : ∀ p ∈ U, g_diff p = c_diff := by
      intro p hp
      have heq := hEq_on_U p hp
      change ⟪nG G₁ hG₁, (φ.symm p : E3)⟫ / ⟪nG G₁ hG₁, d⟫ -
          ⟪nG G₂ hG₂, (φ.symm p : E3)⟫ / ⟪nG G₂ hG₂, d⟫ = c_diff
      dsimp only [hG, c_diff] at heq ⊢
      rw [sub_div, sub_div] at heq
      linarith
    obtain ⟨hg0, hc0⟩ := linear_eq_zero_of_const_on_open hU_open hne hconst
    have hG_all : ∀ p : E2, hG G₁ hG₁ p = hG G₂ hG₂ p := by
      intro p
      have hgp : ⟪nG G₁ hG₁, (φ.symm p : E3)⟫ / ⟪nG G₁ hG₁, d⟫ -
          ⟪nG G₂ hG₂, (φ.symm p : E3)⟫ / ⟪nG G₂ hG₂, d⟫ = 0 := by
        change g_diff p = 0
        rw [hg0, LinearMap.zero_apply]
      dsimp only [hG, c_diff] at hc0 ⊢
      rw [sub_div, sub_div]
      linarith
    ext x
    by_cases hxQ : x ∈ Q
    · rw [hG_eq_iff G₁ hG₁ x hxQ, hG_eq_iff G₂ hG₂ x hxQ, hG_all]
    · exact ⟨fun h => absurd (((hℱ_mem G₁).mp hG₁).1.subset h) hxQ,
        fun h => absurd (((hℱ_mem G₂).mp hG₂).1.subset h) hxQ⟩
  let badRay : Finset (Submodule ℝ E2) :=
    insert ⊥ (((V ×ˢ V).filter fun p => p.1 ≠ p.2).image fun p =>
      Submodule.span ℝ {π p.1 - π p.2})
  have hbadRay_proper : ∀ W ∈ badRay, W ≠ ⊤ := by
    intro W hW
    rcases Finset.mem_insert.mp hW with rfl | hW'
    · intro htop
      have h0 : Module.finrank ℝ (⊥ : Submodule ℝ E2) = 0 := finrank_bot ℝ E2
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at h0
      omega
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hW'
      intro htop
      have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hπne : π p.1 - π p.2 ≠ 0 := by
        intro h0
        have hp1 : p.1 ∈ V := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hp2 : p.2 ∈ V := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        exact hpne (hπ_inj_V p.1 hp1 p.2 hp2 (sub_eq_zero.mp h0))
      have h1 : Module.finrank ℝ (Submodule.span ℝ {π p.1 - π p.2}) = 1 :=
        finrank_span_singleton hπne
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at h1
      omega
  obtain ⟨u, hu_good⟩ := exists_not_mem_finset_submodules badRay hbadRay_proper
  have hu_ne0 : u ≠ 0 := fun h0 =>
    hu_good ⊥ (Finset.mem_insert_self _ _) (by rw [h0]; exact Submodule.zero_mem _)
  have hu_orth_ne : (Submodule.span ℝ {u})ᗮ ≠ ⊥ := by
    intro hbot
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u})
    rw [finrank_span_singleton hu_ne0, hbot, finrank_bot, finrank_euclideanSpace_fin] at hsum
    omega
  obtain ⟨uPerp, huPerp_mem, huPerp_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu_orth_ne
  have huPerp_inner : ⟪uPerp, u⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp huPerp_mem
  have huPerp_orth_eq : (Submodule.span ℝ {uPerp})ᗮ = Submodule.span ℝ {u} := by
    have hle : Submodule.span ℝ {u} ≤ (Submodule.span ℝ {uPerp})ᗮ := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr huPerp_inner
    have hdim : Module.finrank ℝ (Submodule.span ℝ {uPerp})ᗮ = 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {uPerp})
      rw [finrank_span_singleton huPerp_ne0, finrank_euclideanSpace_fin] at hsum
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hu_ne0, hdim])).symm
  let L : E3 → ℝ := fun v => ⟪uPerp, π v⟫
  have hL_inj : ∀ v₁ ∈ V, ∀ v₂ ∈ V, L v₁ = L v₂ → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ hEq
    by_contra hne
    have hzero : ⟪uPerp, π v₁ - π v₂⟫ = 0 := by
      rw [inner_sub_right]; exact sub_eq_zero.mpr hEq
    have hmem_u : π v₁ - π v₂ ∈ Submodule.span ℝ {u} := by
      rw [← huPerp_orth_eq, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hzero
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_u
    have hc_ne0 : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul] at hc
      exact hne (hπ_inj_V v₁ hv₁ v₂ hv₂ (sub_eq_zero.mp hc.symm))
    have hu_in : u ∈ Submodule.span ℝ {π v₁ - π v₂} := by
      rw [Submodule.mem_span_singleton]
      exact ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc_ne0, one_smul]⟩
    exact hu_good (Submodule.span ℝ {π v₁ - π v₂})
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(v₁, v₂),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv₁, hv₂⟩, hne⟩, rfl⟩))
      hu_in
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  let Hits : Set E3 → E3 → Bool → Prop := fun G v s =>
    v ∈ G ∧ ∃ ε > 0, π v + (ε * sgn s) • u ∈ interior (π '' G)
  have hex_hit : ∀ G ∈ ℱ, ∃ v ∈ V, ∃ s : Bool, Hits G v s := by
    intro G hG'
    have hGf : G ∈ facetSet := (hℱ_mem G).mp hG'
    let TG : Finset E3 := V.filter (fun v => v ∈ G)
    have hTG_coe : (TG : Set E3) = (V : Set E3) ∩ G := by ext x; simp [TG]
    have hG_hull : G = convexHull ℝ (TG : Set E3) := by
      rw [hTG_coe]; exact exposed_eq_convexHull_inter hGf.1 hGf.2.1
    have hTG_dim : Module.finrank ℝ (vectorSpan ℝ (TG : Set E3)) = 2 := by
      have h1 : vectorSpan ℝ G = vectorSpan ℝ (TG : Set E3) := by
        rw [hG_hull, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
      rw [← h1, ← direction_affineSpan]
      exact hGf.2.2
    have hTG_card : 3 ≤ TG.card := card_ge_three_of_vectorSpan_finrank_two hTG_dim
    have hTG_ne : TG.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨vmin, hmin_mem, hmin_le⟩ := TG.exists_min_image L hTG_ne
    obtain ⟨vmax, hmax_mem, hmax_ge⟩ := TG.exists_max_image L hTG_ne
    have hrest_pos : 0 < ((TG.erase vmin).erase vmax).card := by
      have h1 : (TG.erase vmin).card = TG.card - 1 := Finset.card_erase_of_mem hmin_mem
      have h2 : ((TG.erase vmin).erase vmax).card ≥ (TG.erase vmin).card - 1 :=
        Finset.pred_card_le_card_erase
      omega
    obtain ⟨vmid, hmid_mem'⟩ := Finset.card_pos.mp hrest_pos
    have hmid_ne_max : vmid ≠ vmax := (Finset.mem_erase.mp hmid_mem').1
    have hmid_mem1 : vmid ∈ TG.erase vmin := (Finset.mem_erase.mp hmid_mem').2
    have hmid_ne_min : vmid ≠ vmin := (Finset.mem_erase.mp hmid_mem1).1
    have hmid_mem : vmid ∈ TG := (Finset.mem_erase.mp hmid_mem1).2
    have hmin_V : vmin ∈ V := (Finset.mem_filter.mp hmin_mem).1
    have hmax_V : vmax ∈ V := (Finset.mem_filter.mp hmax_mem).1
    have hmid_V : vmid ∈ V := (Finset.mem_filter.mp hmid_mem).1
    have hmin_G : vmin ∈ G := (Finset.mem_filter.mp hmin_mem).2
    have hmax_G : vmax ∈ G := (Finset.mem_filter.mp hmax_mem).2
    have hmid_G : vmid ∈ G := (Finset.mem_filter.mp hmid_mem).2
    have hL_lt1 : L vmin < L vmid :=
      lt_of_le_of_ne (hmin_le vmid hmid_mem) fun h => hmid_ne_min (hL_inj vmin hmin_V vmid hmid_V h).symm
    have hL_lt2 : L vmid < L vmax :=
      lt_of_le_of_ne (hmax_ge vmid hmid_mem) fun h => hmid_ne_max (hL_inj vmid hmid_V vmax hmax_V h)
    let lam : ℝ := (L vmid - L vmin) / (L vmax - L vmin)
    have hD_pos : 0 < L vmax - L vmin := by linarith
    have hlam0 : 0 < lam := div_pos (by linarith) hD_pos
    have hlam1 : lam < 1 := (div_lt_one hD_pos).mpr (by linarith)
    let q : E2 := (1 - lam) • π vmin + lam • π vmax
    have hq_L : ⟪uPerp, q⟫ = L vmid := by
      dsimp only [q]
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      change (1 - lam) * L vmin + lam * L vmax = L vmid
      dsimp only [lam]
      field_simp [ne_of_gt hD_pos]
      ring
    have hq_ne : q ≠ π vmid := by
      intro hqeq
      have hconvG : Convex ℝ G := hGf.1.convex (convex_convexHull ℝ _)
      have hw_mem : (1 - lam) • vmin + lam • vmax ∈ G :=
        hconvG hmin_G hmax_G (by linarith) (le_of_lt hlam0) (by ring)
      have hπw : π ((1 - lam) • vmin + lam • vmax) = π vmid := by
        rw [map_add, map_smul, map_smul]; exact hqeq
      have hw_eq : (1 - lam) • vmin + lam • vmax = vmid := hπ_inj_G G hG' hw_mem hmid_G hπw
      exact exposed_singleton_ne_combo ((hminV vmid).mpr hmid_V)
        (hGf.1.subset hmin_G) (hGf.1.subset hmax_G) hmid_ne_min.symm hmid_ne_max.symm
        hlam0 hlam1 hw_eq.symm
    have hq_diff_u : q - π vmid ∈ Submodule.span ℝ {u} := by
      rw [← huPerp_orth_eq, Submodule.mem_orthogonal_singleton_iff_inner_right,
        inner_sub_right, hq_L]
      exact sub_self (L vmid)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hq_diff_u
    have hc_ne0 : c ≠ 0 := fun hc0 => by
      rw [hc0, zero_smul] at hc; exact hq_ne (sub_eq_zero.mp hc.symm)
    have hind : ∀ α β : ℝ, α • (π vmin - π vmid) + β • (π vmax - π vmid) = 0 → α = 0 ∧ β = 0 := by
      intro α β hcomb
      have hLcomb : α * (L vmin - L vmid) + β * (L vmax - L vmid) = 0 := by
        have h := congrArg (fun z : E2 => ⟪uPerp, z⟫) hcomb
        simp only [inner_add_right, inner_smul_right, inner_sub_right, inner_zero_right] at h
        exact h
      have hrel : (α + β) * lam = β := by
        dsimp only [lam]
        have h1 : α * (L vmin - L vmid) + β * (L vmax - L vmid) = 0 := hLcomb
        field_simp [ne_of_gt hD_pos]
        nlinarith
      by_cases hab : α + β = 0
      · rw [hab, zero_mul] at hrel
        exact ⟨by linarith, hrel.symm⟩
      · exfalso
        have hq0 : q - π vmid = 0 := by
          have h1 : (1 - lam) • (π vmin - π vmid) + lam • (π vmax - π vmid) = q - π vmid := by
            have hsum_mid : (1 - lam) • π vmid + lam • π vmid = π vmid := by
              rw [← add_smul, sub_add_cancel, one_smul]
            rw [smul_sub, smul_sub]
            calc (1 - lam) • π vmin - (1 - lam) • π vmid + (lam • π vmax - lam • π vmid)
                = ((1 - lam) • π vmin + lam • π vmax) - ((1 - lam) • π vmid + lam • π vmid) := by abel
              _ = q - π vmid := by rw [hsum_mid]
          have hα : α = (α + β) * (1 - lam) := by linarith
          have hβ : β = (α + β) * lam := hrel.symm
          have h2 : (α + β) • (q - π vmid) = 0 := by
            rw [← h1, smul_add, smul_smul, smul_smul, ← hα, ← hβ, hcomb]
          exact (smul_eq_zero.mp h2).resolve_left hab
        exact hq_ne (sub_eq_zero.mp hq0)
    have hπG_conv : Convex ℝ (π '' G) := (hGf.1.convex (convex_convexHull ℝ _)).linear_image π
    have hm_int : π vmid + ((1 - lam) / 2) • (π vmin - π vmid) +
        (lam / 2) • (π vmax - π vmid) ∈ interior (π '' G) :=
      combo_mem_interior_of_linIndep hπG_conv ⟨vmid, hmid_G, rfl⟩ ⟨vmin, hmin_G, rfl⟩
        ⟨vmax, hmax_G, rfl⟩ hind (by linarith) (by linarith) (by linarith)
    have hm_eq : π vmid + ((1 - lam) / 2) • (π vmin - π vmid) +
        (lam / 2) • (π vmax - π vmid) = π vmid + (c / 2) • u := by
      have h1 : ((1 - lam) / 2) • (π vmin - π vmid) + (lam / 2) • (π vmax - π vmid) =
          (1 / 2 : ℝ) • (q - π vmid) := by
        dsimp only [q]
        rw [smul_sub, smul_sub, smul_sub, smul_add, smul_smul, smul_smul]
        have hmid_smul : ((1 - lam) / 2) • π vmid + (lam / 2) • π vmid = (1 / 2 : ℝ) • π vmid := by
          rw [← add_smul]; ring_nf
        have h1a : (1 / 2 : ℝ) * (1 - lam) = (1 - lam) / 2 := by ring
        have h1b : (1 / 2 : ℝ) * lam = lam / 2 := by ring
        rw [h1a, h1b]
        calc ((1 - lam) / 2) • π vmin - ((1 - lam) / 2) • π vmid +
              ((lam / 2) • π vmax - (lam / 2) • π vmid)
            = ((1 - lam) / 2) • π vmin + (lam / 2) • π vmax -
              (((1 - lam) / 2) • π vmid + (lam / 2) • π vmid) := by abel
          _ = ((1 - lam) / 2) • π vmin + (lam / 2) • π vmax - (1 / 2 : ℝ) • π vmid := by
              rw [hmid_smul]
      rw [add_assoc, h1, ← hc, smul_smul]
      ring_nf
    rw [hm_eq] at hm_int
    refine ⟨vmid, hmid_V, decide (0 < c), hmid_G, |c| / 2, by positivity, ?_⟩
    have hsgn_eq : (|c| / 2) * sgn (decide (0 < c)) = c / 2 := by
      dsimp only [sgn]
      by_cases hpos : 0 < c
      · simp [hpos, abs_of_pos hpos]
      · have hneg : c < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc_ne0
        simp [hpos, abs_of_neg hneg]; ring
    rwa [hsgn_eq]
  have hhemi_uniq : ∀ (v : E3) (s : Bool) (G₁ : Set E3) (hG₁ : G₁ ∈ ℱ) (G₂ : Set E3) (hG₂ : G₂ ∈ ℱ),
      Hits G₁ v s → Hits G₂ v s → 0 < ⟪nG G₁ hG₁, d⟫ * ⟪nG G₂ hG₂, d⟫ → G₁ = G₂ := by
    intro v s G₁ hG₁ G₂ hG₂ ⟨hv₁, ε₁, hε₁, hint₁⟩ ⟨hv₂, ε₂, hε₂, hint₂⟩ hsame
    let ε : ℝ := min ε₁ ε₂
    have hε_pos : 0 < ε := lt_min hε₁ hε₂
    have hmem1 : π v + (ε * sgn s) • u ∈ interior (π '' G₁) := by
      have hconv1 : Convex ℝ (π '' G₁) :=
        (((hℱ_mem G₁).mp hG₁).1.convex (convex_convexHull ℝ _)).linear_image π
      have ht : ε / ε₁ ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨div_pos hε_pos hε₁, (div_le_one hε₁).mpr (min_le_left _ _)⟩
      have h := hconv1.add_smul_sub_mem_interior ⟨v, hv₁, rfl⟩ hint₁ ht
      have heq : π v + (ε / ε₁) • (π v + (ε₁ * sgn s) • u - π v) = π v + (ε * sgn s) • u := by
        rw [add_sub_cancel_left, smul_smul]
        congr 2
        field_simp [ne_of_gt hε₁]
      rwa [heq] at h
    have hmem2 : π v + (ε * sgn s) • u ∈ interior (π '' G₂) := by
      have hconv2 : Convex ℝ (π '' G₂) :=
        (((hℱ_mem G₂).mp hG₂).1.convex (convex_convexHull ℝ _)).linear_image π
      have ht : ε / ε₂ ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨div_pos hε_pos hε₂, (div_le_one hε₂).mpr (min_le_right _ _)⟩
      have h := hconv2.add_smul_sub_mem_interior ⟨v, hv₂, rfl⟩ hint₂ ht
      have heq : π v + (ε / ε₂) • (π v + (ε₂ * sgn s) • u - π v) = π v + (ε * sgn s) • u := by
        rw [add_sub_cancel_left, smul_smul]
        congr 2
        field_simp [ne_of_gt hε₂]
      rwa [heq] at h
    exact hhemi_disj G₁ hG₁ G₂ hG₂ hsame ⟨π v + (ε * sgn s) • u, hmem1, hmem2⟩
  have hvertex_le_two : ∀ v ∈ V,
      ((ℱ ×ˢ (Finset.univ : Finset Bool)).filter fun p => Hits p.1 v p.2).card ≤ 2 := by
    intro v hvV
    let Sv : Finset (Set E3 × Bool) :=
      (ℱ ×ˢ (Finset.univ : Finset Bool)).filter fun p => Hits p.1 v p.2
    change Sv.card ≤ 2
    by_cases hboth :
        (∃ (G₁ : Set E3) (hG₁ : G₁ ∈ ℱ), 0 < ⟪nG G₁ hG₁, d⟫ ∧ v ∈ G₁) ∧
        (∃ (G₂ : Set E3) (hG₂ : G₂ ∈ ℱ), ⟪nG G₂ hG₂, d⟫ < 0 ∧ v ∈ G₂)
    · obtain ⟨⟨G₁, hG₁, h1pos, hvG₁⟩, ⟨G₂, hG₂, h2neg, hvG₂⟩⟩ := hboth
      have hvQ : v ∈ Q := subset_convexHull ℝ (V : Set E3) hvV
      have ht₁ : ht v = hG G₁ hG₁ (π v) := (hG_eq_iff G₁ hG₁ v hvQ).mp hvG₁
      have ht₂ : ht v = hG G₂ hG₂ (π v) := (hG_eq_iff G₂ hG₂ v hvQ).mp hvG₂
      let g : E2 →ₗ[ℝ] ℝ :=
        { toFun := fun q =>
            ⟪nG G₂ hG₂, (φ.symm q : E3)⟫ / ⟪nG G₂ hG₂, d⟫ -
            ⟪nG G₁ hG₁, (φ.symm q : E3)⟫ / ⟪nG G₁ hG₁, d⟫
          map_add' := fun p q => by
            simp only [map_add, Submodule.coe_add, inner_add_right, add_div]; ring
          map_smul' := fun r p => by
            simp only [map_smul, SetLike.val_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul,
              mul_div_assoc]; ring }
      have hg_eq : ∀ p : E2, g (p - π v) = hG G₁ hG₁ p - hG G₂ hG₂ p := by
        intro p
        have h0 : hG G₁ hG₁ (π v) = hG G₂ hG₂ (π v) := ht₁.symm.trans ht₂
        have h1 : hG G₁ hG₁ p - hG G₁ hG₁ (π v) =
            -(⟪nG G₁ hG₁, (φ.symm (p - π v) : E3)⟫ / ⟪nG G₁ hG₁, d⟫) := by
          dsimp only [hG]
          rw [map_sub, Submodule.coe_sub, inner_sub_right]
          ring
        have h2 : hG G₂ hG₂ p - hG G₂ hG₂ (π v) =
            -(⟪nG G₂ hG₂, (φ.symm (p - π v) : E3)⟫ / ⟪nG G₂ hG₂, d⟫) := by
          dsimp only [hG]
          rw [map_sub, Submodule.coe_sub, inner_sub_right]
          ring
        change ⟪nG G₂ hG₂, (φ.symm (p - π v) : E3)⟫ / ⟪nG G₂ hG₂, d⟫ -
            ⟪nG G₁ hG₁, (φ.symm (p - π v) : E3)⟫ / ⟪nG G₁ hG₁, d⟫ = hG G₁ hG₁ p - hG G₂ hG₂ p
        linarith
      have hg_nonneg : ∀ p ∈ π '' Q, 0 ≤ g (p - π v) := by
        rintro _ ⟨x, hxQ, rfl⟩
        rw [hg_eq (π x)]
        have hle1 : ht x ≤ hG G₁ hG₁ (π x) := hG_upper G₁ hG₁ h1pos x hxQ
        have hle2 : hG G₂ hG₂ (π x) ≤ ht x := hG_lower G₂ hG₂ h2neg x hxQ
        linarith
      have hg_ne0 : g ≠ 0 := by
        intro hg0
        have hQsub : Q ⊆ G₁ := by
          intro x hxQ
          have h0 : g (π x - π v) = 0 := by rw [hg0, LinearMap.zero_apply]
          rw [hg_eq (π x)] at h0
          have hle1 : ht x ≤ hG G₁ hG₁ (π x) := hG_upper G₁ hG₁ h1pos x hxQ
          have hle2 : hG G₂ hG₂ (π x) ≤ ht x := hG_lower G₂ hG₂ h2neg x hxQ
          have hteq : ht x = hG G₁ hG₁ (π x) := by linarith
          exact (hG_eq_iff G₁ hG₁ x hxQ).mpr hteq
        have hVsubG : (V : Set E3) ⊆ G₁ := (subset_convexHull ℝ (V : Set E3)).trans hQsub
        have htop : affineSpan ℝ G₁ = ⊤ := top_le_iff.mp (hVspan ▸ affineSpan_mono ℝ hVsubG)
        have hdim3 : Module.finrank ℝ (affineSpan ℝ G₁).direction = 3 := by
          rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
        have hdim2 := ((hℱ_mem G₁).mp hG₁).2.2
        omega
      have hg_pos_int : ∀ p ∈ interior (π '' Q), 0 < g (p - π v) := by
        intro p hp
        obtain ⟨w₀, hw₀⟩ : ∃ w₀ : E2, g w₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hg_ne0 (LinearMap.ext hall)
        let w : E2 := if g w₀ < 0 then w₀ else -w₀
        have hgw : g w < 0 := by
          dsimp only [w]
          split_ifs with hlt
          · exact hlt
          · rw [map_neg]
            have hpos : 0 < g w₀ := lt_of_le_of_ne (not_lt.mp hlt) hw₀.symm
            linarith
        have hw_ne0 : w ≠ 0 := fun h0 => by rw [h0, map_zero] at hgw; linarith
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
        let δ : ℝ := r / (2 * ‖w‖)
        have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne0
        have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
        have hpδ : p + δ • w ∈ π '' Q := by
          apply interior_subset
          apply hr_sub
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt hδ_pos)]
          have hcalc : δ * ‖w‖ = r / 2 := by dsimp only [δ]; field_simp [ne_of_gt hnw]
          rw [hcalc]; linarith
        have hnn := hg_nonneg (p + δ • w) hpδ
        have hexp : g (p + δ • w - π v) = g (p - π v) + δ * g w := by
          rw [show p + δ • w - π v = (p - π v) + δ • w by abel, map_add, map_smul, smul_eq_mul]
        rw [hexp] at hnn
        have hneg : δ * g w < 0 := mul_neg_of_pos_of_neg hδ_pos hgw
        linarith
      have hs_forced : ∀ p ∈ Sv, 0 < sgn p.2 * g u := by
        intro ⟨G, s⟩ hp
        have hGF : G ∈ ℱ := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hhits : Hits G v s := (Finset.mem_filter.mp hp).2
        obtain ⟨_, ε, hε_pos, hint⟩ := hhits
        have hsubQ : π '' G ⊆ π '' Q := Set.image_mono (((hℱ_mem G).mp hGF).1.subset)
        have hintQ : π v + (ε * sgn s) • u ∈ interior (π '' Q) := interior_mono hsubQ hint
        have hpos := hg_pos_int _ hintQ
        rw [add_sub_cancel_left, map_smul, smul_eq_mul, mul_assoc] at hpos
        exact pos_of_mul_pos_right hpos (le_of_lt hε_pos)
      let hemi : Set E3 × Bool → Bool := fun p =>
        if hG : p.1 ∈ ℱ then decide (0 < ⟪nG p.1 hG, d⟫) else false
      have hinj : Set.InjOn hemi (Sv : Set (Set E3 × Bool)) := by
        intro ⟨G₁', s₁⟩ h1 ⟨G₂', s₂⟩ h2 heq
        have h1' : (G₁', s₁) ∈ Sv := h1
        have h2' : (G₂', s₂) ∈ Sv := h2
        have hG₁' : G₁' ∈ ℱ := (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).1
        have hG₂' : G₂' ∈ ℱ := (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).1
        have hs1 := hs_forced (G₁', s₁) h1'
        have hs2 := hs_forced (G₂', s₂) h2'
        have hs_eq : s₁ = s₂ := by
          cases s₁ <;> cases s₂ <;> simp only [sgn, ↓reduceIte, Bool.false_eq_true] at hs1 hs2 <;>
            first | rfl | linarith
        subst hs_eq
        dsimp only [hemi] at heq
        rw [dif_pos hG₁', dif_pos hG₂'] at heq
        have hsame : 0 < ⟪nG G₁' hG₁', d⟫ * ⟪nG G₂' hG₂', d⟫ := by
          by_cases h1p : 0 < ⟪nG G₁' hG₁', d⟫
          · have h2p : 0 < ⟪nG G₂' hG₂', d⟫ := by
              have : decide (0 < ⟪nG G₂' hG₂', d⟫) = true := by
                rw [← heq]; simp [h1p]
              exact of_decide_eq_true this
            exact mul_pos h1p h2p
          · have h1n : ⟪nG G₁' hG₁', d⟫ < 0 :=
              lt_of_le_of_ne (not_lt.mp h1p) (hd_inner_ne0 G₁' hG₁')
            have h2np : ¬ (0 < ⟪nG G₂' hG₂', d⟫) := by
              have : decide (0 < ⟪nG G₂' hG₂', d⟫) = false := by
                rw [← heq]; simp [h1p]
              exact of_decide_eq_false this
            have h2n : ⟪nG G₂' hG₂', d⟫ < 0 :=
              lt_of_le_of_ne (not_lt.mp h2np) (hd_inner_ne0 G₂' hG₂')
            exact mul_pos_of_neg_of_neg h1n h2n
        have hGeq : G₁' = G₂' := hhemi_uniq v s₁ G₁' hG₁' G₂' hG₂'
          (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2').2 hsame
        rw [hGeq]
      have hcard : Sv.card = (Sv.image hemi).card := (Finset.card_image_of_injOn hinj).symm
      rw [hcard]
      exact le_trans (Finset.card_le_univ _) (by decide)
    · have hsame_all : ∀ p₁ ∈ Sv, ∀ p₂ ∈ Sv,
          ∀ (hG₁ : p₁.1 ∈ ℱ) (hG₂ : p₂.1 ∈ ℱ),
            0 < ⟪nG p₁.1 hG₁, d⟫ * ⟪nG p₂.1 hG₂, d⟫ := by
        intro ⟨G₁, s₁⟩ h1 ⟨G₂, s₂⟩ h2 hG₁ hG₂
        have hv1 : v ∈ G₁ := (Finset.mem_filter.mp h1).2.1
        have hv2 : v ∈ G₂ := (Finset.mem_filter.mp h2).2.1
        rcases lt_or_gt_of_ne (hd_inner_ne0 G₁ hG₁) with h1n | h1p <;>
        rcases lt_or_gt_of_ne (hd_inner_ne0 G₂ hG₂) with h2n | h2p
        · exact mul_pos_of_neg_of_neg h1n h2n
        · exact absurd ⟨⟨G₂, hG₂, h2p, hv2⟩, ⟨G₁, hG₁, h1n, hv1⟩⟩ hboth
        · exact absurd ⟨⟨G₁, hG₁, h1p, hv1⟩, ⟨G₂, hG₂, h2n, hv2⟩⟩ hboth
        · exact mul_pos h1p h2p
      have hinj : Set.InjOn Prod.snd (Sv : Set (Set E3 × Bool)) := by
        intro ⟨G₁, s₁⟩ h1 ⟨G₂, s₂⟩ h2 heq
        dsimp only at heq
        subst heq
        have h1' : (G₁, s₁) ∈ Sv := h1
        have h2' : (G₂, s₁) ∈ Sv := h2
        have hG₁ : G₁ ∈ ℱ := (Finset.mem_product.mp (Finset.mem_filter.mp h1').1).1
        have hG₂ : G₂ ∈ ℱ := (Finset.mem_product.mp (Finset.mem_filter.mp h2').1).1
        have hGeq := hhemi_uniq v s₁ G₁ hG₁ G₂ hG₂
          (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2').2
          (hsame_all (G₁, s₁) h1' (G₂, s₁) h2' hG₁ hG₂)
        rw [hGeq]
      have hcard : Sv.card = (Sv.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      rw [hcard]
      exact le_trans (Finset.card_le_univ _) (by decide)
  have hlower : ℱ.card ≤
      ∑ G ∈ ℱ, ((V ×ˢ (Finset.univ : Finset Bool)).filter fun p => Hits G p.1 p.2).card := by
    calc ℱ.card = ∑ _G ∈ ℱ, 1 := by simp
      _ ≤ ∑ G ∈ ℱ, ((V ×ˢ (Finset.univ : Finset Bool)).filter fun p => Hits G p.1 p.2).card := by
          refine Finset.sum_le_sum fun G hG => ?_
          obtain ⟨v, hvV, s, hhits⟩ := hex_hit G hG
          exact Finset.card_pos.mpr ⟨(v, s),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvV, Finset.mem_univ s⟩, hhits⟩⟩
  have hswap :
      (∑ G ∈ ℱ, ((V ×ˢ (Finset.univ : Finset Bool)).filter fun p => Hits G p.1 p.2).card) =
      ∑ v ∈ V, ((ℱ ×ˢ (Finset.univ : Finset Bool)).filter fun p => Hits p.1 v p.2).card := by
    simp only [Finset.card_filter, Finset.sum_product]
    rw [Finset.sum_comm]
  have hupper :
      (∑ v ∈ V, ((ℱ ×ˢ (Finset.univ : Finset Bool)).filter fun p => Hits p.1 v p.2).card) ≤
      2 * V.card := by
    calc (∑ v ∈ V, ((ℱ ×ˢ (Finset.univ : Finset Bool)).filter fun p => Hits p.1 v p.2).card)
        ≤ ∑ _v ∈ V, 2 := Finset.sum_le_sum hvertex_le_two
      _ = 2 * V.card := by simp [mul_comm]
  omega

/-! ### Section 3: Polar Duality at a Vertex in `ℝ⁴` -/

private lemma span_eq_top_of_affineSpan_top {n : ℕ} {S : Set (En n)}
    (hspan : affineSpan ℝ S = ⊤) :
    Submodule.span ℝ S = ⊤ := by
  have hvec : vectorSpan ℝ S = ⊤ := by
    rw [← direction_affineSpan, hspan, AffineSubspace.direction_top]
  rw [eq_top_iff, ← hvec]
  rw [show vectorSpan ℝ S = Submodule.span ℝ (S -ᵥ S) from rfl, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)

private lemma affineSubspace_eq_top {n : ℕ} {s : AffineSubspace ℝ (En n)}
    (hne : (s : Set (En n)).Nonempty) (hdir : s.direction = ⊤) : s = ⊤ := by
  ext x
  simp only [AffineSubspace.mem_top, iff_true]
  obtain ⟨p, hp⟩ := hne
  have hmem : x -ᵥ p ∈ s.direction := by rw [hdir]; trivial
  simpa using AffineSubspace.vadd_mem_of_mem_direction hmem hp

private lemma exists_pos_slack {n : ℕ} (R : Finset (En n)) (y z : En n)
    (hneg : ∀ w ∈ R, ⟪y, w⟫ < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ R, ⟪y + ε • z, w⟫ < 0 ∧ ⟪y - ε • z, w⟫ < 0 := by
  classical
  let denom : ℝ := 1 + ∑ w ∈ R, (|⟪z, w⟫| + 1) / (-⟪y, w⟫)
  have hterm_pos : ∀ w ∈ R, 0 ≤ (|⟪z, w⟫| + 1) / (-⟪y, w⟫) := fun w hw =>
    div_nonneg (by positivity) (le_of_lt (neg_pos.mpr (hneg w hw)))
  have hdenom_pos : 0 < denom := by
    have hsum_nn : 0 ≤ ∑ w ∈ R, (|⟪z, w⟫| + 1) / (-⟪y, w⟫) := Finset.sum_nonneg hterm_pos
    dsimp only [denom]; linarith
  refine ⟨denom⁻¹, inv_pos.mpr hdenom_pos, fun w hw => ?_⟩
  have hny : 0 < -⟪y, w⟫ := neg_pos.mpr (hneg w hw)
  have hterm_le : (|⟪z, w⟫| + 1) / (-⟪y, w⟫) < denom := by
    have h1 : (|⟪z, w⟫| + 1) / (-⟪y, w⟫) ≤ ∑ u ∈ R, (|⟪z, u⟫| + 1) / (-⟪y, u⟫) :=
      Finset.single_le_sum hterm_pos hw
    dsimp only [denom]; linarith
  have hmul : denom⁻¹ * (|⟪z, w⟫| + 1) < -⟪y, w⟫ := by
    have h1 := (div_lt_iff₀ hny).mp hterm_le
    rw [inv_mul_eq_div, div_lt_iff₀ hdenom_pos]
    linarith
  have habs : denom⁻¹ * |⟪z, w⟫| < -⟪y, w⟫ := by
    have hpos : 0 < denom⁻¹ := inv_pos.mpr hdenom_pos
    nlinarith
  have h1 : ⟪z, w⟫ ≤ |⟪z, w⟫| := le_abs_self _
  have h2 : -⟪z, w⟫ ≤ |⟪z, w⟫| := neg_le_abs _
  have hpos : 0 < denom⁻¹ := inv_pos.mpr hdenom_pos
  constructor
  · rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    nlinarith
  · rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    nlinarith

private theorem origin_edges_le_two_mul_facets (S' : Finset E)
    (hspan : affineSpan ℝ (S' : Set E) = ⊤)
    (h0 : (0 : E) ∈ S')
    (h0_exp : IsExposed ℝ (convexHull ℝ (S' : Set E)) {0})
    (F₀ : Finset (Set E))
    (hF₀ : ∀ H, H ∈ F₀ ↔ IsExposed ℝ (convexHull ℝ (S' : Set E)) H ∧ H.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ H).direction = 3 ∧ (0 : E) ∈ H) :
    {e : Set E | (IsExposed ℝ (convexHull ℝ (S' : Set E)) e ∧ e.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ e).direction = 1) ∧ (0 : E) ∈ e}.ncard ≤ 2 * F₀.card := by
  classical
  let P' : Set E := convexHull ℝ (S' : Set E)
  have hspan_lin : Submodule.span ℝ (S' : Set E) = ⊤ :=
    span_eq_top_of_affineSpan_top hspan
  have hS'_card_pos : (0 : ℝ) < S'.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  -- Step 1: Barycenter p₀ ∈ P' with ⟪c, p₀⟫ < 0 for every nonzero c in the dual cone
  let p₀ : E := ((S'.card : ℝ)⁻¹) • ∑ w ∈ S', w
  have hp₀_neg : ∀ c : E, c ≠ 0 → (∀ w ∈ S', ⟪c, w⟫ ≤ 0) → ⟪c, p₀⟫ < 0 := by
    intro c hc_ne0 hle
    have hsum_le : ∑ w ∈ S', ⟪c, w⟫ ≤ 0 := Finset.sum_nonpos hle
    have hinner : ⟪c, p₀⟫ = (S'.card : ℝ)⁻¹ * ∑ w ∈ S', ⟪c, w⟫ := by
      dsimp only [p₀]
      rw [inner_smul_right, inner_sum]
    have hle0 : ⟪c, p₀⟫ ≤ 0 := by
      rw [hinner]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hS'_card_pos)) hsum_le
    rcases lt_or_eq_of_le hle0 with hlt | heq
    · exact hlt
    · exfalso
      rw [hinner] at heq
      have hsum0 : ∑ w ∈ S', ⟪c, w⟫ = 0 :=
        (mul_eq_zero.mp heq).resolve_left (inv_ne_zero (ne_of_gt hS'_card_pos))
      have hall0 : ∀ w ∈ S', ⟪c, w⟫ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonpos hle).mp hsum0
      have hc_orth : c ∈ (Submodule.span ℝ (S' : Set E))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        have hsub : Submodule.span ℝ (S' : Set E) ≤ LinearMap.ker (innerSL ℝ c).toLinearMap := by
          rw [Submodule.span_le]
          intro w hw
          exact hall0 w hw
        rw [real_inner_comm]
        exact hsub hu
      rw [hspan_lin, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hc_orth
      exact hc_ne0 hc_orth
  -- Strictly exposing functional a₀ at 0, scaled to y₀ ∈ Q°
  obtain ⟨a₀, ha₀_eq⟩ := (isExposed_iff_inner (Set.singleton_nonempty (0 : E))).mp h0_exp
  have ha₀_le_P : ∀ x ∈ P', ⟪a₀, x⟫ ≤ 0 := by
    have h0_mem : (0 : E) ∈ {x | x ∈ P' ∧ ∀ y ∈ P', ⟪a₀, y⟫ ≤ ⟪a₀, x⟫} := by
      rw [← ha₀_eq]; exact Set.mem_singleton 0
    intro x hx
    simpa [inner_zero_right] using h0_mem.2 x hx
  have ha₀_lt : ∀ w ∈ S', w ≠ 0 → ⟪a₀, w⟫ < 0 := by
    intro w hw hw0
    have hwP : w ∈ P' := subset_convexHull ℝ (S' : Set E) hw
    rcases lt_or_eq_of_le (ha₀_le_P w hwP) with hlt | heq
    · exact hlt
    · exfalso
      have hw_in : w ∈ ({0} : Set E) := by
        rw [ha₀_eq]
        exact ⟨hwP, fun y hy => (ha₀_le_P y hy).trans_eq heq.symm⟩
      exact hw0 (Set.mem_singleton_iff.mp hw_in)
  have ha₀_ne0 : a₀ ≠ 0 := by
    intro h0'
    have hsub : (S' : Set E) ⊆ {0} := by
      intro w hw
      by_contra hw0
      have hlt := ha₀_lt w hw (Set.mem_singleton_iff.not.mp hw0)
      rw [h0', inner_zero_left] at hlt
      exact lt_irrefl _ hlt
    have htop : Submodule.span ℝ ({0} : Set E) = ⊤ :=
      top_le_iff.mp (hspan_lin ▸ Submodule.span_mono hsub)
    have h0dim : Module.finrank ℝ (Submodule.span ℝ ({0} : Set E)) = 0 := by
      simp
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at h0dim
    omega
  have ha₀_p₀ : ⟪a₀, p₀⟫ < 0 := hp₀_neg a₀ ha₀_ne0 fun w hw => ha₀_le_P w (subset_convexHull ℝ _ hw)
  have hp₀_ne0 : p₀ ≠ 0 := fun h => by rw [h, inner_zero_right] at ha₀_p₀; exact lt_irrefl _ ha₀_p₀
  -- Step 2: Define the polar polytope Q° = {y | ⟪y, p₀⟫ = -1 ∧ ∀ w ∈ S', ⟪y, w⟫ ≤ 0}
  let Qdeg : Set E := {y : E | ⟪y, p₀⟫ = -1 ∧ ∀ w ∈ S', ⟪y, w⟫ ≤ 0}
  let y₀ : E := (-⟪a₀, p₀⟫)⁻¹ • a₀
  have hy₀_mem : y₀ ∈ Qdeg := by
    have hpos : 0 < -⟪a₀, p₀⟫ := neg_pos.mpr ha₀_p₀
    refine ⟨?_, fun w hw => ?_⟩
    · dsimp only [y₀]
      rw [inner_smul_left, RCLike.conj_to_real, inv_neg, neg_mul,
        inv_mul_cancel₀ (ne_of_lt ha₀_p₀)]
    · dsimp only [y₀]
      rw [inner_smul_left, RCLike.conj_to_real]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hpos))
        (ha₀_le_P w (subset_convexHull ℝ _ hw))
  have hy₀_lt : ∀ w ∈ S', w ≠ 0 → ⟪y₀, w⟫ < 0 := by
    intro w hw hw0
    have hpos : 0 < -⟪a₀, p₀⟫ := neg_pos.mpr ha₀_p₀
    dsimp only [y₀]
    rw [inner_smul_left, RCLike.conj_to_real]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hpos) (ha₀_lt w hw hw0)
  have hQdeg_conv : Convex ℝ Qdeg := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    refine ⟨?_, fun w hw => ?_⟩
    · rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, hy₁.1, hy₂.1]
      linarith
    · rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real]
      have h1 : a * ⟪y₁, w⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (hy₁.2 w hw)
      have h2 : b * ⟪y₂, w⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (hy₂.2 w hw)
      linarith
  have hQdeg_closed : IsClosed Qdeg := by
    have hEq : Qdeg = {y : E | ⟪y, p₀⟫ = -1} ∩ ⋂ w ∈ (S' : Set E), {y : E | ⟪y, w⟫ ≤ 0} := by
      ext y; simp [Qdeg]
    rw [hEq]
    refine (isClosed_eq (continuous_id.inner continuous_const) continuous_const).inter ?_
    exact isClosed_biInter fun w _ =>
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hQdeg_bounded : Bornology.IsBounded Qdeg := by
    have hbound_w : ∀ y ∈ Qdeg, ∀ w ∈ S', |⟪y, w⟫| ≤ (S'.card : ℝ) := by
      intro y hy w hw
      have hsum : ∑ u ∈ S', ⟪y, u⟫ = -(S'.card : ℝ) := by
        have h1 : ⟪y, p₀⟫ = (S'.card : ℝ)⁻¹ * ∑ u ∈ S', ⟪y, u⟫ := by
          dsimp only [p₀]; rw [inner_smul_right, inner_sum]
        rw [hy.1] at h1
        have hne : (S'.card : ℝ) ≠ 0 := ne_of_gt hS'_card_pos
        field_simp [hne] at h1
        linarith
      have hsplit : ∑ u ∈ S', ⟪y, u⟫ = ⟪y, w⟫ + ∑ u ∈ S'.erase w, ⟪y, u⟫ :=
        (Finset.add_sum_erase S' (fun u => ⟪y, u⟫) hw).symm
      have hrest : ∑ u ∈ S'.erase w, ⟪y, u⟫ ≤ 0 :=
        Finset.sum_nonpos fun u hu => hy.2 u (Finset.mem_of_mem_erase hu)
      have hge : -(S'.card : ℝ) ≤ ⟪y, w⟫ := by linarith
      have hle : ⟪y, w⟫ ≤ 0 := hy.2 w hw
      rw [abs_le]
      exact ⟨hge, by linarith⟩
    have hex_coef : ∀ i : Fin 4, ∃ f : E → ℝ,
        ∑ w ∈ S', f w • w = EuclideanSpace.single i (1 : ℝ) := by
      intro i
      have hmem : EuclideanSpace.single i (1 : ℝ) ∈ Submodule.span ℝ (S' : Set E) := by
        rw [hspan_lin]; trivial
      obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp hmem
      exact ⟨f, hf⟩
    choose coef hcoef using hex_coef
    let M : ℝ := ∑ i : Fin 4, ∑ w ∈ S', |coef i w| * (S'.card : ℝ)
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun w _ => mul_nonneg (abs_nonneg _) (le_of_lt hS'_card_pos)
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨2 * M, fun y hy => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ i : Fin 4, |y i| ≤ M := by
      intro i
      have hyi : y i = ∑ w ∈ S', coef i w * ⟪w, y⟫ := by
        have h1 : ⟪EuclideanSpace.single i (1 : ℝ), y⟫ = y i := by
          simp [EuclideanSpace.inner_single_left]
        rw [← h1, ← hcoef i, sum_inner]
        refine Finset.sum_congr rfl fun w _ => by rw [inner_smul_left, RCLike.conj_to_real]
      rw [hyi]
      calc |∑ w ∈ S', coef i w * ⟪w, y⟫|
          ≤ ∑ w ∈ S', |coef i w * ⟪w, y⟫| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ w ∈ S', |coef i w| * |⟪y, w⟫| := by
            refine Finset.sum_congr rfl fun w _ => by rw [abs_mul, real_inner_comm]
        _ ≤ ∑ w ∈ S', |coef i w| * (S'.card : ℝ) := Finset.sum_le_sum fun w hw =>
            mul_le_mul_of_nonneg_left (hbound_w y hy w hw) (abs_nonneg _)
        _ ≤ M := Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun w _ =>
            mul_nonneg (abs_nonneg _) (le_of_lt hS'_card_pos)) (Finset.mem_univ i)
    have hsq : ‖y‖ ^ 2 ≤ (2 * M) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin 4, ‖y i‖ ^ 2
          ≤ ∑ _i : Fin 4, M ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (y i), hcoord i]) (hcoord i)
        _ = 4 * M ^ 2 := by simp
        _ = (2 * M) ^ 2 := by ring
    nlinarith [norm_nonneg y]
  have hQdeg_compact : IsCompact Qdeg :=
    Metric.isCompact_of_isClosed_isBounded hQdeg_closed hQdeg_bounded
  -- Step 3: Extreme points of Q° inject into F₀, so Q° = convexHull ℝ VQ with VQ.card ≤ F₀.card
  let faceOf : E → Set E := fun y => {x | x ∈ P' ∧ ⟪y, x⟫ = 0}
  have hy_le_P : ∀ y ∈ Qdeg, ∀ x ∈ P', ⟪y, x⟫ ≤ 0 := by
    intro y hy x hx
    rw [Finset.mem_convexHull'] at hx
    obtain ⟨w, hw0, _, hsum⟩ := hx
    rw [← hsum, inner_sum]
    exact Finset.sum_nonpos fun u hu => by
      rw [inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (hw0 u hu) (hy.2 u hu)
  have hface_exp : ∀ y ∈ Qdeg, IsExposed ℝ P' (faceOf y) := by
    intro y hy _
    refine ⟨innerSL ℝ y, ?_⟩
    ext x
    simp only [faceOf, Set.mem_ofPred_eq, innerSL_apply_apply]
    constructor
    · rintro ⟨hxP, h0'⟩
      exact ⟨hxP, fun z hzP => (hy_le_P y hy z hzP).trans_eq h0'.symm⟩
    · rintro ⟨hxP, hmax⟩
      have hle : ⟪y, x⟫ ≤ 0 := hy_le_P y hy x hxP
      have hge : 0 ≤ ⟪y, x⟫ := by
        simpa [inner_zero_right] using hmax 0 (subset_convexHull ℝ (S' : Set E) h0)
      exact ⟨hxP, le_antisymm hle hge⟩
  have hext_mem_F₀ : ∀ y ∈ Qdeg.extremePoints ℝ, faceOf y ∈ F₀ := by
    intro y hy_ext
    have hy : y ∈ Qdeg := hy_ext.1
    have hy_ne0 : y ≠ 0 := fun h0' => by
      have hy1 := hy.1
      rw [h0', inner_zero_left] at hy1
      linarith
    have h0_face : (0 : E) ∈ faceOf y :=
      ⟨subset_convexHull ℝ (S' : Set E) h0, inner_zero_right y⟩
    have hexp : IsExposed ℝ P' (faceOf y) := hface_exp y hy
    let Ty : Finset E := S'.filter fun w => ⟪y, w⟫ = 0
    have hTy_coe : (Ty : Set E) = (S' : Set E) ∩ faceOf y := by
      ext w
      simp only [Ty, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_inter_iff,
        faceOf]
      exact ⟨fun ⟨hwS, hw0⟩ => ⟨hwS, subset_convexHull ℝ _ hwS, hw0⟩,
        fun ⟨hwS, _, hw0⟩ => ⟨hwS, hw0⟩⟩
    have hface_hull : faceOf y = convexHull ℝ (Ty : Set E) := by
      rw [hTy_coe]; exact exposed_eq_convexHull_inter hexp ⟨0, h0_face⟩
    have h0_Ty : (0 : E) ∈ Ty := Finset.mem_filter.mpr ⟨h0, inner_zero_right y⟩
    have hdir_eq : (affineSpan ℝ (faceOf y)).direction = Submodule.span ℝ (Ty : Set E) := by
      rw [hface_hull, affineSpan_convexHull, direction_affineSpan]
      apply le_antisymm
      · rw [show vectorSpan ℝ (Ty : Set E) =
          Submodule.span ℝ ((Ty : Set E) -ᵥ (Ty : Set E)) from rfl, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
      · rw [Submodule.span_le]
        intro w hw
        have h : w -ᵥ (0 : E) ∈ vectorSpan ℝ (Ty : Set E) :=
          vsub_mem_vectorSpan ℝ hw (Finset.mem_coe.mpr h0_Ty)
        simpa using h
    have hdim_le : Module.finrank ℝ (Submodule.span ℝ (Ty : Set E)) ≤ 3 := by
      have hsub : Submodule.span ℝ (Ty : Set E) ≤ (Submodule.span ℝ {y})ᗮ := by
        rw [Submodule.span_le]
        intro w hw
        show w ∈ (Submodule.span ℝ {y})ᗮ
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact (Finset.mem_filter.mp hw).2
      have hdim_orth : Module.finrank ℝ (Submodule.span ℝ {y})ᗮ = 3 := by
        have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {y})
        rw [finrank_span_singleton hy_ne0, finrank_euclideanSpace_fin] at hsum
        omega
      exact le_trans (Submodule.finrank_mono hsub) (le_of_eq hdim_orth)
    have hdim_ge : 3 ≤ Module.finrank ℝ (Submodule.span ℝ (Ty : Set E)) := by
      by_contra hlt
      push Not at hlt
      let U : Submodule ℝ E := Submodule.span ℝ (Ty : Set E) ⊔ Submodule.span ℝ {p₀}
      have hU_dim : Module.finrank ℝ U ≤ 3 := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq
          (Submodule.span ℝ (Ty : Set E)) (Submodule.span ℝ {p₀})
        have h2 : Module.finrank ℝ (Submodule.span ℝ {p₀}) = 1 := finrank_span_singleton hp₀_ne0
        dsimp only [U]; omega
      have hU_orth_ne : Uᗮ ≠ ⊥ := by
        intro hbot
        have hsum := Submodule.finrank_add_finrank_orthogonal U
        rw [hbot, finrank_bot, finrank_euclideanSpace_fin] at hsum
        omega
      obtain ⟨z, hz_mem, hz_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_orth_ne
      have hz_p₀ : ⟪z, p₀⟫ = 0 := by
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self p₀)) hz_mem
      have hz_Ty : ∀ w ∈ Ty, ⟪z, w⟫ = 0 := fun w hw => by
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.mem_sup_left (Submodule.subset_span hw)) hz_mem
      let R : Finset E := S'.filter fun w => ⟪y, w⟫ ≠ 0
      have hR_neg : ∀ w ∈ R, ⟪y, w⟫ < 0 := fun w hw =>
        lt_of_le_of_ne (hy.2 w (Finset.mem_filter.mp hw).1) (Finset.mem_filter.mp hw).2
      obtain ⟨ε, hε_pos, hε_lt⟩ := exists_pos_slack R y z hR_neg
      have hplus : y + ε • z ∈ Qdeg := by
        refine ⟨?_, fun w hw => ?_⟩
        · rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hy.1, hz_p₀, mul_zero, add_zero]
        · by_cases hw0 : ⟪y, w⟫ = 0
          · rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hw0,
              hz_Ty w (Finset.mem_filter.mpr ⟨hw, hw0⟩), mul_zero, add_zero]
          · exact le_of_lt (hε_lt w (Finset.mem_filter.mpr ⟨hw, hw0⟩)).1
      have hminus : y - ε • z ∈ Qdeg := by
        refine ⟨?_, fun w hw => ?_⟩
        · rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hy.1, hz_p₀, mul_zero, sub_zero]
        · by_cases hw0 : ⟪y, w⟫ = 0
          · rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hw0,
              hz_Ty w (Finset.mem_filter.mpr ⟨hw, hw0⟩), mul_zero, sub_zero]
          · exact le_of_lt (hε_lt w (Finset.mem_filter.mpr ⟨hw, hw0⟩)).2
      have hopen : y ∈ openSegment ℝ (y + ε • z) (y - ε • z) := by
        refine ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, ?_⟩
        rw [smul_add, smul_sub]
        have h1 : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y = y := by rw [← add_smul]; norm_num
        calc (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (ε • z) + ((1 / 2 : ℝ) • y - (1 / 2 : ℝ) • (ε • z))
            = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y := by abel
          _ = y := h1
      have heq : y + ε • z = y := hy_ext.2 hplus hminus hopen
      have hzero : ε • z = 0 := add_eq_left.mp heq
      exact hz_ne0 ((smul_eq_zero.mp hzero).resolve_left (ne_of_gt hε_pos))
    exact (hF₀ (faceOf y)).mpr ⟨hexp, ⟨0, h0_face⟩, by rw [hdir_eq]; omega, h0_face⟩
  have hface_inj : Set.InjOn faceOf (Qdeg.extremePoints ℝ) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hF₁ := (hF₀ (faceOf y₁)).mp (hext_mem_F₀ y₁ hy₁)
    have hdim3 : Module.finrank ℝ (vectorSpan ℝ (faceOf y₁)) = 3 := by
      rw [← direction_affineSpan]; exact hF₁.2.2.1
    have hdim_orth : Module.finrank ℝ (vectorSpan ℝ (faceOf y₁))ᗮ = 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ (faceOf y₁))
      rw [hdim3, finrank_euclideanSpace_fin] at hsum
      omega
    have horth : ∀ y ∈ Qdeg, faceOf y = faceOf y₁ → y ∈ (vectorSpan ℝ (faceOf y₁))ᗮ := by
      intro y _ hfeq
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hsub : vectorSpan ℝ (faceOf y₁) ≤ LinearMap.ker (innerSL ℝ y).toLinearMap := by
        rw [show vectorSpan ℝ (faceOf y₁) =
          Submodule.span ℝ (faceOf y₁ -ᵥ faceOf y₁) from rfl, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [← hfeq] at ha hb
        change ⟪y, a - b⟫ = 0
        rw [inner_sub_right, ha.2, hb.2, sub_self]
      rw [real_inner_comm]
      exact hsub hu
    have hy₁_orth : y₁ ∈ (vectorSpan ℝ (faceOf y₁))ᗮ := horth y₁ hy₁.1 rfl
    have hy₂_orth : y₂ ∈ (vectorSpan ℝ (faceOf y₁))ᗮ := horth y₂ hy₂.1 heq.symm
    have hy₁_ne0 : y₁ ≠ 0 := fun h0' => by
      have hy1 := hy₁.1.1
      rw [h0', inner_zero_left] at hy1
      linarith
    have hspan_eq : Submodule.span ℝ {y₁} = (vectorSpan ℝ (faceOf y₁))ᗮ :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy₁_orth))
        (by rw [finrank_span_singleton hy₁_ne0, hdim_orth])
    rw [← hspan_eq, Submodule.mem_span_singleton] at hy₂_orth
    obtain ⟨c, hc⟩ := hy₂_orth
    have hc1 : c = 1 := by
      have h := congrArg (fun v : E => ⟪v, p₀⟫) hc
      rw [inner_smul_left, RCLike.conj_to_real, hy₁.1.1, hy₂.1.1] at h
      linarith
    rw [← hc, hc1, one_smul]
  have hext_fin : (Qdeg.extremePoints ℝ).Finite :=
    Set.Finite.of_finite_image (F₀.finite_toSet.subset fun _ ⟨y, hy, h⟩ => h ▸ hext_mem_F₀ y hy)
      hface_inj
  let VQ : Finset E := hext_fin.toFinset
  have hVQ_coe : (VQ : Set E) = Qdeg.extremePoints ℝ := hext_fin.coe_toFinset
  have hVQ_card : VQ.card ≤ F₀.card := by
    have hsub : faceOf '' (VQ : Set E) ⊆ (F₀ : Set (Set E)) := by
      rintro _ ⟨y, hy, rfl⟩
      exact hext_mem_F₀ y (hVQ_coe ▸ hy)
    have h1 : VQ.card = (faceOf '' (VQ : Set E)).ncard := by
      rw [Set.InjOn.ncard_image (hVQ_coe ▸ hface_inj), Set.ncard_coe_finset]
    rw [h1, ← Set.ncard_coe_finset F₀]
    exact Set.ncard_le_ncard hsub F₀.finite_toSet
  have hQdeg_hull : Qdeg = convexHull ℝ (VQ : Set E) := by
    have hKM := closure_convexHull_extremePoints hQdeg_compact hQdeg_conv
    rw [← hVQ_coe] at hKM
    have hcl : IsClosed (convexHull ℝ (VQ : Set E)) :=
      (VQ.finite_toSet.isCompact_convexHull ℝ).isClosed
    rw [hcl.closure_eq] at hKM
    exact hKM.symm
  -- Step 4: Project A = {y | ⟪y, p₀⟫ = -1} linearly onto E3 via UA = (span {p₀})ᗮ ≃ₗᵢ E3
  let UA : Submodule ℝ E := (Submodule.span ℝ {p₀})ᗮ
  have hUA_dim : Module.finrank ℝ UA = 3 := by
    have hsum : Module.finrank ℝ (Submodule.span ℝ {p₀}) + Module.finrank ℝ UA =
        Module.finrank ℝ E := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {p₀})
    rw [finrank_span_singleton hp₀_ne0, finrank_euclideanSpace_fin] at hsum
    omega
  let φ : UA ≃ₗᵢ[ℝ] E3 := ((stdOrthonormalBasis ℝ UA).reindex (finCongr hUA_dim)).repr
  have hp₀2_ne0 : ‖p₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp₀_ne0)
  have hperpA : ∀ y : E, y - (⟪p₀, y⟫ / ‖p₀‖ ^ 2) • p₀ ∈ UA := fun y => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hp₀2_ne0, sub_self]
  let projA : E →ₗ[ℝ] UA :=
    { toFun := fun y => ⟨y - (⟪p₀, y⟫ / ‖p₀‖ ^ 2) • p₀, hperpA y⟩
      map_add' := fun x y => by
        apply Subtype.ext
        simp only [Submodule.coe_add, inner_add_right, add_div, add_smul]
        abel
      map_smul' := fun c x => by
        apply Subtype.ext
        simp only [SetLike.val_smul, RingHom.id_apply, inner_smul_right, mul_div_assoc,
          smul_sub, smul_smul] }
  let ψ : E →ₗ[ℝ] E3 := φ.toLinearMap.comp projA
  let ψInv : E3 → E := fun z => (φ.symm z : E) - (1 / ‖p₀‖ ^ 2) • p₀
  have hψ_inv_left : ∀ y ∈ Qdeg, ψInv (ψ y) = y := by
    intro y hy
    have hpy : ⟪p₀, y⟫ = -1 := by rw [real_inner_comm]; exact hy.1
    change (φ.symm (φ (projA y)) : E) - (1 / ‖p₀‖ ^ 2) • p₀ = y
    rw [φ.symm_apply_apply]
    change (y - (⟪p₀, y⟫ / ‖p₀‖ ^ 2) • p₀) - (1 / ‖p₀‖ ^ 2) • p₀ = y
    rw [hpy, neg_div, neg_smul, sub_neg_eq_add, add_sub_cancel_right]
  have hψ_inv_right : ∀ z : E3, ψ (ψInv z) = z := by
    intro z
    have horth : ⟪p₀, (φ.symm z : E)⟫ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (φ.symm z).2
    have hinner : ⟪p₀, ψInv z⟫ = -1 := by
      dsimp only [ψInv]
      rw [inner_sub_right, horth, inner_smul_right, real_inner_self_eq_norm_sq,
        one_div, inv_mul_cancel₀ hp₀2_ne0, zero_sub]
    have hproj : projA (ψInv z) = φ.symm z := by
      apply Subtype.ext
      change ψInv z - (⟪p₀, ψInv z⟫ / ‖p₀‖ ^ 2) • p₀ = (φ.symm z : E)
      rw [hinner, neg_div, neg_smul, sub_neg_eq_add]
      dsimp only [ψInv]
      rw [sub_add_cancel]
    change φ (projA (ψInv z)) = z
    rw [hproj, φ.apply_symm_apply]
  have hψ_inj_Q : Set.InjOn ψ Qdeg := fun y₁ hy₁ y₂ hy₂ heq => by
    rw [← hψ_inv_left y₁ hy₁, ← hψ_inv_left y₂ hy₂, heq]
  have hψ_on_UA : ∀ u : UA, ψ (u : E) = φ u := by
    intro u
    have hproj : projA (u : E) = u := by
      apply Subtype.ext
      have horth : ⟪p₀, (u : E)⟫ = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_right).mp u.2
      change (u : E) - (⟪p₀, (u : E)⟫ / ‖p₀‖ ^ 2) • p₀ = (u : E)
      rw [horth, zero_div, zero_smul, sub_zero]
    change φ (projA (u : E)) = φ u
    rw [hproj]
  let W : Finset E3 := VQ.image ψ
  have hW_card : W.card ≤ F₀.card := le_trans Finset.card_image_le hVQ_card
  have hQ_img : convexHull ℝ (W : Set E3) = ψ '' Qdeg := by
    dsimp only [W]
    rw [Finset.coe_image, hQdeg_hull, LinearMap.image_convexHull]
  have hW_span : affineSpan ℝ (W : Set E3) = ⊤ := by
    rw [← affineSpan_convexHull (W : Set E3), hQ_img]
    have hdir_top : (affineSpan ℝ (ψ '' Qdeg)).direction = ⊤ := by
      rw [direction_affineSpan, eq_top_iff]
      intro z _
      let u : UA := φ.symm z
      obtain ⟨ε, hε_pos, hε_lt⟩ := exists_pos_slack (S'.erase 0) y₀ (u : E) fun w hw =>
        hy₀_lt w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw)
      have hplus : y₀ + ε • (u : E) ∈ Qdeg := by
        refine ⟨?_, fun w hw => ?_⟩
        · have hu_p₀ : ⟪(u : E), p₀⟫ = 0 := by
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp u.2
          rw [inner_add_left, hy₀_mem.1, inner_smul_left, RCLike.conj_to_real, hu_p₀,
            mul_zero, add_zero]
        · by_cases hw0 : w = 0
          · rw [hw0, inner_zero_right]
          · exact le_of_lt (hε_lt w (Finset.mem_erase.mpr ⟨hw0, hw⟩)).1
      have hdiff : ψ (y₀ + ε • (u : E)) - ψ y₀ ∈ vectorSpan ℝ (ψ '' Qdeg) :=
        vsub_mem_vectorSpan ℝ ⟨_, hplus, rfl⟩ ⟨_, hy₀_mem, rfl⟩
      rw [map_add, add_sub_cancel_left, map_smul, hψ_on_UA, φ.apply_symm_apply] at hdiff
      have hz_mem := Submodule.smul_mem (vectorSpan ℝ (ψ '' Qdeg)) ε⁻¹ hdiff
      rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hε_pos), one_smul] at hz_mem
    exact affineSubspace_eq_top ⟨ψ y₀, subset_affineSpan ℝ _ ⟨y₀, hy₀_mem, rfl⟩⟩ hdir_top
  -- Step 5: Map each 1D exposed face e of P' at 0 injectively to a 2D exposed face of ψ '' Q°
  let E₀ : Set (Set E) :=
    {e : Set E | (IsExposed ℝ P' e ∧ e.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ e).direction = 1) ∧ (0 : E) ∈ e}
  let F3 : Set (Set E3) :=
    {G : Set E3 | IsExposed ℝ (convexHull ℝ (W : Set E3)) G ∧ G.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ G).direction = 2}
  have hex_edge_data : ∀ e ∈ E₀, ∃ (we : E) (ce : E),
      we ∈ S' ∧ we ∈ e ∧ we ≠ 0 ∧
      vectorSpan ℝ e = Submodule.span ℝ {we} ∧
      (∀ x ∈ P', ⟪ce, x⟫ ≤ 0) ∧ (∀ x ∈ P', x ∈ e ↔ ⟪ce, x⟫ = 0) ∧
      ⟪ce, p₀⟫ < 0 := by
    intro e he
    have he_hull : e = convexHull ℝ ((S' : Set E) ∩ e) :=
      exposed_eq_convexHull_inter he.1.1 he.1.2.1
    have hex_we : ∃ we ∈ S', we ∈ e ∧ we ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsub : (S' : Set E) ∩ e ⊆ {0} := fun x ⟨hxS, hxe⟩ =>
        Set.mem_singleton_iff.mpr (hall x hxS hxe)
      have he_sub : e ⊆ {0} := by
        rw [he_hull]
        exact convexHull_min hsub (convex_singleton 0)
      have hdim0 : Module.finrank ℝ (affineSpan ℝ e).direction = 0 := by
        rw [direction_affineSpan]
        have hle : vectorSpan ℝ e ≤ vectorSpan ℝ ({0} : Set E) := vectorSpan_mono ℝ he_sub
        rw [vectorSpan_singleton] at hle
        rw [le_bot_iff.mp hle, finrank_bot]
      have hdim1 := he.1.2.2
      omega
    obtain ⟨we, hweS, hwee, hwe0⟩ := hex_we
    have hvec_e : vectorSpan ℝ e = Submodule.span ℝ {we} := by
      have hmem : we ∈ vectorSpan ℝ e := by
        simpa using vsub_mem_vectorSpan ℝ hwee he.2
      have hdim1 : Module.finrank ℝ (vectorSpan ℝ e) = 1 := by
        rw [← direction_affineSpan]; exact he.1.2.2
      exact (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
        (by rw [finrank_span_singleton hwe0, hdim1])).symm
    obtain ⟨ce, hce⟩ := (isExposed_iff_inner he.1.2.1).mp he.1.1
    have h0_mem : (0 : E) ∈ {x | x ∈ P' ∧ ∀ y ∈ P', ⟪ce, y⟫ ≤ ⟪ce, x⟫} := by
      rw [← hce]; exact he.2
    have hce_le : ∀ x ∈ P', ⟪ce, x⟫ ≤ 0 := fun x hx => by
      simpa [inner_zero_right] using h0_mem.2 x hx
    have hce_iff : ∀ x ∈ P', x ∈ e ↔ ⟪ce, x⟫ = 0 := fun x hxP => by
      rw [hce]
      simp only [Set.mem_ofPred_eq, hxP, true_and]
      exact ⟨fun hmax => le_antisymm (hce_le x hxP) (by simpa [inner_zero_right] using hmax 0 h0_mem.1),
        fun h0' y hyP => (hce_le y hyP).trans_eq h0'.symm⟩
    have hce_ne0 : ce ≠ 0 := by
      intro h0'
      have heP : e = P' := by
        ext x; rw [hce]; simp [h0']
      have hSsub : (S' : Set E) ⊆ e := heP ▸ subset_convexHull ℝ (S' : Set E)
      have htop : affineSpan ℝ e = ⊤ := top_le_iff.mp (hspan ▸ affineSpan_mono ℝ hSsub)
      have hdim4 : Module.finrank ℝ (affineSpan ℝ e).direction = 4 := by
        rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
      have hdim1 := he.1.2.2
      omega
    have hce_p₀ : ⟪ce, p₀⟫ < 0 := hp₀_neg ce hce_ne0 fun w hw => hce_le w (subset_convexHull ℝ _ hw)
    exact ⟨we, ce, hweS, hwee, hwe0, hvec_e, hce_le, hce_iff, hce_p₀⟩
  let dualFace : Set E → Set E3 := fun e =>
    if he : e ∈ E₀ then
      let we := (hex_edge_data e he).choose
      ψ '' {y : E | y ∈ Qdeg ∧ ⟪y, we⟫ = 0}
    else ∅
  have hdual_mem : ∀ e ∈ E₀, dualFace e ∈ F3 := by
    intro e he
    dsimp only [dualFace]
    rw [dif_pos he]
    set we := (hex_edge_data e he).choose
    have hspec := (hex_edge_data e he).choose_spec
    obtain ⟨ce, hweS, hwee, hwe0, hvec_e, hce_le, hce_iff, hce_p₀⟩ := hspec
    let Re : Set E := {y : E | y ∈ Qdeg ∧ ⟪y, we⟫ = 0}
    let ye : E := (-⟪ce, p₀⟫)⁻¹ • ce
    have hpos : 0 < -⟪ce, p₀⟫ := neg_pos.mpr hce_p₀
    have hye_Q : ye ∈ Qdeg := by
      refine ⟨?_, fun w hw => ?_⟩
      · dsimp only [ye]
        rw [inner_smul_left, RCLike.conj_to_real, inv_neg, neg_mul,
          inv_mul_cancel₀ (ne_of_lt hce_p₀)]
      · dsimp only [ye]; rw [inner_smul_left, RCLike.conj_to_real]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hpos))
          (hce_le w (subset_convexHull ℝ _ hw))
    have hye_Re : ye ∈ Re := by
      refine ⟨hye_Q, ?_⟩
      dsimp only [ye]
      rw [inner_smul_left, RCLike.conj_to_real, (hce_iff we (subset_convexHull ℝ _ hweS)).mp hwee,
        mul_zero]
    have hne_img : (ψ '' Re).Nonempty := ⟨ψ ye, ye, hye_Re, rfl⟩
    -- Exposedness of ψ '' Re in ψ '' Q° = convexHull ℝ W
    have hexp_img : IsExposed ℝ (convexHull ℝ (W : Set E3)) (ψ '' Re) := by
      rw [hQ_img]
      intro _
      let l : StrongDual ℝ E3 :=
        (innerSL ℝ we).comp (UA.subtypeL.comp φ.symm.toContinuousLinearMap)
      refine ⟨l, ?_⟩
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      have hl_eval : ∀ y ∈ Qdeg, l (ψ y) = ⟪we, y⟫ + (1 / ‖p₀‖ ^ 2) * ⟪we, p₀⟫ := by
        intro y hy
        change ⟪we, (φ.symm (ψ y) : E)⟫ = _
        have hinv : (φ.symm (ψ y) : E) = y + (1 / ‖p₀‖ ^ 2) • p₀ := by
          have h := hψ_inv_left y hy
          dsimp only [ψInv] at h
          exact eq_add_of_sub_eq h
        rw [hinv, inner_add_right, inner_smul_right]
      constructor
      · rintro ⟨y, ⟨hyQ, hywe⟩, rfl⟩
        refine ⟨⟨y, hyQ, rfl⟩, ?_⟩
        rintro _ ⟨y', hy'Q, rfl⟩
        rw [hl_eval y' hy'Q, hl_eval y hyQ, real_inner_comm y' we, real_inner_comm y we, hywe]
        linarith [hy'Q.2 we hweS]
      · rintro ⟨⟨y, hyQ, rfl⟩, hmax⟩
        refine ⟨y, ⟨hyQ, ?_⟩, rfl⟩
        have hle : ⟪y, we⟫ ≤ 0 := hyQ.2 we hweS
        have hge := hmax (ψ ye) ⟨ye, hye_Q, rfl⟩
        rw [hl_eval ye hye_Q, hl_eval y hyQ, real_inner_comm ye we, real_inner_comm y we,
          hye_Re.2] at hge
        linarith
    -- Dimension of ψ '' Re is 2: vectorSpan ℝ Re = (span {p₀, we})ᗮ
    let Le : Submodule ℝ E := (Submodule.span ℝ ({p₀, we} : Set E))ᗮ
    have hp₀_we_ind : Module.finrank ℝ (Submodule.span ℝ ({p₀, we} : Set E)) = 2 := by
      have hwe_notin : we ∉ Submodule.span ℝ {p₀} := by
        intro hmem
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
        have h := congrArg (fun v : E => ⟪ye, v⟫) ht
        rw [inner_smul_right, hye_Q.1, hye_Re.2] at h
        have ht0 : t = 0 := by linarith
        rw [ht0, zero_smul] at ht
        exact hwe0 ht.symm
      have hsup : Submodule.span ℝ ({p₀, we} : Set E) =
          Submodule.span ℝ {p₀} ⊔ Submodule.span ℝ {we} := by
        rw [← Submodule.span_union, Set.singleton_union]
      have hinf : Submodule.span ℝ {p₀} ⊓ Submodule.span ℝ {we} = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x ⟨hx1, hx2⟩
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx2
        by_cases ht0 : t = 0
        · rw [ht0, zero_smul]
        · exfalso
          have hmem := Submodule.smul_mem (Submodule.span ℝ {p₀}) t⁻¹ hx1
          rw [smul_smul, inv_mul_cancel₀ ht0, one_smul] at hmem
          exact hwe_notin hmem
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span ℝ {p₀}) (Submodule.span ℝ {we})
      rw [hinf, finrank_bot, finrank_span_singleton hp₀_ne0, finrank_span_singleton hwe0] at hsum
      rw [hsup]; omega
    have hLe_dim : Module.finrank ℝ Le = 2 := by
      have hsum : Module.finrank ℝ (Submodule.span ℝ ({p₀, we} : Set E)) + Module.finrank ℝ Le =
          Module.finrank ℝ E :=
        Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({p₀, we} : Set E))
      rw [hp₀_we_ind, finrank_euclideanSpace_fin] at hsum
      omega
    have hvec_Re : vectorSpan ℝ Re = Le := by
      apply le_antisymm
      · rw [show vectorSpan ℝ Re = Submodule.span ℝ (Re -ᵥ Re) from rfl, Submodule.span_le]
        rintro _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩
        change y₁ - y₂ ∈ Le
        rw [Submodule.mem_orthogonal]
        intro u hu
        have hsub : Submodule.span ℝ ({p₀, we} : Set E) ≤
            LinearMap.ker (innerSL ℝ (y₁ - y₂)).toLinearMap := by
          rw [Submodule.span_le]
          rintro x (rfl | rfl)
          · change ⟪y₁ - y₂, p₀⟫ = 0
            rw [inner_sub_left, hy₁.1.1, hy₂.1.1, sub_self]
          · change ⟪y₁ - y₂, we⟫ = 0
            rw [inner_sub_left, hy₁.2, hy₂.2, sub_self]
        rw [real_inner_comm]
        exact hsub hu
      · intro z hz
        have hz_p₀ : ⟪z, p₀⟫ = 0 := by
          rw [real_inner_comm]
          exact Submodule.inner_right_of_mem_orthogonal
            (Submodule.subset_span (Set.mem_insert p₀ _)) hz
        have hz_we : ⟪z, we⟫ = 0 := by
          rw [real_inner_comm]
          exact Submodule.inner_right_of_mem_orthogonal
            (Submodule.subset_span (Set.mem_insert_of_mem p₀ (Set.mem_singleton we))) hz
        let Rout : Finset E := S'.filter fun w => w ∉ e
        have hRout_neg : ∀ w ∈ Rout, ⟪ye, w⟫ < 0 := by
          intro w hw
          have hwS : w ∈ S' := (Finset.mem_filter.mp hw).1
          have hwnot : w ∉ e := (Finset.mem_filter.mp hw).2
          have hce_lt : ⟪ce, w⟫ < 0 :=
            lt_of_le_of_ne (hce_le w (subset_convexHull ℝ _ hwS))
              (fun h0' => hwnot ((hce_iff w (subset_convexHull ℝ _ hwS)).mpr h0'))
          dsimp only [ye]
          rw [inner_smul_left, RCLike.conj_to_real]
          exact mul_neg_of_pos_of_neg (inv_pos.mpr hpos) hce_lt
        obtain ⟨ε, hε_pos, hε_lt⟩ := exists_pos_slack Rout ye z hRout_neg
        have hplus : ye + ε • z ∈ Re := by
          refine ⟨⟨?_, fun w hw => ?_⟩, ?_⟩
          · rw [inner_add_left, hye_Q.1, inner_smul_left, RCLike.conj_to_real, hz_p₀,
              mul_zero, add_zero]
          · by_cases hwe_in : w ∈ e
            · have hw_span : w ∈ Submodule.span ℝ {we} := by
                rw [← hvec_e]; simpa using vsub_mem_vectorSpan ℝ hwe_in he.2
              obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw_span
              rw [inner_add_left, inner_smul_right, hye_Re.2, mul_zero, zero_add,
                inner_smul_left, RCLike.conj_to_real, inner_smul_right, hz_we, mul_zero, mul_zero]
            · exact le_of_lt (hε_lt w (Finset.mem_filter.mpr ⟨hw, hwe_in⟩)).1
          · rw [inner_add_left, hye_Re.2, inner_smul_left, RCLike.conj_to_real, hz_we,
              mul_zero, add_zero]
        have hdiff : (ye + ε • z) - ye ∈ vectorSpan ℝ Re := vsub_mem_vectorSpan ℝ hplus hye_Re
        rw [add_sub_cancel_left] at hdiff
        have hz_in := Submodule.smul_mem (vectorSpan ℝ Re) ε⁻¹ hdiff
        rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hε_pos), one_smul] at hz_in
    have hdim_img : Module.finrank ℝ (affineSpan ℝ (ψ '' Re)).direction = 2 := by
      rw [direction_affineSpan]
      have hmap : vectorSpan ℝ (ψ '' Re) = Submodule.map ψ (vectorSpan ℝ Re) := by
        rw [show vectorSpan ℝ (ψ '' Re) = Submodule.span ℝ ((ψ '' Re) -ᵥ (ψ '' Re)) from rfl,
          show vectorSpan ℝ Re = Submodule.span ℝ (Re -ᵥ Re) from rfl, Submodule.map_span]
        congr 1
        ext z
        simp only [Set.mem_vsub, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, map_sub ψ x y⟩
        · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
          exact ⟨ψ x, ⟨x, hx, rfl⟩, ψ y, ⟨y, hy, rfl⟩, (map_sub ψ x y).symm⟩
      rw [hmap, hvec_Re]
      have hLe_sub_UA : Le ≤ UA := Submodule.orthogonal_le
        (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert p₀ _)))
      have hinj_Le : Set.InjOn ψ (Le : Set E) := fun x hx y hy hxy => by
        have hx' : x ∈ UA := hLe_sub_UA hx
        have hy' : y ∈ UA := hLe_sub_UA hy
        have h1 : φ ⟨x, hx'⟩ = φ ⟨y, hy'⟩ := by
          rw [← hψ_on_UA ⟨x, hx'⟩, ← hψ_on_UA ⟨y, hy'⟩]; exact hxy
        exact congrArg Subtype.val (φ.injective h1)
      have hker : LinearMap.ker (ψ.domRestrict Le) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro ⟨x, hx⟩ h0'
        apply Subtype.ext
        exact hinj_Le hx (Submodule.zero_mem Le) (by simpa using h0')
      have hrange : LinearMap.range (ψ.domRestrict Le) = Submodule.map ψ Le := by
        ext z; simp [Submodule.mem_map]
      rw [← hrange, ← hLe_dim]
      exact LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)
    exact ⟨hexp_img, hne_img, hdim_img⟩
  -- Injectivity of dualFace on E₀
  have hdual_inj : Set.InjOn dualFace E₀ := by
    intro e₁ he₁ e₂ he₂ heq
    dsimp only [dualFace] at heq
    rw [dif_pos he₁, dif_pos he₂] at heq
    set w₁ := (hex_edge_data e₁ he₁).choose
    set w₂ := (hex_edge_data e₂ he₂).choose
    obtain ⟨c₁, hw₁S, hw₁e, _, hvec₁, hc₁_le, hc₁_iff, hc₁_p₀⟩ := (hex_edge_data e₁ he₁).choose_spec
    obtain ⟨c₂, hw₂S, hw₂e, _, hvec₂, hc₂_le, hc₂_iff, hc₂_p₀⟩ := (hex_edge_data e₂ he₂).choose_spec
    let R₁ : Set E := {y : E | y ∈ Qdeg ∧ ⟪y, w₁⟫ = 0}
    let R₂ : Set E := {y : E | y ∈ Qdeg ∧ ⟪y, w₂⟫ = 0}
    have hR_eq : R₁ = R₂ := by
      ext y
      constructor
      · intro hy
        have hmem : ψ y ∈ ψ '' R₂ := heq ▸ ⟨y, hy, rfl⟩
        obtain ⟨y', hy', hψeq⟩ := hmem
        have : y' = y := hψ_inj_Q hy'.1 hy.1 hψeq
        exact this ▸ hy'
      · intro hy
        have hmem : ψ y ∈ ψ '' R₁ := heq.symm ▸ ⟨y, hy, rfl⟩
        obtain ⟨y', hy', hψeq⟩ := hmem
        have : y' = y := hψ_inj_Q hy'.1 hy.1 hψeq
        exact this ▸ hy'
    have hsub_dir : ∀ (eA eB : Set E) (heA : eA ∈ E₀) (heB : eB ∈ E₀)
        (wA wB cA : E), wA ∈ S' → wA ∈ eA → wB ∈ S' → wB ∈ eB →
        vectorSpan ℝ eB = Submodule.span ℝ {wB} →
        (∀ x ∈ P', ⟪cA, x⟫ ≤ 0) → (∀ x ∈ P', x ∈ eA ↔ ⟪cA, x⟫ = 0) → ⟪cA, p₀⟫ < 0 →
        {y : E | y ∈ Qdeg ∧ ⟪y, wA⟫ = 0} = {y : E | y ∈ Qdeg ∧ ⟪y, wB⟫ = 0} → eB ⊆ eA := by
      intro eA eB _ heB wA wB cA hwAS hwAe hwBS _ hvecB hcA_le hcA_iff hcA_p₀ hReq
      have hposA : 0 < -⟪cA, p₀⟫ := neg_pos.mpr hcA_p₀
      let yA : E := (-⟪cA, p₀⟫)⁻¹ • cA
      have hyA_in : yA ∈ {y : E | y ∈ Qdeg ∧ ⟪y, wA⟫ = 0} := by
        refine ⟨⟨?_, fun w hw => ?_⟩, ?_⟩
        · dsimp only [yA]
          rw [inner_smul_left, RCLike.conj_to_real, inv_neg, neg_mul,
            inv_mul_cancel₀ (ne_of_lt hcA_p₀)]
        · dsimp only [yA]; rw [inner_smul_left, RCLike.conj_to_real]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hposA))
            (hcA_le w (subset_convexHull ℝ _ hw))
        · dsimp only [yA]
          rw [inner_smul_left, RCLike.conj_to_real, (hcA_iff wA (subset_convexHull ℝ _ hwAS)).mp hwAe,
            mul_zero]
      have hyA_B : ⟪yA, wB⟫ = 0 := (hReq ▸ hyA_in).2
      have hcA_wB : ⟪cA, wB⟫ = 0 := by
        dsimp only [yA] at hyA_B
        rw [inner_smul_left, RCLike.conj_to_real] at hyA_B
        exact (mul_eq_zero.mp hyA_B).resolve_left (inv_ne_zero (ne_of_gt hposA))
      intro x hxB
      have hx_span : x ∈ Submodule.span ℝ {wB} := by
        rw [← hvecB]; simpa using vsub_mem_vectorSpan ℝ hxB heB.2
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx_span
      have hxP : t • wB ∈ P' := heB.1.1.subset hxB
      refine (hcA_iff (t • wB) hxP).mpr ?_
      rw [inner_smul_right, hcA_wB, mul_zero]
    exact Set.Subset.antisymm
      (hsub_dir e₂ e₁ he₂ he₁ w₂ w₁ c₂ hw₂S hw₂e hw₁S hw₁e hvec₁ hc₂_le hc₂_iff hc₂_p₀ hR_eq.symm)
      (hsub_dir e₁ e₂ he₁ he₂ w₁ w₂ c₁ hw₁S hw₁e hw₂S hw₂e hvec₂ hc₁_le hc₁_iff hc₁_p₀ hR_eq)
  -- Step 6: Apply the 3D facet-vertex bound to W
  have hF3_fin : F3.Finite := facesOfDim_finite W 2
  have h3D := three_dim_facets_le_two_mul_card W hW_span
  calc E₀.ncard = (dualFace '' E₀).ncard := (Set.InjOn.ncard_image hdual_inj).symm
    _ ≤ F3.ncard := Set.ncard_le_ncard (fun _ ⟨e, he, h⟩ => h ▸ hdual_mem e he) hF3_fin
    _ ≤ 2 * W.card := h3D
    _ ≤ 2 * F₀.card := Nat.mul_le_mul_left 2 hW_card

end Fat4PolytopeH1

theorem OMA.solution : OMA.R_opg_fat_4_polytopes_R1_H2_R1_H1_R1.H1 := by
  classical
  intro S
  dsimp only
  intro hspan hmin _ _ _ F hF v hvS
  let P : Set E := convexHull ℝ (S : Set E)
  let tr : E ≃ᵃ[ℝ] E := AffineEquiv.constVAdd ℝ E (-v)
  have htr_apply : ∀ x : E, tr x = -v + x := fun _ => rfl
  let S' : Finset E := S.image tr
  let P' : Set E := convexHull ℝ (S' : Set E)
  have hP'_eq : P' = tr '' P := by
    dsimp only [P', P, S']
    rw [Finset.coe_image]
    exact (AffineMap.image_convexHull tr.toAffineMap (S : Set E)).symm
  have htr_symm_img : ∀ B : Set E, tr '' (tr.symm '' B) = B := fun B => by
    ext y
    exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [tr.apply_symm_apply],
      fun hy => ⟨tr.symm y, ⟨y, hy, rfl⟩, tr.apply_symm_apply y⟩⟩
  have htr_exposed : ∀ A : Set E, IsExposed ℝ P A ↔ IsExposed ℝ P' (tr '' A) := by
    intro A
    rw [hP'_eq]
    constructor
    · intro hA hne
      obtain ⟨_, ⟨x₀, hx₀, rfl⟩⟩ := hne
      obtain ⟨l, hl⟩ := hA ⟨x₀, hx₀⟩
      refine ⟨l, ?_⟩
      ext y
      constructor
      · rintro ⟨x, hxA, rfl⟩
        have hx' : x ∈ {z | z ∈ P ∧ ∀ w ∈ P, l w ≤ l z} := by rwa [← hl]
        refine ⟨⟨x, hx'.1, rfl⟩, ?_⟩
        rintro _ ⟨w, hwP, rfl⟩
        rw [htr_apply, htr_apply, map_add, map_add]
        linarith [hx'.2 w hwP]
      · rintro ⟨⟨x, hxP, rfl⟩, hmax⟩
        refine ⟨x, ?_, rfl⟩
        rw [hl]
        refine ⟨hxP, fun w hwP => ?_⟩
        have h := hmax (tr w) ⟨w, hwP, rfl⟩
        rw [htr_apply, htr_apply, map_add, map_add] at h
        linarith
    · intro hA hne
      obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨l, hl⟩ := hA ⟨tr x₀, x₀, hx₀, rfl⟩
      refine ⟨l, ?_⟩
      ext x
      constructor
      · intro hxA
        have htx : tr x ∈ {z | z ∈ tr '' P ∧ ∀ w ∈ tr '' P, l w ≤ l z} := by
          rw [← hl]; exact ⟨x, hxA, rfl⟩
        obtain ⟨x', hx'P, hx'eq⟩ := htx.1
        have hxP : x ∈ P := (tr.injective hx'eq) ▸ hx'P
        refine ⟨hxP, fun w hwP => ?_⟩
        have h := htx.2 (tr w) ⟨w, hwP, rfl⟩
        rw [htr_apply, htr_apply, map_add, map_add] at h
        linarith
      · rintro ⟨hxP, hmax⟩
        have htx : tr x ∈ tr '' A := by
          rw [hl]
          refine ⟨⟨x, hxP, rfl⟩, ?_⟩
          rintro _ ⟨w, hwP, rfl⟩
          rw [htr_apply, htr_apply, map_add, map_add]
          linarith [hmax w hwP]
        obtain ⟨x', hx'A, hx'eq⟩ := htx
        exact (tr.injective hx'eq) ▸ hx'A
  have htr_dir : ∀ A : Set E, (affineSpan ℝ (tr '' A)).direction = (affineSpan ℝ A).direction := by
    intro A
    rw [direction_affineSpan, direction_affineSpan]
    change Submodule.span ℝ ((tr '' A) -ᵥ (tr '' A)) = Submodule.span ℝ (A -ᵥ A)
    congr 1
    ext z
    simp only [Set.mem_vsub, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x, hx, y, hy, by simp [htr_apply, vsub_eq_sub]⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨tr x, ⟨x, hx, rfl⟩, tr y, ⟨y, hy, rfl⟩, by simp [htr_apply, vsub_eq_sub]⟩
  have hspan' : affineSpan ℝ (S' : Set E) = ⊤ := by
    have hdir : (affineSpan ℝ (S' : Set E)).direction = ⊤ := by
      dsimp only [S']
      rw [Finset.coe_image, htr_dir, hspan, AffineSubspace.direction_top]
    exact Fat4PolytopeH1.affineSubspace_eq_top
      ⟨tr v, subset_affineSpan ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem tr hvS))⟩ hdir
  have h0_S' : (0 : E) ∈ S' := by
    have htv : tr v = 0 := by simp [htr_apply]
    rw [← htv]
    exact Finset.mem_image_of_mem tr hvS
  have h0_exp : IsExposed ℝ P' {0} := by
    have htv : tr '' ({v} : Set E) = {0} := by
      ext x; simp [htr_apply]
    rw [← htv]
    exact (htr_exposed {v}).mp ((hmin v).mpr hvS)
  let F₀ : Finset (Set E) := (F.filter fun H => v ∈ H).image (fun H => tr '' H)
  have hF₀ : ∀ H', H' ∈ F₀ ↔ IsExposed ℝ P' H' ∧ H'.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ H').direction = 3 ∧ (0 : E) ∈ H' := by
    intro H'
    constructor
    · intro hH'
      obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hH'
      obtain ⟨hHF, hvH⟩ := Finset.mem_filter.mp hH
      obtain ⟨hexp, hne, hdim⟩ := (hF H).mp hHF
      refine ⟨(htr_exposed H).mp hexp, hne.image tr, ?_, ?_⟩
      · rw [htr_dir]; exact hdim
      · exact ⟨v, hvH, by simp [htr_apply]⟩
    · rintro ⟨hexp', hne', hdim', h0H'⟩
      let H : Set E := tr.symm '' H'
      have hH'_eq : tr '' H = H' := htr_symm_img H'
      have hHF : H ∈ F := (hF H).mpr
        ⟨(htr_exposed H).mpr (hH'_eq.symm ▸ hexp'), hne'.image tr.symm,
          by rw [← htr_dir H, hH'_eq]; exact hdim'⟩
      have hvH : v ∈ H := by
        refine ⟨0, h0H', ?_⟩
        apply tr.injective
        rw [tr.apply_symm_apply]
        simp [htr_apply]
      exact Finset.mem_image.mpr ⟨H, Finset.mem_filter.mpr ⟨hHF, hvH⟩, hH'_eq⟩
  have hF₀_card : F₀.card = (F.filter fun H => v ∈ H).card := by
    refine Finset.card_image_of_injective _ ?_
    intro H₁ H₂ heq
    exact Set.image_injective.mpr tr.injective heq
  let E_v : Set (Set E) :=
    {e : Set E | (IsExposed ℝ P e ∧ e.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ e).direction = 1) ∧ v ∈ e}
  let E_0 : Set (Set E) :=
    {e' : Set E | (IsExposed ℝ P' e' ∧ e'.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ e').direction = 1) ∧ (0 : E) ∈ e'}
  have hE_img : (fun e : Set E => tr '' e) '' E_v = E_0 := by
    ext e'
    constructor
    · rintro ⟨e, ⟨⟨hexp, hne, hdim⟩, hve⟩, rfl⟩
      exact ⟨⟨(htr_exposed e).mp hexp, hne.image tr, by rw [htr_dir]; exact hdim⟩,
        ⟨v, hve, by simp [htr_apply]⟩⟩
    · rintro ⟨⟨hexp', hne', hdim'⟩, h0e'⟩
      refine ⟨tr.symm '' e', ⟨⟨(htr_exposed _).mpr ?_, hne'.image tr.symm, ?_⟩, ?_⟩,
        htr_symm_img e'⟩
      · rwa [htr_symm_img e']
      · rw [← htr_dir, htr_symm_img e']; exact hdim'
      · refine ⟨0, h0e', ?_⟩
        apply tr.injective
        rw [tr.apply_symm_apply]
        simp [htr_apply]
  have hE_card : E_v.ncard = E_0.ncard := by
    rw [← hE_img]
    exact (Set.ncard_image_of_injective E_v (Set.image_injective.mpr tr.injective)).symm
  change E_v.ncard ≤ 2 * (F.filter fun H => v ∈ H).card
  rw [hE_card, ← hF₀_card]
  exact Fat4PolytopeH1.origin_edges_le_two_mul_facets S' hspan' h0_S' h0_exp F₀ hF₀
