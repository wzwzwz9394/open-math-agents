import OMAReductions.R_arxiv_1907_05379_R1
import Mathlib

namespace Arxiv190705379H3

open OMA.S_arxiv_1907_05379 MeasureTheory Filter Finset Topology
open scoped ENNReal BigOperators

/-! ### Section 1: Basic properties of `IsConvexChain` and `longestChain` -/

lemma longestChain_le_card (p r : ℝ × ℝ) {n : ℕ} (x : Fin n → ℝ × ℝ) :
    longestChain p r x ≤ n := by
  classical
  unfold longestChain
  rw [Finset.sup_le_iff]
  intro m hm
  rcases Finset.mem_image.mp hm with ⟨Y, hY, rfl⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hY
  calc Y.card ≤ (Finset.univ.image x).card := Finset.card_le_card hY.1
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = n := by simp

lemma isConvexChain_mono {p r : ℝ × ℝ} {Y Y' : Finset (ℝ × ℝ)}
    (hY : IsConvexChain p r Y) (hsub : Y' ⊆ Y) : IsConvexChain p r Y' := by
  rcases hY with ⟨hpr, hp, hr, hext⟩
  refine ⟨hpr, fun h => hp (hsub h), fun h => hr (hsub h), ?_⟩
  intro z hz hmem
  have hSsub : (insert p (insert r (Y' : Set (ℝ × ℝ)))) ⊆ (insert p (insert r (Y : Set (ℝ × ℝ)))) := by
    intro w hw
    rcases hw with rfl | rfl | hw
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Finset.mem_coe.mpr (hsub (Finset.mem_coe.mp hw))))
  have hdiff : ((insert p (insert r (Y' : Set (ℝ × ℝ)))) \ {z}) ⊆
      ((insert p (insert r (Y : Set (ℝ × ℝ)))) \ {z}) :=
    Set.sdiff_subset_sdiff_left hSsub
  exact hext z (hSsub hz) (convexHull_mono hdiff hmem)

lemma isConvexChain_empty {p r : ℝ × ℝ} (hpr : p ≠ r) : IsConvexChain p r ∅ := by
  refine ⟨hpr, by simp, by simp, ?_⟩
  intro z hz hmem
  simp only [Finset.coe_empty] at hz hmem
  rcases hz with rfl | hz
  · have h1 : (insert z (insert r (∅ : Set (ℝ × ℝ)))) \ {z} = {r} := by
      ext w; simp; rintro rfl; exact hpr.symm
    rw [h1, convexHull_singleton] at hmem
    exact hpr hmem
  · have hzr : z = r := by simpa using hz
    subst hzr
    have h2 : (insert p (insert z (∅ : Set (ℝ × ℝ)))) \ {z} = {p} := by
      ext w; simp [hpr]
    rw [h2, convexHull_singleton] at hmem
    exact hpr hmem.symm

lemma card_le_longestChain {p r : ℝ × ℝ} {n : ℕ} {x : Fin n → ℝ × ℝ} {Y : Finset (ℝ × ℝ)}
    (hsub : Y ⊆ Finset.univ.image x) (hY : IsConvexChain p r Y) :
    Y.card ≤ longestChain p r x := by
  classical
  unfold longestChain
  have hmem : Y.card ∈ ((Finset.univ.image x).powerset.filter fun Y => IsConvexChain p r Y).image
      Finset.card :=
    Finset.mem_image.mpr ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hY⟩, rfl⟩
  exact Finset.le_sup (f := id) hmem

lemma longestChain_mono_image {p r : ℝ × ℝ} {n m : ℕ} {x : Fin n → ℝ × ℝ} {y : Fin m → ℝ × ℝ}
    (hsub : Finset.univ.image x ⊆ Finset.univ.image y) :
    longestChain p r x ≤ longestChain p r y := by
  classical
  unfold longestChain
  rw [Finset.sup_le_iff]
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨Y, hY, rfl⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hY
  exact card_le_longestChain (hY.1.trans hsub) hY.2

lemma longestChain_eq_of_image_eq {p r : ℝ × ℝ} {n m : ℕ} {x : Fin n → ℝ × ℝ} {y : Fin m → ℝ × ℝ}
    (heq : Finset.univ.image x = Finset.univ.image y) :
    longestChain p r x = longestChain p r y :=
  le_antisymm (longestChain_mono_image heq.subset) (longestChain_mono_image heq.symm.subset)

lemma exists_chain_card_eq_longestChain {p r : ℝ × ℝ} (hpr : p ≠ r)
    {n : ℕ} (x : Fin n → ℝ × ℝ) :
    ∃ Y : Finset (ℝ × ℝ), Y ⊆ Finset.univ.image x ∧ IsConvexChain p r Y ∧
      Y.card = longestChain p r x := by
  classical
  let F := (Finset.univ.image x).powerset.filter fun Y => IsConvexChain p r Y
  have hFne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨by simp, isConvexChain_empty hpr⟩⟩
  obtain ⟨Y, hYF, hYmax⟩ := Finset.exists_max_image F Finset.card hFne
  have hYsub : Y ⊆ Finset.univ.image x := Finset.mem_powerset.mp (Finset.mem_filter.mp hYF).1
  have hYch : IsConvexChain p r Y := (Finset.mem_filter.mp hYF).2
  refine ⟨Y, hYsub, hYch, ?_⟩
  apply le_antisymm (card_le_longestChain hYsub hYch)
  unfold longestChain
  rw [Finset.sup_le_iff]
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨Z, hZF, rfl⟩
  exact hYmax Z hZF

lemma longestChain_zero (p r : ℝ × ℝ) (x : Fin 0 → ℝ × ℝ) : longestChain p r x = 0 :=
  Nat.eq_zero_of_le_zero (longestChain_le_card p r x)

lemma isConvexChain_image_affineEquiv (Φ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (p r : ℝ × ℝ)
    (Y : Finset (ℝ × ℝ)) :
    IsConvexChain (Φ p) (Φ r) (Y.image Φ) ↔ IsConvexChain p r Y := by
  have hinj : Function.Injective Φ := Φ.injective
  have hS : (insert (Φ p) (insert (Φ r) ((Y.image Φ : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)))) =
      Φ '' (insert p (insert r (Y : Set (ℝ × ℝ)))) := by
    simp [Finset.coe_image, Set.image_insert_eq]
  constructor
  · rintro ⟨hpr, hp, hr, hext⟩
    refine ⟨fun h => hpr (congrArg Φ h), fun h => hp (Finset.mem_image_of_mem Φ h),
      fun h => hr (Finset.mem_image_of_mem Φ h), ?_⟩
    intro z hz hmem
    have hz' : Φ z ∈ Φ '' (insert p (insert r (Y : Set (ℝ × ℝ)))) := ⟨z, hz, rfl⟩
    rw [← hS] at hz'
    apply hext (Φ z) hz'
    rw [hS, ← Set.image_singleton, ← Set.image_sdiff hinj]
    change Φ z ∈ convexHull ℝ (⇑Φ.toAffineMap '' _)
    rw [← AffineMap.image_convexHull Φ.toAffineMap]
    exact ⟨z, hmem, rfl⟩
  · rintro ⟨hpr, hp, hr, hext⟩
    refine ⟨fun h => hpr (hinj h),
      fun h => by rcases Finset.mem_image.mp h with ⟨w, hw, hEq⟩; exact hp (hinj hEq ▸ hw),
      fun h => by rcases Finset.mem_image.mp h with ⟨w, hw, hEq⟩; exact hr (hinj hEq ▸ hw), ?_⟩
    intro w hw hmem
    rw [hS] at hw hmem
    rcases hw with ⟨z, hz, rfl⟩
    rw [← Set.image_singleton, ← Set.image_sdiff hinj] at hmem
    change Φ z ∈ convexHull ℝ (⇑Φ.toAffineMap '' _) at hmem
    rw [← AffineMap.image_convexHull Φ.toAffineMap] at hmem
    rcases hmem with ⟨z', hz', hEq⟩
    exact hext z hz (hinj hEq ▸ hz')

lemma longestChain_comp_affineEquiv (Φ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (p r : ℝ × ℝ)
    {n : ℕ} (x : Fin n → ℝ × ℝ) :
    longestChain (Φ p) (Φ r) (Φ ∘ x) = longestChain p r x := by
  classical
  have hinj : Function.Injective Φ := Φ.injective
  apply le_antisymm
  · unfold longestChain
    rw [Finset.sup_le_iff]
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨Z, hZ, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hZ
    have hZsub : Z ⊆ (Finset.univ.image x).image Φ := by
      simpa [Finset.image_image] using hZ.1
    let Y := Z.image Φ.symm
    have hYeq : Y.image Φ = Z := by
      ext w
      simp only [Y, Finset.mem_image]
      constructor
      · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩
        simpa using hv
      · intro hw
        exact ⟨Φ.symm w, ⟨w, hw, rfl⟩, by simp⟩
    have hYsub : Y ⊆ Finset.univ.image x := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp (hZsub hw) with ⟨v, hv, hEq⟩
      simpa [← hEq] using hv
    have hYch : IsConvexChain p r Y := by
      rw [← isConvexChain_image_affineEquiv Φ, hYeq]
      exact hZ.2
    have hcard : Z.card = Y.card := by
      rw [← hYeq, Finset.card_image_of_injective _ hinj]
    rw [hcard]
    exact card_le_longestChain hYsub hYch
  · unfold longestChain
    rw [Finset.sup_le_iff]
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨Y, hY, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hY
    have hsub : Y.image Φ ⊆ Finset.univ.image (Φ ∘ x) := by
      rw [← Finset.image_image]
      exact Finset.image_subset_image hY.1
    have hch : IsConvexChain (Φ p) (Φ r) (Y.image Φ) :=
      (isConvexChain_image_affineEquiv Φ p r Y).mpr hY.2
    have hcard : (Y.image Φ).card = Y.card := Finset.card_image_of_injective _ hinj
    rw [← hcard]
    exact card_le_longestChain hsub hch

/-! ### Section 2: Measurability and integrability of `longestChain` -/

lemma mem_convexHull_range_iff_stdSimplex {β : Type*} [Fintype β] (f : β → ℝ × ℝ) (v : ℝ × ℝ) :
    v ∈ convexHull ℝ (Set.range f) ↔ ∃ w : stdSimplex ℝ β, ∑ b : β, w.1 b • f b = v := by
  classical
  constructor
  · intro hv
    have hrange : Set.range f = ((Finset.univ.image f : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
      ext z; simp
    rw [hrange, Finset.convexHull_eq] at hv
    rcases hv with ⟨w₀, hw₀_nonneg, hw₀_sum, hw₀_eq⟩
    let s : Finset (ℝ × ℝ) := Finset.univ.image f
    let c (y : ℝ × ℝ) : ℕ := (Finset.univ.filter (fun b : β => f b = y)).card
    let w : β → ℝ := fun b => w₀ (f b) / (c (f b) : ℝ)
    have hc_pos : ∀ b : β, (0 : ℝ) < (c (f b) : ℝ) := by
      intro b
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨b, by simp⟩)
    have hw_nonneg : ∀ b : β, 0 ≤ w b := fun b =>
      div_nonneg (hw₀_nonneg (f b) (Finset.mem_image_of_mem f (Finset.mem_univ b))) (hc_pos b).le
    have hfiber : ∀ g : ℝ × ℝ → ℝ × ℝ,
        ∑ b : β, w b • g (f b) = ∑ y ∈ s, w₀ y • g y := by
      intro g
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := s)
        (fun b _ => Finset.mem_image_of_mem f (Finset.mem_univ b))]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hcard_ne : (c y : ℝ) ≠ 0 := by
        rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
        exact (hc_pos b).ne'
      calc ∑ b ∈ Finset.univ.filter (fun b => f b = y), w b • g (f b)
          = ∑ _b ∈ Finset.univ.filter (fun b => f b = y), (w₀ y / (c y : ℝ)) • g y := by
              refine Finset.sum_congr rfl fun b hb => ?_
              have hfb : f b = y := (Finset.mem_filter.mp hb).2
              simp [w, hfb]
        _ = (c y : ℝ) • ((w₀ y / (c y : ℝ)) • g y) := by
              rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
        _ = w₀ y • g y := by
              rw [smul_smul, mul_div_cancel₀ _ hcard_ne]
    have hw_sum : ∑ b : β, w b = 1 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := s)
        (fun b _ => Finset.mem_image_of_mem f (Finset.mem_univ b))]
      calc ∑ y ∈ s, ∑ b ∈ Finset.univ.filter (fun b => f b = y), w b
          = ∑ y ∈ s, w₀ y := by
              refine Finset.sum_congr rfl fun y hy => ?_
              have hcard_ne : (c y : ℝ) ≠ 0 := by
                rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
                exact (hc_pos b).ne'
              calc ∑ b ∈ Finset.univ.filter (fun b => f b = y), w b
                  = ∑ _b ∈ Finset.univ.filter (fun b => f b = y), (w₀ y / (c y : ℝ)) := by
                      refine Finset.sum_congr rfl fun b hb => ?_
                      have hfb : f b = y := (Finset.mem_filter.mp hb).2
                      simp [w, hfb]
                _ = (c y : ℝ) * (w₀ y / (c y : ℝ)) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                _ = w₀ y := mul_div_cancel₀ _ hcard_ne
        _ = 1 := hw₀_sum
    refine ⟨⟨w, hw_nonneg, hw_sum⟩, ?_⟩
    calc ∑ b : β, w b • f b = ∑ y ∈ s, w₀ y • id y := hfiber id
      _ = s.centerMass w₀ id := by
            rw [Finset.centerMass_eq_of_sum_1 _ _ hw₀_sum]
      _ = v := hw₀_eq
  · rintro ⟨w, rfl⟩
    have hcm : Finset.univ.centerMass w.1 f ∈ convexHull ℝ (Set.range f) := by
      refine Finset.centerMass_mem_convexHull _ (fun b _ => w.2.1 b) ?_ (fun b _ => ⟨b, rfl⟩)
      linarith [w.2.2]
    rwa [Finset.centerMass_eq_of_sum_1 _ _ w.2.2] at hcm

lemma isClosed_mem_convexHull_range {X β : Type*} [TopologicalSpace X] [Fintype β]
    (g : X → β → ℝ × ℝ) (h : X → ℝ × ℝ)
    (hg : ∀ b : β, Continuous (fun x => g x b)) (hh : Continuous h) :
    IsClosed {x : X | h x ∈ convexHull ℝ (Set.range (g x))} := by
  have : CompactSpace (stdSimplex ℝ β) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ β)
  let F : X × stdSimplex ℝ β → ℝ × ℝ := fun p => (∑ b : β, p.2.1 b • g p.1 b) - h p.1
  have hF : Continuous F := by
    refine Continuous.sub ?_ (hh.comp continuous_fst)
    refine continuous_finsetSum Finset.univ fun b _ => ?_
    exact ((continuous_apply b).comp (continuous_subtype_val.comp continuous_snd)).smul
      ((hg b).comp continuous_fst)
  have hclosed : IsClosed (F ⁻¹' {(0 : ℝ × ℝ)}) := isClosed_singleton.preimage hF
  have himg : IsClosed (Prod.fst '' (F ⁻¹' {(0 : ℝ × ℝ)})) :=
    isClosedMap_fst_of_compactSpace _ hclosed
  convert himg using 1
  ext x
  simp only [Set.mem_ofPred_eq, mem_convexHull_range_iff_stdSimplex, Set.mem_image,
    Set.mem_preimage, Set.mem_singleton_iff, Prod.exists, exists_and_right, exists_eq_right,
    F, sub_eq_zero]

lemma isOpen_injOn_and_isConvexChain (p r : ℝ × ℝ) {n : ℕ} (I : Finset (Fin n)) :
    IsOpen {x : Fin n → ℝ × ℝ | Set.InjOn x (I : Set (Fin n)) ∧ IsConvexChain p r (I.image x)} := by
  classical
  by_cases hpr : p = r
  · have : {x : Fin n → ℝ × ℝ | Set.InjOn x (I : Set (Fin n)) ∧ IsConvexChain p r (I.image x)} = ∅ := by
      ext x; simp [IsConvexChain, hpr]
    rw [this]; exact isOpen_empty
  let α := Sum (Fin 2) {i : Fin n // i ∈ I}
  let g : (Fin n → ℝ × ℝ) → α → ℝ × ℝ := fun x a =>
    match a with
    | Sum.inl 0 => p
    | Sum.inl 1 => r
    | Sum.inr i => x i.1
  have hg_cont : ∀ a : α, Continuous (fun x => g x a) := by
    intro a
    rcases a with k | i
    · fin_cases k
      · exact continuous_const
      · exact continuous_const
    · exact continuous_apply i.1
  let U_p : Set (Fin n → ℝ × ℝ) := ⋂ i ∈ I, {x | x i ≠ p}
  let U_r : Set (Fin n → ℝ × ℝ) := ⋂ i ∈ I, {x | x i ≠ r}
  let U_inj : Set (Fin n → ℝ × ℝ) := ⋂ i ∈ I, ⋂ j ∈ I.erase i, {x | x i ≠ x j}
  let U_ext : Set (Fin n → ℝ × ℝ) :=
    ⋂ a : α, {x | g x a ∈ convexHull ℝ (Set.range fun b : {b : α // b ≠ a} => g x b)}ᶜ
  have hUp : IsOpen U_p := isOpen_biInter_finset fun i _ =>
    isClosed_singleton.isOpen_compl.preimage (continuous_apply i)
  have hUr : IsOpen U_r := isOpen_biInter_finset fun i _ =>
    isClosed_singleton.isOpen_compl.preimage (continuous_apply i)
  have hUinj : IsOpen U_inj := isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun j _ =>
    isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  have hUext : IsOpen U_ext := isOpen_iInter_of_finite fun a =>
    (isClosed_mem_convexHull_range (fun x (b : {b : α // b ≠ a}) => g x b.1)
      (fun x => g x a) (fun b => hg_cont b.1) (hg_cont a)).isOpen_compl
  have heq : {x : Fin n → ℝ × ℝ | Set.InjOn x (I : Set (Fin n)) ∧ IsConvexChain p r (I.image x)} =
      U_p ∩ U_r ∩ U_inj ∩ U_ext := by
    ext x
    have hrange : Set.range (g x) = insert p (insert r ((I.image x : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) := by
      ext z
      simp only [Set.mem_range, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨a, rfl⟩
        rcases a with k | ⟨i, hi⟩
        · fin_cases k
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
      · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
        · exact ⟨Sum.inl 0, rfl⟩
        · exact ⟨Sum.inl 1, rfl⟩
        · exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩
    have hbase : (Set.InjOn x (I : Set (Fin n)) ∧ p ∉ I.image x ∧ r ∉ I.image x) ↔
        x ∈ U_p ∩ U_r ∩ U_inj := by
      simp only [U_p, U_r, U_inj, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Finset.mem_erase, Finset.mem_image, not_exists, not_and]
      constructor
      · rintro ⟨hinj, hp, hr⟩
        refine ⟨⟨fun i hi => hp i hi, fun i hi => hr i hi⟩, fun i hi j ⟨hji, hj⟩ hEq => hji (hinj hj hi hEq.symm)⟩
      · rintro ⟨⟨hp, hr⟩, hinj⟩
        refine ⟨fun i hi j hj hEq => ?_, fun i hi => hp i hi, fun i hi => hr i hi⟩
        by_contra hne
        exact hinj i hi j ⟨Ne.symm hne, hj⟩ hEq
    have hginj : x ∈ U_p ∩ U_r ∩ U_inj → Function.Injective (g x) := by
      intro hx a₁ a₂ hEq
      obtain ⟨hinj, hp, hr⟩ := hbase.mpr hx
      rcases a₁ with k₁ | ⟨i₁, hi₁⟩ <;> rcases a₂ with k₂ | ⟨i₂, hi₂⟩
      · fin_cases k₁ <;> fin_cases k₂
        · rfl
        · exact absurd hEq hpr
        · exact absurd hEq.symm hpr
        · rfl
      · fin_cases k₁
        · exact absurd (Finset.mem_image.mpr ⟨i₂, hi₂, hEq.symm⟩) hp
        · exact absurd (Finset.mem_image.mpr ⟨i₂, hi₂, hEq.symm⟩) hr
      · fin_cases k₂
        · exact absurd (Finset.mem_image.mpr ⟨i₁, hi₁, hEq⟩) hp
        · exact absurd (Finset.mem_image.mpr ⟨i₁, hi₁, hEq⟩) hr
      · congr 1; exact Subtype.ext (hinj hi₁ hi₂ hEq)
    constructor
    · rintro ⟨hinj, ⟨_, hp, hr, hext⟩⟩
      have hxbase : x ∈ U_p ∩ U_r ∩ U_inj := hbase.mp ⟨hinj, hp, hr⟩
      refine ⟨hxbase, ?_⟩
      simp only [U_ext, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
      intro a hmem
      have hdiff : Set.range (fun b : {b : α // b ≠ a} => g x b.1) =
          insert p (insert r ((I.image x : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) \ {g x a} := by
        rw [← hrange]
        ext z
        simp only [Set.mem_range, Set.mem_sdiff, Set.mem_singleton_iff, Subtype.exists]
        constructor
        · rintro ⟨b, hba, rfl⟩
          exact ⟨⟨b, rfl⟩, fun h => hba (hginj hxbase h)⟩
        · rintro ⟨⟨b, rfl⟩, hne⟩
          exact ⟨b, fun h => hne (congrArg (g x) h), rfl⟩
      rw [hdiff] at hmem
      have hga : g x a ∈ insert p (insert r ((I.image x : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) := by
        rw [← hrange]; exact ⟨a, rfl⟩
      exact hext (g x a) hga hmem
    · rintro ⟨hxbase, hxext⟩
      obtain ⟨hinj, hp, hr⟩ := hbase.mpr hxbase
      refine ⟨hinj, hpr, hp, hr, ?_⟩
      intro z hz hmem
      rw [← hrange] at hz
      rcases hz with ⟨a, rfl⟩
      have hdiff : Set.range (fun b : {b : α // b ≠ a} => g x b.1) =
          insert p (insert r ((I.image x : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) \ {g x a} := by
        rw [← hrange]
        ext w
        simp only [Set.mem_range, Set.mem_sdiff, Set.mem_singleton_iff, Subtype.exists]
        constructor
        · rintro ⟨b, hba, rfl⟩
          exact ⟨⟨b, rfl⟩, fun h => hba (hginj hxbase h)⟩
        · rintro ⟨⟨b, rfl⟩, hne⟩
          exact ⟨b, fun h => hne (congrArg (g x) h), rfl⟩
      rw [← hdiff] at hmem
      simp only [U_ext, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq] at hxext
      exact hxext a hmem
  rw [heq]
  exact ((hUp.inter hUr).inter hUinj).inter hUext

lemma longestChain_eq_sup_finset (p r : ℝ × ℝ) {n : ℕ} (x : Fin n → ℝ × ℝ) :
    longestChain p r x = (Finset.univ : Finset (Finset (Fin n))).sup
      (fun I => @ite ℕ (Set.InjOn x (I : Set (Fin n)) ∧ IsConvexChain p r (I.image x))
        (Classical.propDecidable _) I.card 0) := by
  classical
  apply le_antisymm
  · unfold longestChain
    rw [Finset.sup_le_iff]
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨Y, hY, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hY
    have hpre : ∀ y : {y // y ∈ Y}, ∃ i : Fin n, x i = y.1 := fun y => by
      rcases Finset.mem_image.mp (hY.1 y.2) with ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    choose f hf using hpre
    let I : Finset (Fin n) := Finset.univ.image f
    have hIimg : I.image x = Y := by
      ext z
      simp only [I, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rw [hf ⟨y, hy⟩]; exact hy
      · intro hz
        exact ⟨f ⟨z, hz⟩, ⟨z, hz, rfl⟩, hf ⟨z, hz⟩⟩
    have hIinj : Set.InjOn x (I : Set (Fin n)) := by
      intro i hi j hj hEq
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hi) with ⟨yi, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hj) with ⟨yj, _, rfl⟩
      have hy : yi = yj := Subtype.ext (by simpa [hf yi, hf yj] using hEq)
      rw [hy]
    have hIcard : I.card = Y.card := by
      rw [← hIimg, Finset.card_image_of_injOn hIinj]
    have hcond : Set.InjOn x (I : Set (Fin n)) ∧ IsConvexChain p r (I.image x) :=
      ⟨hIinj, hIimg ▸ hY.2⟩
    have hle := Finset.le_sup (s := (Finset.univ : Finset (Finset (Fin n))))
      (f := fun I => @ite ℕ (Set.InjOn x (I : Set (Fin n)) ∧ IsConvexChain p r (I.image x))
        (Classical.propDecidable _) I.card 0) (Finset.mem_univ I)
    simpa [hcond, hIcard] using hle
  · rw [Finset.sup_le_iff]
    intro I _
    split_ifs with h
    · rw [← Finset.card_image_of_injOn h.1]
      exact card_le_longestChain (Finset.image_subset_image (Finset.subset_univ I)) h.2
    · exact Nat.zero_le _

lemma measurable_longestChain (p r : ℝ × ℝ) (n : ℕ) :
    Measurable (fun x : Fin n → ℝ × ℝ => longestChain p r x) := by
  classical
  have heq : (fun x : Fin n → ℝ × ℝ => longestChain p r x) =
      fun x => (Finset.univ : Finset (Finset (Fin n))).sup
        (fun I => @ite ℕ (Set.InjOn x (I : Set (Fin n)) ∧ IsConvexChain p r (I.image x))
          (Classical.propDecidable _) I.card 0) :=
    funext (longestChain_eq_sup_finset p r)
  rw [heq]
  refine Finset.induction_on (Finset.univ : Finset (Finset (Fin n))) ?_ ?_
  · simp [measurable_const]
  · intro I s _ ih
    have hI : Measurable (fun x : Fin n → ℝ × ℝ =>
        @ite ℕ (Set.InjOn x (I : Set (Fin n)) ∧ IsConvexChain p r (I.image x))
          (Classical.propDecidable _) I.card 0) :=
      Measurable.ite (isOpen_injOn_and_isConvexChain p r I).measurableSet
        measurable_const measurable_const
    have hsup : (fun x : Fin n → ℝ × ℝ => (insert I s).sup
        (fun J => @ite ℕ (Set.InjOn x (J : Set (Fin n)) ∧ IsConvexChain p r (J.image x))
          (Classical.propDecidable _) J.card 0)) =
        (fun x => @ite ℕ (Set.InjOn x (I : Set (Fin n)) ∧ IsConvexChain p r (I.image x))
          (Classical.propDecidable _) I.card 0) ⊔
        (fun x => s.sup
          (fun J => @ite ℕ (Set.InjOn x (J : Set (Fin n)) ∧ IsConvexChain p r (J.image x))
            (Classical.propDecidable _) J.card 0)) := by
      funext x; exact Finset.sup_insert
    rw [hsup]
    exact hI.sup ih

lemma integrableOn_pi_of_bound {n : ℕ} {S : Fin n → Set (ℝ × ℝ)}
    (hS : ∀ i, volume (S i) < ⊤) {f : (Fin n → ℝ × ℝ) → ℝ} (hf : Measurable f)
    (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) :
    IntegrableOn f (Set.pi Set.univ S) volume := by
  have hfin : volume (Set.pi Set.univ S) < ⊤ := by
    rw [volume_pi, Measure.pi_pi]
    exact ENNReal.prod_lt_top fun i _ => hS i
  have : IsFiniteMeasure (volume.restrict (Set.pi Set.univ S)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hb)

lemma integrableOn_longestChain (p r : ℝ × ℝ) {n : ℕ} {S : Fin n → Set (ℝ × ℝ)}
    (hS : ∀ i, volume (S i) < ⊤) :
    IntegrableOn (fun x : Fin n → ℝ × ℝ => (longestChain p r x : ℝ))
      (Set.pi Set.univ S) volume := by
  refine integrableOn_pi_of_bound hS
    (measurable_from_top.comp (measurable_longestChain p r n)) (n : ℝ) fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast longestChain_le_card p r x

lemma integrableOn_longestChain_comp_emb (p r : ℝ × ℝ) {m n : ℕ} (e : Fin m ↪ Fin n)
    {S : Fin n → Set (ℝ × ℝ)} (hS : ∀ i, volume (S i) < ⊤) :
    IntegrableOn (fun x : Fin n → ℝ × ℝ => (longestChain p r (fun j => x (e j)) : ℝ))
      (Set.pi Set.univ S) volume := by
  refine integrableOn_pi_of_bound hS
    (measurable_from_top.comp ((measurable_longestChain p r m).comp
      (measurable_pi_lambda _ fun j => measurable_pi_apply (e j)))) (m : ℝ) fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast longestChain_le_card p r _

/-! ### Section 3: Canonical triangle `T₀`, `piSplitEmb`, volume, and affine invariance -/

def p₀ : ℝ × ℝ := (0, 0)
def q₀ : ℝ × ℝ := (1, 0)
def r₀ : ℝ × ℝ := (1, 1)

def T₀ : Set (ℝ × ℝ) := triangle p₀ q₀ r₀
def U₀ : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1}

lemma mem_T₀_iff (z : ℝ × ℝ) : z ∈ T₀ ↔ 0 ≤ z.2 ∧ z.2 ≤ z.1 ∧ z.1 ≤ 1 := by
  constructor
  · intro hz
    have hconv : Convex ℝ {w : ℝ × ℝ | 0 ≤ w.2 ∧ w.2 ≤ w.1 ∧ w.1 ≤ 1} := by
      intro x hx y hy a b ha hb hab
      refine ⟨?_, ?_, ?_⟩ <;> dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      · nlinarith [hx.1, hy.1]
      · nlinarith [hx.2.1, hy.2.1]
      · nlinarith [hx.2.2, hy.2.2]
    have hsub : ({p₀, q₀, r₀} : Set (ℝ × ℝ)) ⊆ {w : ℝ × ℝ | 0 ≤ w.2 ∧ w.2 ≤ w.1 ∧ w.1 ≤ 1} := by
      intro w hw
      rcases hw with rfl | rfl | rfl <;> simp [p₀, q₀, r₀]
    exact convexHull_min hsub hconv hz
  · rintro ⟨h1, h2, h3⟩
    let f : Fin 3 → ℝ × ℝ := ![p₀, q₀, r₀]
    have hrange : Set.range f = ({p₀, q₀, r₀} : Set (ℝ × ℝ)) := by
      ext w
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [f]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    show z ∈ convexHull ℝ {p₀, q₀, r₀}
    rw [← hrange, mem_convexHull_range_iff_stdSimplex]
    let w : Fin 3 → ℝ := ![1 - z.1, z.1 - z.2, z.2]
    have hw_nonneg : ∀ i : Fin 3, 0 ≤ w i := by
      intro i; fin_cases i <;> dsimp [w] <;> linarith
    have hw_sum : ∑ i : Fin 3, w i = 1 := by
      rw [Fin.sum_univ_three]; dsimp [w]; ring
    refine ⟨⟨w, hw_nonneg, hw_sum⟩, ?_⟩
    rw [Fin.sum_univ_three]
    ext <;> simp [w, f, p₀, q₀, r₀]

lemma U₀_subset_T₀ : U₀ ⊆ T₀ := by
  intro z hz
  rw [mem_T₀_iff]
  exact ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩

lemma isOpen_U₀ : IsOpen U₀ := by
  have h1 : IsOpen {z : ℝ × ℝ | (0 : ℝ) < z.2} := isOpen_lt continuous_const continuous_snd
  have h2 : IsOpen {z : ℝ × ℝ | z.2 < z.1} := isOpen_lt continuous_snd continuous_fst
  have h3 : IsOpen {z : ℝ × ℝ | z.1 < (1 : ℝ)} := isOpen_lt continuous_fst continuous_const
  exact h1.inter (h2.inter h3)

lemma isClosed_T₀ : IsClosed T₀ := by
  have heq : T₀ = {z : ℝ × ℝ | 0 ≤ z.2} ∩ ({z : ℝ × ℝ | z.2 ≤ z.1} ∩ {z : ℝ × ℝ | z.1 ≤ 1}) := by
    ext z; simp [mem_T₀_iff]
  rw [heq]
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_fst).inter (isClosed_le continuous_fst continuous_const))

lemma measurableSet_T₀ : MeasurableSet T₀ := isClosed_T₀.measurableSet
lemma measurableSet_U₀ : MeasurableSet U₀ := isOpen_U₀.measurableSet

lemma volume_T₀_diff_U₀ : volume (T₀ \ U₀) = 0 := by
  have hsub : T₀ \ U₀ ⊆ {z : ℝ × ℝ | z.2 = 0} ∪ {z : ℝ × ℝ | z.2 = z.1} ∪ {z : ℝ × ℝ | z.1 = 1} := by
    intro z ⟨hzT, hzU⟩
    rw [mem_T₀_iff] at hzT
    simp only [U₀, Set.mem_ofPred_eq, not_and, not_lt] at hzU
    by_cases h1 : z.2 = 0
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : z.2 = z.1
      · exact Or.inl (Or.inr h2)
      · have h2lt : z.2 < z.1 := lt_of_le_of_ne hzT.2.1 h2
        have h1lt : 0 < z.2 := lt_of_le_of_ne hzT.1 (Ne.symm h1)
        exact Or.inr (le_antisymm hzT.2.2 (hzU h1lt h2lt))
  refine measure_mono_null hsub ?_
  have h1 : volume {z : ℝ × ℝ | z.2 = 0} = 0 := by
    have hm : MeasurableSet {z : ℝ × ℝ | z.2 = 0} :=
      (isClosed_eq continuous_snd continuous_const).measurableSet
    rw [Measure.volume_eq_prod, Measure.prod_apply hm]
    have : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.2 = 0}) = 0 := fun x => by
      have : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.2 = 0} = {(0 : ℝ)} := by ext y; simp
      rw [this, Real.volume_singleton]
    simp_rw [this]; simp
  have h2 : volume {z : ℝ × ℝ | z.2 = z.1} = 0 := by
    have hm : MeasurableSet {z : ℝ × ℝ | z.2 = z.1} :=
      (isClosed_eq continuous_snd continuous_fst).measurableSet
    rw [Measure.volume_eq_prod, Measure.prod_apply hm]
    have : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.2 = z.1}) = 0 := fun x => by
      have : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.2 = z.1} = {x} := by ext y; simp
      rw [this, Real.volume_singleton]
    simp_rw [this]; simp
  have h3 : volume {z : ℝ × ℝ | z.1 = 1} = 0 := by
    have heq : {z : ℝ × ℝ | z.1 = 1} = ({(1 : ℝ)} : Set ℝ) ×ˢ Set.univ := by
      ext ⟨x, y⟩; simp
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  exact measure_union_null (measure_union_null h1 h2) h3

lemma volume_T₀ : volume T₀ = ENNReal.ofReal (1 / 2) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_T₀]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T₀) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun x => ENNReal.ofReal x) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have heq : Prod.mk x ⁻¹' T₀ = Set.Icc (0 : ℝ) x := by
        ext y; simp [mem_T₀_iff, hx.2]
      rw [heq, Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have heq : Prod.mk x ⁻¹' T₀ = ∅ := by
        ext y
        simp only [Set.mem_preimage, mem_T₀_iff, Set.mem_empty_iff_false, iff_false]
        intro ⟨h1, h2, h3⟩
        exact hx ⟨h1.trans h2, h3⟩
      rw [heq, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc]
  have hint : IntegrableOn (fun x : ℝ => x) (Set.Icc 0 1) volume :=
    continuous_id.continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => hx.1)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hval : ∫ x in (0 : ℝ)..1, x = 1 / 2 := by
    rw [integral_id]; norm_num
  rw [hval]

lemma volume_T₀_toReal : (volume T₀).toReal = 1 / 2 := by
  rw [volume_T₀, ENNReal.toReal_ofReal (by norm_num)]

lemma volume_T₀_lt_top : volume T₀ < ⊤ := by
  rw [volume_T₀]; exact ENNReal.ofReal_lt_top

lemma volume_U₀ : volume U₀ = ENNReal.ofReal (1 / 2) := by
  have hdiff : U₀ \ T₀ = ∅ := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    exact fun h => U₀_subset_T₀ h
  have h1 : T₀ =ᵐ[volume] U₀ := ae_eq_set.mpr ⟨volume_T₀_diff_U₀, by rw [hdiff, measure_empty]⟩
  rw [← measure_congr h1, volume_T₀]

lemma det_prod_linearMap (a b c d : ℝ) :
    LinearMap.det
      ({ toFun := fun z : ℝ × ℝ => (a * z.1 + b * z.2, c * z.1 + d * z.2)
         map_add' := fun x y => by ext <;> simp <;> ring
         map_smul' := fun r x => by ext <;> simp <;> ring } : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
    a * d - b * c := by
  let f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun z => (a * z.1 + b * z.2, c * z.1 + d * z.2)
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun r x => by ext <;> simp <;> ring }
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun z => ![z.1, z.2]
      invFun := fun v => (v 0, v 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }
  have hconj : LinearMap.det f = LinearMap.det (e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap) := by
    rw [← LinearMap.det_conj f e]
  rw [hconj, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply, e, f]

lemma linearEquiv_of_det_ne_zero {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    ∃ L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ),
      (∀ z, L z = (a * z.1 + b * z.2, c * z.1 + d * z.2)) ∧
      LinearMap.det L.toLinearMap = a * d - b * c := by
  let Δ := a * d - b * c
  let L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun z => (a * z.1 + b * z.2, c * z.1 + d * z.2)
      invFun := fun w => ((d * w.1 - b * w.2) / Δ, (-c * w.1 + a * w.2) / Δ)
      left_inv := fun ⟨x, y⟩ => by
        ext
        · calc (d * (a * x + b * y) - b * (c * x + d * y)) / Δ = (Δ * x) / Δ := by dsimp [Δ]; ring
            _ = x := mul_div_cancel_left₀ x hdet
        · calc (-c * (a * x + b * y) + a * (c * x + d * y)) / Δ = (Δ * y) / Δ := by dsimp [Δ]; ring
            _ = y := mul_div_cancel_left₀ y hdet
      right_inv := fun ⟨x, y⟩ => by
        ext
        · calc a * ((d * x - b * y) / Δ) + b * ((-c * x + a * y) / Δ)
              = (Δ * x) / Δ := by dsimp [Δ]; ring
            _ = x := mul_div_cancel_left₀ x hdet
        · calc c * ((d * x - b * y) / Δ) + d * ((-c * x + a * y) / Δ)
              = (Δ * y) / Δ := by dsimp [Δ]; ring
            _ = y := mul_div_cancel_left₀ y hdet
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun r x => by ext <;> simp <;> ring }
  exact ⟨L, fun _ => rfl, det_prod_linearMap a b c d⟩

lemma affineEquiv_of_affineIndependent {p q r : ℝ × ℝ}
    (hind : AffineIndependent ℝ ![p, q, r]) :
    ∃ Φ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ), Φ p₀ = p ∧ Φ q₀ = q ∧ Φ r₀ = r := by
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ ![p, q, r] 0).mp hind
  let v₁ : ℝ × ℝ := q - p
  let v₂ : ℝ × ℝ := r - q
  have hdet : v₁.1 * v₂.2 - v₂.1 * v₁.2 ≠ 0 := by
    intro h0
    let u₁ : ℝ × ℝ := ![p, q, r] 1 -ᵥ ![p, q, r] 0
    let u₂ : ℝ × ℝ := ![p, q, r] 2 -ᵥ ![p, q, r] 0
    have hu₁ : u₁ = v₁ := rfl
    have hu₂ : u₂ = v₁ + v₂ := by ext <;> simp [u₂, v₁, v₂]
    have hcross : u₁.1 * u₂.2 - u₁.2 * u₂.1 = 0 := by
      rw [hu₁, hu₂]; simp only [Prod.fst_add, Prod.snd_add]; linarith
    have hdep : ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ • u₁ + c₂ • u₂ = 0 := by
      by_cases h1 : u₁.1 ≠ 0
      · refine ⟨-u₂.1, u₁.1, Or.inr h1, ?_⟩
        ext <;> simp <;> linarith
      · push Not at h1
        by_cases h2 : u₁.2 ≠ 0
        · refine ⟨-u₂.2, u₁.2, Or.inr h2, ?_⟩
          ext <;> simp <;> linarith
        · push Not at h2
          refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
          ext <;> simp [h1, h2]
    rcases hdep with ⟨c₁, c₂, hne, hsum⟩
    let w : {i : Fin 3 // i ≠ 0} → ℝ := fun i => if i.1 = 1 then c₁ else c₂
    have hwsum : ∑ i : {i : Fin 3 // i ≠ 0}, w i • (![p, q, r] i.1 -ᵥ ![p, q, r] 0) = 0 := by
      have huniv : (Finset.univ : Finset {i : Fin 3 // i ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext ⟨i, hi⟩
        fin_cases i
        · exact absurd rfl hi
        · simp
        · simp
      rw [huniv, Finset.sum_pair (by decide)]
      simpa [w, u₁, u₂] using hsum
    have hw0 := Fintype.linearIndependent_iff.mp hli w hwsum
    rcases hne with h1 | h2
    · exact h1 (by simpa [w] using hw0 ⟨1, by decide⟩)
    · exact h2 (by simpa [w] using hw0 ⟨2, by decide⟩)
  obtain ⟨L, hL, _⟩ := linearEquiv_of_det_ne_zero (a := v₁.1) (b := v₂.1) (c := v₁.2) (d := v₂.2) hdet
  let Φ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
    { toFun := fun z => L z + p
      invFun := fun w => L.symm (w - p)
      left_inv := fun z => by simp
      right_inv := fun w => by simp
      linear := L
      map_vadd' := fun z v => by
        show L (v + z) + p = L v + (L z + p)
        rw [map_add]
        abel }
  refine ⟨Φ, ?_, ?_, ?_⟩
  · ext <;> simp [Φ, hL, p₀]
  · ext <;> simp [Φ, hL, q₀, v₁]
  · ext <;> simp [Φ, hL, r₀, v₁, v₂]

lemma affineEquiv_eq_add_linear (Φ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) :
    (Φ : (ℝ × ℝ) → (ℝ × ℝ)) = (fun w => w + Φ 0) ∘ Φ.linear := by
  funext z
  have := Φ.map_vadd 0 z
  simp only [vadd_eq_add, add_zero] at this
  exact this

lemma affineEquiv_det_ne_zero (Φ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) :
    LinearMap.det Φ.linear.toLinearMap ≠ 0 := by
  have h1 : LinearMap.det (Φ.linear.symm.toLinearMap.comp Φ.linear.toLinearMap) = 1 := by
    have : Φ.linear.symm.toLinearMap.comp Φ.linear.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => Φ.linear.symm_apply_apply x
    rw [this, LinearMap.det_id]
  rw [LinearMap.det_comp] at h1
  exact right_ne_zero_of_mul_eq_one h1

lemma volume_image_affineEquiv (Φ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (s : Set (ℝ × ℝ)) :
    volume (Φ '' s) = ENNReal.ofReal |LinearMap.det Φ.linear.toLinearMap| * volume s := by
  rw [affineEquiv_eq_add_linear Φ, Set.image_comp]
  have htr : volume ((fun w => w + Φ 0) '' (Φ.linear '' s)) = volume (Φ.linear '' s) := by
    have hpre : (fun w => w + Φ 0) '' (Φ.linear '' s) = (fun w => w + (-Φ 0)) ⁻¹' (Φ.linear '' s) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy; exact ⟨y + (-Φ 0), hy, by abel⟩
    rw [hpre]
    exact (measurePreserving_add_right volume (-Φ 0)).measure_preimage_emb
      (MeasurableEquiv.addRight (-Φ 0)).measurableEmbedding _
  rw [htr]
  change volume (⇑Φ.linear.toLinearMap '' s) = _
  rw [Measure.addHaar_image_linearMap]

lemma measurePreserving_affineEquiv (Φ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) :
    MeasurePreserving Φ
      (ENNReal.ofReal |LinearMap.det Φ.linear.toLinearMap| • (volume : Measure (ℝ × ℝ)))
      (volume : Measure (ℝ × ℝ)) := by
  let L := Φ.linear
  let d := LinearMap.det L.toLinearMap
  have hd_ne : d ≠ 0 := affineEquiv_det_ne_zero Φ
  let c := ENNReal.ofReal |d|
  have hc_pos : c ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hd_ne)).ne'
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcont : Continuous (Φ : (ℝ × ℝ) → (ℝ × ℝ)) := by
    rw [affineEquiv_eq_add_linear Φ]
    exact (continuous_id.add continuous_const).comp L.toLinearMap.continuous_of_finiteDimensional
  refine ⟨hcont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hcont.measurable hs, Measure.smul_apply, smul_eq_mul]
  rw [affineEquiv_eq_add_linear Φ, Set.preimage_comp]
  have hlin : volume (L ⁻¹' ((fun w => w + Φ 0) ⁻¹' s)) =
      ENNReal.ofReal |d⁻¹| * volume ((fun w => w + Φ 0) ⁻¹' s) := by
    change volume (⇑L.toLinearMap ⁻¹' _) = _
    exact Measure.addHaar_preimage_linearMap volume hd_ne _
  rw [hlin]
  have htr : volume ((fun w => w + Φ 0) ⁻¹' s) = volume s :=
    (measurePreserving_add_right volume (Φ 0)).measure_preimage hs.nullMeasurableSet
  rw [htr, abs_inv, ENNReal.ofReal_inv_of_pos (abs_pos.mpr hd_ne), ← mul_assoc,
    ENNReal.mul_inv_cancel hc_pos hc_top, one_mul]

lemma sigmaFinite_smul_volume {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    SigmaFinite (c • (volume : Measure (ℝ × ℝ))) := by
  let s := (volume : Measure (ℝ × ℝ)).toFiniteSpanningSetsIn
  refine ⟨⟨{
    set := s.set
    set_mem := fun _ => trivial
    finite := fun n => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hc.lt_top (s.finite n)
    spanning := s.spanning
  }⟩⟩

lemma pi_smul_volume (n : ℕ) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    Measure.pi (fun _ : Fin n => c • (volume : Measure (ℝ × ℝ))) =
      c ^ n • (volume : Measure (Fin n → ℝ × ℝ)) := by
  have : SigmaFinite (c • (volume : Measure (ℝ × ℝ))) := sigmaFinite_smul_volume hc
  refine Measure.pi_eq fun s _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, volume_pi, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

lemma expectedLongest_eq_canonical {p q r : ℝ × ℝ}
    (hind : AffineIndependent ℝ ![p, q, r]) (n : ℕ) :
    expectedLongest p q r n = expectedLongest p₀ q₀ r₀ n := by
  obtain ⟨Φ, hp, hq, hr⟩ := affineEquiv_of_affineIndependent hind
  let d := LinearMap.det Φ.linear.toLinearMap
  have hd_ne : d ≠ 0 := affineEquiv_det_ne_zero Φ
  let c := ENNReal.ofReal |d|
  have hc_pos : 0 < c.toReal := by
    rw [ENNReal.toReal_ofReal (abs_nonneg d)]
    exact abs_pos.mpr hd_ne
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hTimg : triangle p q r = Φ '' T₀ := by
    rw [triangle, T₀, triangle]
    change convexHull ℝ {p, q, r} = ⇑Φ.toAffineMap '' convexHull ℝ {p₀, q₀, r₀}
    rw [AffineMap.image_convexHull Φ.toAffineMap]
    simp [Set.image_insert_eq, hp, hq, hr]
  have hvolT : (volume (triangle p q r)).toReal = c.toReal * (volume T₀).toReal := by
    rw [hTimg, volume_image_affineEquiv Φ T₀, ENNReal.toReal_mul]
  let Φn : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun x i => Φ (x i)
  have hΦ_cont : Continuous (Φ : (ℝ × ℝ) → (ℝ × ℝ)) := by
    rw [affineEquiv_eq_add_linear Φ]
    exact (continuous_id.add continuous_const).comp Φ.linear.toLinearMap.continuous_of_finiteDimensional
  have hΦsymm_cont : Continuous (Φ.symm : (ℝ × ℝ) → (ℝ × ℝ)) := by
    rw [affineEquiv_eq_add_linear Φ.symm]
    exact (continuous_id.add continuous_const).comp Φ.symm.linear.toLinearMap.continuous_of_finiteDimensional
  let eΦn : (Fin n → ℝ × ℝ) ≃ᵐ (Fin n → ℝ × ℝ) :=
    { toFun := Φn
      invFun := fun y i => Φ.symm (y i)
      left_inv := fun x => funext fun i => Φ.symm_apply_apply (x i)
      right_inv := fun y => funext fun i => Φ.apply_symm_apply (y i)
      measurable_toFun := measurable_pi_lambda _ fun i => hΦ_cont.measurable.comp (measurable_pi_apply i)
      measurable_invFun := measurable_pi_lambda _ fun i => hΦsymm_cont.measurable.comp (measurable_pi_apply i) }
  have hmp : MeasurePreserving Φn (c ^ n • (volume : Measure (Fin n → ℝ × ℝ)))
      (volume : Measure (Fin n → ℝ × ℝ)) := by
    have h1 := measurePreserving_pi (fun _ : Fin n => c • (volume : Measure (ℝ × ℝ)))
      (fun _ : Fin n => (volume : Measure (ℝ × ℝ)))
      (fun _ => measurePreserving_affineEquiv Φ)
    rwa [pi_smul_volume n hc_top] at h1
  have hpre : Φn ⁻¹' (Set.pi Set.univ (fun _ : Fin n => triangle p q r)) =
      Set.pi Set.univ (fun _ : Fin n => T₀) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Φn, hTimg, Set.mem_image]
    constructor
    · intro h i
      rcases h i with ⟨z, hz, hEq⟩
      exact Φ.injective hEq ▸ hz
    · intro h i
      exact ⟨x i, h i, rfl⟩
  have hint : ∫ y in Set.pi Set.univ (fun _ : Fin n => triangle p q r),
        (longestChain p r y : ℝ) =
      (c.toReal) ^ n * ∫ x in Set.pi Set.univ (fun _ : Fin n => T₀),
        (longestChain p₀ r₀ x : ℝ) := by
    rw [← hmp.setIntegral_preimage_emb eΦn.measurableEmbedding
      (fun y => (longestChain p r y : ℝ)) (Set.pi Set.univ fun _ : Fin n => triangle p q r)]
    rw [hpre]
    have hlc : ∀ x : Fin n → ℝ × ℝ, (longestChain p r (Φn x) : ℝ) = (longestChain p₀ r₀ x : ℝ) := by
      intro x
      have : longestChain p r (Φn x) = longestChain p₀ r₀ x := by
        rw [← hp, ← hr]
        exact longestChain_comp_affineEquiv Φ p₀ r₀ x
      exact_mod_cast this
    simp_rw [hlc]
    rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul, ENNReal.toReal_pow]
  unfold expectedLongest
  rw [hint, hvolT, mul_pow]
  have hcn : (c.toReal) ^ n ≠ 0 := pow_ne_zero n hc_pos.ne'
  rw [mul_div_mul_left _ _ hcn]
  rfl

noncomputable def a (n : ℕ) : ℝ := expectedLongest p₀ q₀ r₀ n

lemma a_eq (n : ℕ) :
    a n = (∫ x in Set.pi Set.univ (fun _ : Fin n => T₀), (longestChain p₀ r₀ x : ℝ)) /
      ((volume T₀).toReal) ^ n := rfl

lemma a_zero : a 0 = 0 := by
  unfold a expectedLongest
  simp [longestChain_zero]

lemma a_nonneg (n : ℕ) : 0 ≤ a n := by
  rw [a_eq]
  refine div_nonneg ?_ (pow_nonneg ENNReal.toReal_nonneg n)
  exact setIntegral_nonneg (MeasurableSet.univ_pi fun _ => measurableSet_T₀)
    fun _ _ => Nat.cast_nonneg _

lemma a_le (n : ℕ) : a n ≤ n := by
  rw [a_eq]
  have hvpos : 0 < ((volume T₀).toReal) ^ n := by
    rw [volume_T₀_toReal]; positivity
  rw [div_le_iff₀ hvpos]
  have hvol_eq : (volume (Set.pi Set.univ (fun _ : Fin n => T₀))).toReal = ((volume T₀).toReal) ^ n := by
    rw [volume_pi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow]
  have hle : ∫ x in Set.pi Set.univ (fun _ : Fin n => T₀), (longestChain p₀ r₀ x : ℝ) ≤
      ∫ _ in Set.pi Set.univ (fun _ : Fin n => T₀), (n : ℝ) := by
    refine setIntegral_mono_on (integrableOn_longestChain p₀ r₀ fun _ => volume_T₀_lt_top)
      (integrableOn_pi_of_bound (fun _ => volume_T₀_lt_top) measurable_const (n : ℝ) fun _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)])
      (MeasurableSet.univ_pi fun _ => measurableSet_T₀) ?_
    · intro x _
      exact_mod_cast longestChain_le_card p₀ r₀ x
  calc ∫ x in Set.pi Set.univ (fun _ : Fin n => T₀), (longestChain p₀ r₀ x : ℝ)
      ≤ ∫ _ in Set.pi Set.univ (fun _ : Fin n => T₀), (n : ℝ) := hle
    _ = (volume (Set.pi Set.univ (fun _ : Fin n => T₀))).toReal * (n : ℝ) := by
          rw [setIntegral_const, smul_eq_mul]; rfl
    _ = (n : ℝ) * ((volume T₀).toReal) ^ n := by rw [hvol_eq, mul_comm]

/-! ### Reusable coordinate-splitting equivalence `piSplitEmb` -/

noncomputable def piSplitEmb {m n : ℕ} (e : Fin m ↪ Fin n) :
    (Fin n → ℝ × ℝ) ≃ᵐ
      (Fin m → ℝ × ℝ) × ({i : Fin n // i ∉ Finset.univ.image e} → ℝ × ℝ) := by
  classical
  let I : Finset (Fin n) := Finset.univ.image e
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ × ℝ) (fun i => i ∈ I)
  let σ : Fin m ≃ {i : Fin n // i ∈ I} :=
    Equiv.ofBijective (fun j => ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩)
      ⟨fun j₁ j₂ h => e.injective (congrArg Subtype.val h),
       fun ⟨i, hi⟩ => by
         rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
         exact ⟨j, rfl⟩⟩
  let e₂ : ({i : Fin n // i ∈ I} → ℝ × ℝ) ≃ᵐ (Fin m → ℝ × ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin n // i ∈ I} => ℝ × ℝ) σ).symm
  exact e₁.trans (e₂.prodCongr (MeasurableEquiv.refl _))

lemma piSplitEmb_fst {m n : ℕ} (e : Fin m ↪ Fin n) (x : Fin n → ℝ × ℝ) :
    (piSplitEmb e x).1 = fun j => x (e j) := by
  classical
  funext j
  rfl

lemma piSplitEmb_snd {m n : ℕ} (e : Fin m ↪ Fin n) (x : Fin n → ℝ × ℝ) :
    (piSplitEmb e x).2 = fun i => x i.1 := by
  classical
  funext i
  rfl

lemma measurePreserving_piSplitEmb {m n : ℕ} (e : Fin m ↪ Fin n) :
    MeasurePreserving (piSplitEmb e) volume (volume.prod volume) := by
  classical
  dsimp only [piSplitEmb]
  let σ : Fin m ≃ {i : Fin n // i ∈ Finset.univ.image e} :=
    Equiv.ofBijective (fun j => ⟨e j, Finset.mem_image_of_mem e (Finset.mem_univ j)⟩)
      ⟨fun j₁ j₂ h => e.injective (congrArg Subtype.val h),
       fun ⟨i, hi⟩ => by
         rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
         exact ⟨j, rfl⟩⟩
  have h1 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ × ℝ) (fun i => i ∈ Finset.univ.image e))
      volume
      ((@Measure.pi {i : Fin n // i ∈ Finset.univ.image e} (fun _ => ℝ × ℝ)
          (Finset.Subtype.fintype (Finset.univ.image e)) _ (fun _ => volume)).prod volume) := by
    have h1' := measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin n => (volume : Measure (ℝ × ℝ))) (fun i => i ∈ Finset.univ.image e)
    rw [Subsingleton.elim (Subtype.fintype (fun i => i ∈ Finset.univ.image e))
        (Finset.Subtype.fintype (Finset.univ.image e))] at h1'
    exact h1'
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin n // i ∈ Finset.univ.image e} => ℝ × ℝ) σ).symm
      (@Measure.pi {i : Fin n // i ∈ Finset.univ.image e} (fun _ => ℝ × ℝ)
          (Finset.Subtype.fintype (Finset.univ.image e)) _ (fun _ => volume))
      volume := by
    have hmp := measurePreserving_piCongrLeft
      (fun _ : {i : Fin n // i ∈ Finset.univ.image e} => (volume : Measure (ℝ × ℝ))) σ
    exact hmp.symm (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin n // i ∈ Finset.univ.image e} => ℝ × ℝ) σ)
  have h3 : MeasurePreserving (MeasurableEquiv.refl ({i : Fin n // i ∉ Finset.univ.image e} → ℝ × ℝ)) volume volume :=
    MeasurePreserving.id volume
  exact (h2.prod h3).comp h1

lemma piSplitEmb_preimage_prod {m n : ℕ} (e : Fin m ↪ Fin n) (S : Fin n → Set (ℝ × ℝ)) :
    (piSplitEmb e) ⁻¹'
        (Set.pi Set.univ (fun j => S (e j)) ×ˢ Set.pi Set.univ (fun i => S i.1)) =
      Set.pi Set.univ S := by
  classical
  ext x
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, piSplitEmb_fst, piSplitEmb_snd]
  constructor
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i ∈ Finset.univ.image e
    · rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
      exact h1 j
    · exact h2 ⟨i, hi⟩
  · intro h
    exact ⟨fun j => h (e j), fun i => h i.1⟩

lemma setIntegral_pi_comp_emb {m n : ℕ} (e : Fin m ↪ Fin n) (S : Fin n → Set (ℝ × ℝ))
    (f : (Fin m → ℝ × ℝ) → ℝ) :
    ∫ x in Set.pi Set.univ S, f (fun j => x (e j)) =
      (∏ i ∈ (Finset.univ.image e)ᶜ, (volume (S i)).toReal) *
        ∫ y in Set.pi Set.univ (fun j => S (e j)), f y := by
  classical
  let I : Finset (Fin n) := Finset.univ.image e
  have hmp := measurePreserving_piSplitEmb e
  have h1 := hmp.setIntegral_preimage_emb (piSplitEmb e).measurableEmbedding
    (fun p : (Fin m → ℝ × ℝ) × ({i : Fin n // i ∉ I} → ℝ × ℝ) => f p.1)
    (Set.pi Set.univ (fun j => S (e j)) ×ˢ Set.pi Set.univ (fun i : {i : Fin n // i ∉ I} => S i.1))
  rw [piSplitEmb_preimage_prod] at h1
  simp_rw [piSplitEmb_fst] at h1
  have hconst : ∫ _ in Set.pi Set.univ (fun i : {i : Fin n // i ∉ I} => S i.1), (1 : ℝ) =
      ∏ i ∈ Iᶜ, (volume (S i)).toReal := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    change (volume (Set.pi Set.univ (fun i : {i : Fin n // i ∉ I} => S i.1))).toReal = _
    rw [volume_pi, Measure.pi_pi, ENNReal.toReal_prod]
    symm
    refine Finset.prod_bij (fun i hi => ⟨i, Finset.mem_compl.mp hi⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_compl.mpr hi, rfl⟩)
      (fun _ _ => rfl)
  have hprod : ∫ p in Set.pi Set.univ (fun j => S (e j)) ×ˢ
        Set.pi Set.univ (fun i : {i : Fin n // i ∉ I} => S i.1), f p.1 ∂(volume.prod volume) =
      (∫ y in Set.pi Set.univ (fun j => S (e j)), f y) *
        (∫ _ in Set.pi Set.univ (fun i : {i : Fin n // i ∉ I} => S i.1), (1 : ℝ)) := by
    simpa [mul_one] using setIntegral_prod_mul (f := f) (g := fun _ : {i : Fin n // i ∉ I} → ℝ × ℝ => (1 : ℝ))
      (Set.pi Set.univ (fun j => S (e j))) (Set.pi Set.univ (fun i : {i : Fin n // i ∉ I} => S i.1))
  rw [h1, hprod, hconst, mul_comm]

/-! ### Section 4: Monotonicity and subadditivity of `a` -/

lemma a_le_succ (n : ℕ) : a n ≤ a (n + 1) := by
  rw [a_eq, a_eq]
  have hvpos : 0 < (volume T₀).toReal := by rw [volume_T₀_toReal]; norm_num
  have hle : ∫ x in Set.pi Set.univ (fun _ : Fin (n + 1) => T₀),
        (longestChain p₀ r₀ (fun i : Fin n => x (Fin.succEmb n i)) : ℝ) ≤
      ∫ x in Set.pi Set.univ (fun _ : Fin (n + 1) => T₀), (longestChain p₀ r₀ x : ℝ) := by
    refine setIntegral_mono_on (integrableOn_longestChain_comp_emb p₀ r₀ (Fin.succEmb n) fun _ => volume_T₀_lt_top)
      (integrableOn_longestChain p₀ r₀ fun _ => volume_T₀_lt_top)
      (MeasurableSet.univ_pi fun _ => measurableSet_T₀) fun x _ => ?_
    exact_mod_cast longestChain_mono_image (x := fun i : Fin n => x (Fin.succEmb n i)) (y := x)
      (by intro z hz; rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩; exact Finset.mem_image_of_mem x (Finset.mem_univ _))
  have hsplit := setIntegral_pi_comp_emb (Fin.succEmb n) (fun _ : Fin (n + 1) => T₀)
    (fun y => (longestChain p₀ r₀ y : ℝ))
  have hcompl : (Finset.univ.image (Fin.succEmb n))ᶜ = {0} := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · refine Fin.cases (fun _ => rfl) (fun j h => absurd ⟨j, by simp⟩ h) i
    · rintro rfl ⟨j, hj⟩
      exact Fin.succ_ne_zero j hj
  rw [hcompl, Finset.prod_singleton] at hsplit
  rw [hsplit] at hle
  rw [div_le_div_iff₀ (pow_pos hvpos n) (pow_pos hvpos (n + 1))]
  rw [pow_succ']
  nlinarith [pow_pos hvpos n]

lemma monotone_a : Monotone a := monotone_nat_of_le_succ a_le_succ

lemma a_add_le (n k : ℕ) : a (n + k) ≤ a n + a k := by
  rw [a_eq, a_eq, a_eq]
  have hvpos : 0 < (volume T₀).toReal := by rw [volume_T₀_toReal]; norm_num
  let e₁ : Fin n ↪ Fin (n + k) := Fin.castAddEmb k
  let e₂ : Fin k ↪ Fin (n + k) := Fin.natAddEmb n
  have hpt : ∀ x : Fin (n + k) → ℝ × ℝ,
      (longestChain p₀ r₀ x : ℝ) ≤
        (longestChain p₀ r₀ (fun j => x (e₁ j)) : ℝ) +
          (longestChain p₀ r₀ (fun j => x (e₂ j)) : ℝ) := by
    intro x
    have hnat : longestChain p₀ r₀ x ≤
        longestChain p₀ r₀ (fun j => x (e₁ j)) + longestChain p₀ r₀ (fun j => x (e₂ j)) := by
      have hp0r0 : p₀ ≠ r₀ := by intro h; exact zero_ne_one (congrArg Prod.fst h)
      obtain ⟨Y, hYsub, hYch, hYcard⟩ := exists_chain_card_eq_longestChain hp0r0 x
      classical
      let Y₁ := Y ∩ Finset.univ.image (fun j => x (e₁ j))
      let Y₂ := Y ∩ Finset.univ.image (fun j => x (e₂ j))
      have hYeq : Y ⊆ Y₁ ∪ Y₂ := by
        intro z hz
        rcases Finset.mem_image.mp (hYsub hz) with ⟨i, _, rfl⟩
        by_cases hi : i.1 < n
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz,
            Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, by simp [e₁]⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz,
            Finset.mem_image.mpr ⟨⟨i.1 - n, by omega⟩, Finset.mem_univ _, by
              have : e₂ ⟨i.1 - n, by omega⟩ = i := by ext; simp [e₂]; omega
              rw [this]⟩⟩)
      have h1 : Y₁.card ≤ longestChain p₀ r₀ (fun j => x (e₁ j)) :=
        card_le_longestChain Finset.inter_subset_right (isConvexChain_mono hYch Finset.inter_subset_left)
      have h2 : Y₂.card ≤ longestChain p₀ r₀ (fun j => x (e₂ j)) :=
        card_le_longestChain Finset.inter_subset_right (isConvexChain_mono hYch Finset.inter_subset_left)
      calc longestChain p₀ r₀ x = Y.card := hYcard.symm
        _ ≤ (Y₁ ∪ Y₂).card := Finset.card_le_card hYeq
        _ ≤ Y₁.card + Y₂.card := Finset.card_union_le Y₁ Y₂
        _ ≤ longestChain p₀ r₀ (fun j => x (e₁ j)) + longestChain p₀ r₀ (fun j => x (e₂ j)) :=
              Nat.add_le_add h1 h2
    exact_mod_cast hnat
  have hint1 := integrableOn_longestChain_comp_emb p₀ r₀ e₁ (S := fun _ : Fin (n + k) => T₀)
    fun _ => volume_T₀_lt_top
  have hint2 := integrableOn_longestChain_comp_emb p₀ r₀ e₂ (S := fun _ : Fin (n + k) => T₀)
    fun _ => volume_T₀_lt_top
  have hint_le : ∫ x in Set.pi Set.univ (fun _ : Fin (n + k) => T₀), (longestChain p₀ r₀ x : ℝ) ≤
      (∫ x in Set.pi Set.univ (fun _ : Fin (n + k) => T₀),
        (longestChain p₀ r₀ (fun j => x (e₁ j)) : ℝ)) +
      (∫ x in Set.pi Set.univ (fun _ : Fin (n + k) => T₀),
        (longestChain p₀ r₀ (fun j => x (e₂ j)) : ℝ)) := by
    rw [← integral_add hint1 hint2]
    exact setIntegral_mono_on (integrableOn_longestChain p₀ r₀ fun _ => volume_T₀_lt_top)
      (hint1.add hint2) (MeasurableSet.univ_pi fun _ => measurableSet_T₀) fun x _ => hpt x
  have hs1 := setIntegral_pi_comp_emb e₁ (fun _ : Fin (n + k) => T₀)
    (fun y => (longestChain p₀ r₀ y : ℝ))
  have hs2 := setIntegral_pi_comp_emb e₂ (fun _ : Fin (n + k) => T₀)
    (fun y => (longestChain p₀ r₀ y : ℝ))
  have hc1 : (Finset.univ.image e₁)ᶜ.card = k := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ e₁.injective, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  have hc2 : (Finset.univ.image e₂)ᶜ.card = n := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ e₂.injective, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  rw [Finset.prod_const, hc1] at hs1
  rw [Finset.prod_const, hc2] at hs2
  rw [hs1, hs2] at hint_le
  rw [div_le_iff₀ (pow_pos hvpos (n + k))]
  calc ∫ x in Set.pi Set.univ (fun _ : Fin (n + k) => T₀), (longestChain p₀ r₀ x : ℝ)
      ≤ ((volume T₀).toReal) ^ k * (∫ y in Set.pi Set.univ (fun _ : Fin n => T₀), (longestChain p₀ r₀ y : ℝ)) +
        ((volume T₀).toReal) ^ n * (∫ y in Set.pi Set.univ (fun _ : Fin k => T₀), (longestChain p₀ r₀ y : ℝ)) := hint_le
    _ = ((∫ y in Set.pi Set.univ (fun _ : Fin n => T₀), (longestChain p₀ r₀ y : ℝ)) / ((volume T₀).toReal) ^ n +
         (∫ y in Set.pi Set.univ (fun _ : Fin k => T₀), (longestChain p₀ r₀ y : ℝ)) / ((volume T₀).toReal) ^ k) *
        ((volume T₀).toReal) ^ (n + k) := by
          rw [pow_add]
          field_simp [(pow_pos hvpos n).ne', (pow_pos hvpos k).ne']

lemma abs_a_sub_le (m n : ℕ) : |a m - a n| ≤ a (Nat.dist m n) := by
  rcases le_total n m with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (monotone_a h)), Nat.dist_eq_sub_of_le_right h]
    have := a_add_le n (m - n)
    rw [Nat.add_sub_cancel' h] at this
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (monotone_a h)), neg_sub, Nat.dist_eq_sub_of_le h]
    have := a_add_le m (n - m)
    rw [Nat.add_sub_cancel' h] at this
    linarith

/-! ### Section 5: Poisson weights, truncation, `g`, and moment identities -/

noncomputable def poiss (lam : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ j / (j.factorial : ℝ)

lemma poiss_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (j : ℕ) : 0 ≤ poiss lam j := by
  unfold poiss
  positivity

lemma hasSum_poiss (lam : ℝ) : HasSum (poiss lam) 1 := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) lam
  rw [← Real.exp_eq_exp_ℝ] at h
  have hmul := h.mul_left (Real.exp (-lam))
  have h1 : Real.exp (-lam) * Real.exp lam = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h1] at hmul
  refine hmul.congr_fun fun j => ?_
  unfold poiss
  ring

lemma hasSum_poiss_mul_nat (lam : ℝ) :
    HasSum (fun j : ℕ => poiss lam j * (j : ℝ)) lam := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  have h := (hasSum_poiss lam).mul_left lam
  rw [mul_one] at h
  refine h.congr_fun fun j => ?_
  unfold poiss
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hj1, hfac]

lemma hasSum_poiss_mul_fall2 (lam : ℝ) :
    HasSum (fun j : ℕ => poiss lam j * ((j : ℝ) * ((j : ℝ) - 1))) (lam ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  have h01 : ∑ j ∈ Finset.range 2, poiss lam j * ((j : ℝ) * ((j : ℝ) - 1)) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [h01, sub_zero]
  have h := (hasSum_poiss lam).mul_left (lam ^ 2)
  rw [mul_one] at h
  refine h.congr_fun fun j => ?_
  unfold poiss
  have hfac2 : ((j + 2).factorial : ℝ) = ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [hfac2, pow_add]
  have hj2 : ((j + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (j + 1))
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hsub : ((j + 2 : ℕ) : ℝ) - 1 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hsub]
  field_simp [hj2, hj1, hfac]

lemma hasSum_poiss_mul_sq_sub (lam : ℝ) :
    HasSum (fun j : ℕ => poiss lam j * ((j : ℝ) - lam) ^ 2) lam := by
  have h1 := hasSum_poiss_mul_fall2 lam
  have h2 := (hasSum_poiss_mul_nat lam).mul_left (1 - 2 * lam)
  have h3 := (hasSum_poiss lam).mul_left (lam ^ 2)
  have hsum := (h1.add h2).add h3
  have hval : lam ^ 2 + (1 - 2 * lam) * lam + lam ^ 2 * 1 = lam := by ring
  rw [hval] at hsum
  refine hsum.congr_fun fun j => ?_
  ring

lemma summable_poiss_mul_a {lam : ℝ} (hlam : 0 ≤ lam) :
    Summable (fun j : ℕ => poiss lam j * a j) :=
  Summable.of_nonneg_of_le
    (fun j => mul_nonneg (poiss_nonneg hlam j) (a_nonneg j))
    (fun j => mul_le_mul_of_nonneg_left (a_le j) (poiss_nonneg hlam j))
    (hasSum_poiss_mul_nat lam).summable

noncomputable def g (t : ℕ) : ℝ :=
  ∑' j : ℕ, poiss ((t : ℝ) ^ 3) j * a j

lemma g_zero : g 0 = 0 := by
  unfold g
  simp only [Nat.cast_zero, zero_pow (by decide : 3 ≠ 0)]
  have h0 : ∀ j : ℕ, poiss 0 j * a j = 0 := by
    intro j
    rcases j with _ | j
    · simp [a_zero]
    · simp [poiss]
  simp [h0]

lemma monotone_trunc_a (t : ℕ) :
    Monotone (fun m : ℕ => ∑ j ∈ Finset.range m, poiss ((t : ℝ) ^ 3) j * a j) := by
  intro m₁ m₂ hm
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun j _ _ => ?_
  exact mul_nonneg (poiss_nonneg (by positivity) j) (a_nonneg j)

lemma tendsto_trunc_g (t : ℕ) :
    Tendsto (fun m : ℕ => ∑ j ∈ Finset.range m, poiss ((t : ℝ) ^ 3) j * a j) atTop (𝓝 (g t)) :=
  (summable_poiss_mul_a (by positivity : 0 ≤ (t : ℝ) ^ 3)).hasSum.tendsto_sum_nat

lemma poisson_thinning_identity {Λ p : ℝ} (hΛ : 0 ≤ Λ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑' n : ℕ, poiss Λ n *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * a k) =
      ∑' k : ℕ, poiss (p * Λ) k * a k := by
  let f : ℕ → ℝ := fun k => poiss (p * Λ) k * a k
  let h : ℕ → ℝ := fun m => poiss ((1 - p) * Λ) m
  have hf_norm : Summable (fun k => ‖f k‖) := by
    have : (fun k => ‖f k‖) = f := funext fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (poiss_nonneg (mul_nonneg hp0 hΛ) k) (a_nonneg k))]
    rw [this]
    exact summable_poiss_mul_a (mul_nonneg hp0 hΛ)
  have hh_norm : Summable (fun m => ‖h m‖) := by
    have : (fun m => ‖h m‖) = h := funext fun m => by
      rw [Real.norm_eq_abs, abs_of_nonneg (poiss_nonneg (mul_nonneg (sub_nonneg.mpr hp1) hΛ) m)]
    rw [this]
    exact (hasSum_poiss ((1 - p) * Λ)).summable
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hh_norm
  rw [(hasSum_poiss ((1 - p) * Λ)).tsum_eq, mul_one] at hprod
  rw [hprod]
  refine tsum_congr fun n => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hexp : Real.exp (-Λ) = Real.exp (-(p * Λ)) * Real.exp (-((1 - p) * Λ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow : Λ ^ n * p ^ k * (1 - p) ^ (n - k) = (p * Λ) ^ k * ((1 - p) * Λ) ^ (n - k) := by
    have hLn : Λ ^ n = Λ ^ k * Λ ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [hLn, mul_pow, mul_pow]
    ring
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  dsimp only [f, h, poiss]
  have hch_eq : (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hkf hnkf)]
    linarith
  rw [hch_eq, hexp]
  calc Real.exp (-(p * Λ)) * Real.exp (-((1 - p) * Λ)) * Λ ^ n / (n.factorial : ℝ) *
          ((n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) *
            p ^ k * (1 - p) ^ (n - k) * a k)
      = Real.exp (-(p * Λ)) * Real.exp (-((1 - p) * Λ)) *
          (Λ ^ n * p ^ k * (1 - p) ^ (n - k)) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) * a k := by
            field_simp [hnf, hkf, hnkf]
    _ = Real.exp (-(p * Λ)) * Real.exp (-((1 - p) * Λ)) *
          ((p * Λ) ^ k * ((1 - p) * Λ) ^ (n - k)) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) * a k := by
            rw [hpow]
    _ = Real.exp (-(p * Λ)) * (p * Λ) ^ k / (k.factorial : ℝ) * a k *
          (Real.exp (-((1 - p) * Λ)) * ((1 - p) * Λ) ^ (n - k) / ((n - k).factorial : ℝ)) := by
            field_simp [hkf, hnkf]

lemma summable_poisson_thinning {Λ p : ℝ} (hΛ : 0 ≤ Λ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Summable (fun n : ℕ => poiss Λ n *
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * a k) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (summable_poiss_mul_a hΛ)
  · refine mul_nonneg (poiss_nonneg hΛ n) (Finset.sum_nonneg fun k _ => ?_)
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have ha : 0 ≤ a k := a_nonneg k
    positivity
  · refine mul_le_mul_of_nonneg_left ?_ (poiss_nonneg hΛ n)
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    calc ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * a k
        ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * a n := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            exact mul_le_mul_of_nonneg_left (monotone_a hkn) (by positivity)
      _ = (∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ)) * a n := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = (p + (1 - p)) ^ n * a n := by rw [← add_pow]
      _ = a n := by simp

/-! ### Section 6: Superadditivity `g t + g u ≤ g (t + u)` -/

lemma affineIndependent_of_det_ne_zero {p q r : ℝ × ℝ}
    (hdet : (q.1 - p.1) * (r.2 - q.2) - (r.1 - q.1) * (q.2 - p.2) ≠ 0) :
    AffineIndependent ℝ ![p, q, r] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![p, q, r] 0]
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have huniv : (Finset.univ : Finset {i : Fin 3 // i ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · simp
    · simp
  rw [huniv, Finset.sum_pair (by decide)] at hw
  have h1 : w ⟨1, by decide⟩ * (q.1 - p.1) + w ⟨2, by decide⟩ * (r.1 - p.1) = 0 := by
    simpa [vsub_eq_sub] using congrArg Prod.fst hw
  have h2 : w ⟨1, by decide⟩ * (q.2 - p.2) + w ⟨2, by decide⟩ * (r.2 - p.2) = 0 := by
    simpa [vsub_eq_sub] using congrArg Prod.snd hw
  have hdet' : (q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2) ≠ 0 := by
    convert hdet using 1; ring
  have hw1 : w ⟨1, by decide⟩ = 0 := by
    have hmul : w ⟨1, by decide⟩ * ((q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)) = 0 := by
      linear_combination (r.2 - p.2) * h1 - (r.1 - p.1) * h2
    exact (mul_eq_zero.mp hmul).resolve_right hdet'
  have hw2 : w ⟨2, by decide⟩ = 0 := by
    have hmul : w ⟨2, by decide⟩ * ((q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)) = 0 := by
      linear_combination -(q.2 - p.2) * h1 + (q.1 - p.1) * h2
    exact (mul_eq_zero.mp hmul).resolve_right hdet'
  intro ⟨i, hi⟩
  fin_cases i
  · exact absurd rfl hi
  · exact hw1
  · exact hw2

lemma exists_linear_sep_finset {F : Finset (ℝ × ℝ)} {z : ℝ × ℝ}
    (hz : z ∉ convexHull ℝ (F : Set (ℝ × ℝ))) :
    ∃ c₁ c₂ : ℝ, ∀ w ∈ F, c₁ * w.1 + c₂ * w.2 < c₁ * z.1 + c₂ * z.2 := by
  have hcomp : IsCompact (convexHull ℝ (F : Set (ℝ × ℝ))) :=
    F.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨f, u, hfz, hK⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) hcomp.isClosed hz
  refine ⟨-f (1, 0), -f (0, 1), fun w hw => ?_⟩
  have heval : ∀ v : ℝ × ℝ, (-f (1, 0)) * v.1 + (-f (0, 1)) * v.2 = -f v := by
    intro v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_rhs => rw [hv, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  rw [heval w, heval z]
  have hfw : u < f w := hK w (subset_convexHull ℝ _ hw)
  linarith

lemma not_mem_convexHull_of_linear_sep {S : Set (ℝ × ℝ)} {z : ℝ × ℝ} (c₁ c₂ : ℝ)
    (hsep : ∀ w ∈ S, c₁ * w.1 + c₂ * w.2 < c₁ * z.1 + c₂ * z.2) :
    z ∉ convexHull ℝ S := by
  let H : Set (ℝ × ℝ) := {w | c₁ * w.1 + c₂ * w.2 < c₁ * z.1 + c₂ * z.2}
  have hconv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    simp only [H, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    have hlhs : c₁ * (a * x.1 + b * y.1) + c₂ * (a * x.2 + b * y.2) =
        a * (c₁ * x.1 + c₂ * x.2) + b * (c₁ * y.1 + c₂ * y.2) := by ring
    rw [hlhs]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have h1 : a * (c₁ * x.1 + c₂ * x.2) < a * (c₁ * z.1 + c₂ * z.2) :=
        mul_lt_mul_of_pos_left hx ha'
      have h2 : b * (c₁ * y.1 + c₂ * y.2) ≤ b * (c₁ * z.1 + c₂ * z.2) :=
        mul_le_mul_of_nonneg_left hy.le hb
      have hsum : a * (c₁ * x.1 + c₂ * x.2) + b * (c₁ * y.1 + c₂ * y.2) <
          (a + b) * (c₁ * z.1 + c₂ * z.2) := by linarith
      rwa [hab, one_mul] at hsum
  intro hz
  have hmem : c₁ * z.1 + c₂ * z.2 < c₁ * z.1 + c₂ * z.2 := convexHull_min hsep hconv hz
  exact lt_irrefl _ hmem

lemma ae_eq_set_pi_of_subset_null {k : ℕ} {U T : Set (ℝ × ℝ)}
    (hsub : U ⊆ T) (hnull : volume (T \ U) = 0) :
    Set.pi Set.univ (fun _ : Fin k => U) =ᵐ[volume] Set.pi Set.univ (fun _ : Fin k => T) := by
  rw [ae_eq_set]
  constructor
  · have h1 : Set.pi Set.univ (fun _ : Fin k => U) \ Set.pi Set.univ (fun _ : Fin k => T) = ∅ := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_univ_pi, Set.mem_empty_iff_false, iff_false, not_and,
        not_not]
      exact fun h i => hsub (h i)
    rw [h1, measure_empty]
  · have h2 : Set.pi Set.univ (fun _ : Fin k => T) \ Set.pi Set.univ (fun _ : Fin k => U) ⊆
        ⋃ i : Fin k, Set.pi Set.univ (fun j : Fin k => if j = i then T \ U else T) := by
      intro x ⟨hxT, hxU⟩
      simp only [Set.mem_univ_pi, not_forall] at hxU
      rcases hxU with ⟨i, hi⟩
      refine Set.mem_iUnion.mpr ⟨i, fun j _ => ?_⟩
      by_cases hji : j = i
      · subst hji; simpa using ⟨hxT j trivial, hi⟩
      · simpa [hji] using hxT j trivial
    refine measure_mono_null h2 (measure_iUnion_null fun i => ?_)
    rw [volume_pi, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hnull])

lemma sum_color_eq_binomial (n : ℕ) (w₀ w₁ w₂ : ℝ) (F : ℕ → ℝ) :
    (∑ c : Fin n → Fin 3,
        (∏ i : Fin n, match c i with | 0 => w₀ | 1 => w₁ | 2 => w₂) *
          F (Finset.univ.filter fun i => c i = 0).card) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * w₀ ^ k * (w₁ + w₂) ^ (n - k) * F k := by
  classical
  let w : Fin 3 → ℝ := fun j => match j with | 0 => w₀ | 1 => w₁ | 2 => w₂
  have h1 : (∑ c : Fin n → Fin 3, (∏ i : Fin n, w (c i)) * F (Finset.univ.filter fun i => c i = 0).card) =
      ∑ I : Finset (Fin n),
        ∑ c ∈ Finset.univ.filter (fun c : Fin n → Fin 3 => Finset.univ.filter (fun i => c i = 0) = I),
          (∏ i : Fin n, w (c i)) * F (Finset.univ.filter fun i => c i = 0).card := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [h1]
  have hfiber : ∀ I : Finset (Fin n),
      (∑ c ∈ Finset.univ.filter (fun c : Fin n → Fin 3 => Finset.univ.filter (fun i => c i = 0) = I),
          (∏ i : Fin n, w (c i)) * F (Finset.univ.filter fun i => c i = 0).card) =
        w₀ ^ I.card * (w₁ + w₂) ^ (n - I.card) * F I.card := by
    intro I
    let φ : ({i : Fin n // i ∉ I} → Bool) → (Fin n → Fin 3) := fun d i =>
      if hi : i ∈ I then 0 else if d ⟨i, hi⟩ then 1 else 2
    have hbij : (∑ c ∈ Finset.univ.filter (fun c : Fin n → Fin 3 => Finset.univ.filter (fun i => c i = 0) = I),
          (∏ i : Fin n, w (c i)) * F (Finset.univ.filter fun i => c i = 0).card) =
        ∑ d : {i : Fin n // i ∉ I} → Bool, (∏ i : Fin n, w (φ d i)) * F I.card := by
      symm
      refine Finset.sum_bij (fun d _ => φ d) ?_ ?_ ?_ ?_
      · intro d _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
        by_cases hi : i ∈ I
        · simp [hi]
        · rw [dif_neg hi]
          simp only [hi, iff_false]
          cases d ⟨i, hi⟩ <;> decide
      · intro d₁ _ d₂ _ hEq
        funext ⟨i, hi⟩
        have h := congrFun hEq i
        simp only [φ, dif_neg hi] at h
        cases h1 : d₁ ⟨i, hi⟩ <;> cases h2 : d₂ ⟨i, hi⟩ <;> simp [h1, h2] at h ⊢
      · intro c hc
        have hIc : Finset.univ.filter (fun i => c i = 0) = I := (Finset.mem_filter.mp hc).2
        refine ⟨fun ⟨i, _⟩ => decide (c i = 1), Finset.mem_univ _, ?_⟩
        funext i
        simp only [φ]
        by_cases hi : i ∈ I
        · simp only [dif_pos hi]
          have hi' : i ∈ Finset.univ.filter (fun i => c i = 0) := by rwa [hIc]
          exact (Finset.mem_filter.mp hi').2.symm
        · simp only [dif_neg hi]
          have hc0 : c i ≠ 0 := by
            intro h0
            exact hi (hIc ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
          have hval : (c i).val = 1 ∨ (c i).val = 2 := by
            have hlt := (c i).isLt
            have hne0 : (c i).val ≠ 0 := fun h => hc0 (Fin.ext h)
            omega
          rcases hval with h1 | h2
          · have : c i = 1 := Fin.ext h1; simp [this]
          · have : c i = 2 := Fin.ext h2; simp [this]
      · intro d _
        have hId : Finset.univ.filter (fun i => φ d i = 0) = I := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
          by_cases hi : i ∈ I
          · simp [hi]
          · rw [dif_neg hi]
            simp only [hi, iff_false]
            cases d ⟨i, hi⟩ <;> decide
        rw [hId]
    rw [hbij, ← Finset.sum_mul]
    congr 1
    have hprod : ∀ d : {i : Fin n // i ∉ I} → Bool,
        (∏ i : Fin n, w (φ d i)) =
          w₀ ^ I.card * ∏ i : {i : Fin n // i ∉ I}, (if d i then w₁ else w₂) := by
      intro d
      rw [← Finset.prod_mul_prod_compl I]
      congr 1
      · calc ∏ i ∈ I, w (φ d i) = ∏ _i ∈ I, w₀ := by
              refine Finset.prod_congr rfl fun i hi => ?_
              simp [φ, hi, w]
          _ = w₀ ^ I.card := Finset.prod_const w₀
      · symm
        refine Finset.prod_bij (fun (i : {i : Fin n // i ∉ I}) _ => i.1)
          (fun i _ => Finset.mem_compl.mpr i.2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun i hi => ⟨⟨i, Finset.mem_compl.mp hi⟩, Finset.mem_univ _, rfl⟩)
          (fun ⟨i, hi⟩ _ => ?_)
        simp only [φ, dif_neg hi]
        cases d ⟨i, hi⟩ <;> simp [w]
    simp_rw [hprod]
    rw [← Finset.mul_sum]
    congr 1
    have hbool : (∑ d : {i : Fin n // i ∉ I} → Bool, ∏ i : {i : Fin n // i ∉ I}, (if d i then w₁ else w₂)) =
        ∏ _i : {i : Fin n // i ∉ I}, ∑ b : Bool, (if b then w₁ else w₂) := by
      exact (Fintype.prod_sum (fun (_ : {i : Fin n // i ∉ I}) (b : Bool) => if b then w₁ else w₂)).symm
    rw [hbool]
    have hsum_bool : (∑ b : Bool, (if b then w₁ else w₂)) = w₁ + w₂ := by
      simp
    simp_rw [hsum_bool]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe]
  simp_rw [hfiber]
  have h2 : (∑ I : Finset (Fin n), w₀ ^ I.card * (w₁ + w₂) ^ (n - I.card) * F I.card) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => I.card = k),
          w₀ ^ I.card * (w₁ + w₂) ^ (n - I.card) * F I.card := by
    rw [Finset.sum_fiberwise_of_maps_to]
    intro I _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact le_trans (Finset.card_le_univ I) (by simp)
  rw [h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => I.card = k),
      w₀ ^ I.card * (w₁ + w₂) ^ (n - I.card) * F I.card) =
      ∑ _I ∈ Finset.univ.filter (fun I : Finset (Fin n) => I.card = k),
        w₀ ^ k * (w₁ + w₂) ^ (n - k) * F k :=
    Finset.sum_congr rfl fun I hI => by rw [(Finset.mem_filter.mp hI).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun I : Finset (Fin n) => I.card = k)).card = n.choose k := by
    have heq : Finset.univ.filter (fun I : Finset (Fin n) => I.card = k) =
        (Finset.univ : Finset (Fin n)).powersetCard k := by
      ext I; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  ring

lemma sum_color1_eq_binomial (n : ℕ) (w₀ w₁ w₂ : ℝ) (F : ℕ → ℝ) :
    (∑ c : Fin n → Fin 3,
        (∏ i : Fin n, match c i with | 0 => w₀ | 1 => w₁ | 2 => w₂) *
          F (Finset.univ.filter fun i => c i = 1).card) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * w₁ ^ k * (w₀ + w₂) ^ (n - k) * F k := by
  classical
  let sw : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  let e : (Fin n → Fin 3) ≃ (Fin n → Fin 3) :=
    { toFun := fun c i => sw (c i)
      invFun := fun c i => sw (c i)
      left_inv := fun c => funext fun i => Equiv.swap_apply_self _ _ _
      right_inv := fun c => funext fun i => Equiv.swap_apply_self _ _ _ }
  rw [← Equiv.sum_comp e]
  rw [← sum_color_eq_binomial n w₁ w₀ w₂ F]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hfin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := fun j => by
    have hlt := j.isLt
    have hcases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hcases with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have hsw2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rcases hfin3 (c i) with h | h | h <;> simp [e, sw, h, hsw2]
  · congr 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, sw]
    rcases hfin3 (c i) with h | h | h <;> simp [h, hsw2]

section BezierSuperadd

variable {α : ℝ}

def q₁ (α : ℝ) : ℝ × ℝ := (α, 0)
def q₂ (α : ℝ) : ℝ × ℝ := (1, α)
def Bpt (α : ℝ) : ℝ × ℝ := (2 * α - α ^ 2, α ^ 2)

lemma bezier_affineEquiv1 {α : ℝ} (hα0 : 0 < α) :
    ∃ Φ₁ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ),
      (∀ z, Φ₁ z = (α * z.1 + α * (1 - α) * z.2, α ^ 2 * z.2)) ∧
      Φ₁ p₀ = p₀ ∧ Φ₁ q₀ = q₁ α ∧ Φ₁ r₀ = Bpt α ∧
      LinearMap.det Φ₁.linear.toLinearMap = α ^ 3 := by
  have hdet : α * α ^ 2 - α * (1 - α) * 0 ≠ 0 := by simp only [mul_zero, sub_zero]; positivity
  obtain ⟨L, hL, hLdet⟩ := linearEquiv_of_det_ne_zero (a := α) (b := α * (1 - α)) (c := 0) (d := α ^ 2) hdet
  let Φ₁ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) := L.toAffineEquiv
  refine ⟨Φ₁, fun z => by simpa [Φ₁] using hL z, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [Φ₁, hL, p₀]
  · ext <;> simp [Φ₁, hL, q₀, q₁]
  · ext
    · simp [Φ₁, hL, r₀, Bpt]; ring
    · simp [Φ₁, hL, r₀, Bpt]
  · change LinearMap.det L.toLinearMap = α ^ 3
    rw [hLdet]; ring

lemma bezier_affineEquiv2 {α : ℝ} (hα1 : α < 1) :
    ∃ Φ₂ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ),
      (∀ z, Φ₂ z = (2 * α - α ^ 2 + (1 - α) ^ 2 * z.1,
        α ^ 2 + α * (1 - α) * z.1 + (1 - α) * z.2)) ∧
      Φ₂ p₀ = Bpt α ∧ Φ₂ q₀ = q₂ α ∧ Φ₂ r₀ = r₀ ∧
      LinearMap.det Φ₂.linear.toLinearMap = (1 - α) ^ 3 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hdet : (1 - α) ^ 2 * (1 - α) - 0 * (α * (1 - α)) ≠ 0 := by
    simp only [zero_mul, sub_zero]; positivity
  obtain ⟨L, hL, hLdet⟩ := linearEquiv_of_det_ne_zero
    (a := (1 - α) ^ 2) (b := 0) (c := α * (1 - α)) (d := 1 - α) hdet
  let Φ₂ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
    { toFun := fun z => L z + Bpt α
      invFun := fun w => L.symm (w - Bpt α)
      left_inv := fun z => by simp
      right_inv := fun w => by simp
      linear := L
      map_vadd' := fun z v => by
        show L (v + z) + Bpt α = L v + (L z + Bpt α)
        rw [map_add]; abel }
  refine ⟨Φ₂, fun z => by ext <;> simp [Φ₂, hL, Bpt] <;> ring, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [Φ₂, hL, p₀, Bpt]
  · ext <;> simp [Φ₂, hL, q₀, q₂, Bpt] <;> ring
  · ext <;> simp [Φ₂, hL, r₀, Bpt] <;> ring
  · calc LinearMap.det Φ₂.linear.toLinearMap = (1 - α) ^ 2 * (1 - α) - 0 * (α * (1 - α)) := hLdet
      _ = (1 - α) ^ 3 := by ring

lemma isConvexChain_union_of_bezier {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Φ₁ Φ₂ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)}
    (hΦ₁ : ∀ z, Φ₁ z = (α * z.1 + α * (1 - α) * z.2, α ^ 2 * z.2))
    (hΦ₂ : ∀ z, Φ₂ z = (2 * α - α ^ 2 + (1 - α) ^ 2 * z.1,
      α ^ 2 + α * (1 - α) * z.1 + (1 - α) * z.2))
    {Y₁ Y₂ : Finset (ℝ × ℝ)}
    (hY₁sub : ∀ z ∈ Y₁, z ∈ Φ₁ '' U₀) (hY₂sub : ∀ w ∈ Y₂, w ∈ Φ₂ '' U₀)
    (hch₁ : IsConvexChain p₀ (Bpt α) Y₁) (hch₂ : IsConvexChain (Bpt α) r₀ Y₂) :
    Disjoint Y₁ Y₂ ∧ IsConvexChain p₀ r₀ (Y₁ ∪ Y₂) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hU₁_prop : ∀ z ∈ Φ₁ '' U₀, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < (Bpt α).1 ∧ z.1 < 1 := by
    rintro z ⟨⟨x, y⟩, ⟨hy0, hyx, hx1⟩, rfl⟩
    dsimp only at hy0 hyx hx1
    rw [hΦ₁]
    dsimp only [Bpt]
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · have : α * x + α * (1 - α) * y - α ^ 2 * y = α * (x - y) + 2 * α * (1 - α) * y := by ring
      have h1 : 0 < α * (x - y) := by nlinarith
      have h2 : 0 < 2 * α * (1 - α) * y := by positivity
      linarith
    · have : 2 * α - α ^ 2 - (α * x + α * (1 - α) * y) = α * (1 - x) + α * (1 - α) * (1 - y) := by ring
      have h1 : 0 < α * (1 - x) := by nlinarith
      have h2 : 0 < α * (1 - α) * (1 - y) := by nlinarith [mul_pos hα0 h1α]
      linarith
    · have : 1 - (2 * α - α ^ 2) = (1 - α) ^ 2 := by ring
      have : 2 * α - α ^ 2 - (α * x + α * (1 - α) * y) = α * (1 - x) + α * (1 - α) * (1 - y) := by ring
      have h1 : 0 < α * (1 - x) := by nlinarith
      have h2 : 0 < α * (1 - α) * (1 - y) := by nlinarith [mul_pos hα0 h1α]
      nlinarith [sq_nonneg (1 - α)]
  have hU₂_prop : ∀ w ∈ Φ₂ '' U₀, 0 < w.2 ∧ w.2 < w.1 ∧ (Bpt α).1 < w.1 ∧ w.1 < 1 := by
    rintro w ⟨⟨x, y⟩, ⟨hy0, hyx, hx1⟩, rfl⟩
    dsimp only at hy0 hyx hx1
    have hx0 : 0 < x := hy0.trans hyx
    rw [hΦ₂]
    dsimp only [Bpt]
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · have : (2 * α - α ^ 2 + (1 - α) ^ 2 * x) - (α ^ 2 + α * (1 - α) * x + (1 - α) * y) =
          (1 - α) * (2 * α * (1 - x) + (x - y)) := by ring
      have h1 : 0 < 2 * α * (1 - x) := by nlinarith
      have h2 : 0 < (1 - α) * (2 * α * (1 - x) + (x - y)) := mul_pos h1α (by linarith)
      linarith
    · have : 0 < (1 - α) ^ 2 * x := by positivity
      linarith
    · have : 1 - (2 * α - α ^ 2 + (1 - α) ^ 2 * x) = (1 - α) ^ 2 * (1 - x) := by ring
      have : 0 < (1 - α) ^ 2 * (1 - x) := mul_pos (sq_pos_of_pos h1α) (by linarith)
      linarith
  have hdisj : Disjoint Y₁ Y₂ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hlt := (hU₁_prop z (hY₁sub z hz1)).2.2.1
    have hgt := (hU₂_prop z (hY₂sub z hz2)).2.2.1
    linarith
  refine ⟨hdisj, ?_⟩
  have hp0r0 : p₀ ≠ r₀ := by intro h; exact zero_ne_one (congrArg Prod.fst h)
  have hp0Y : p₀ ∉ Y₁ ∪ Y₂ := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · linarith [(hU₁_prop p₀ (hY₁sub p₀ h1)).1, show p₀.2 = 0 from rfl]
    · linarith [(hU₂_prop p₀ (hY₂sub p₀ h2)).1, show p₀.2 = 0 from rfl]
  have hr0Y : r₀ ∉ Y₁ ∪ Y₂ := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · linarith [(hU₁_prop r₀ (hY₁sub r₀ h1)).2.2.2, show r₀.1 = 1 from rfl]
    · linarith [(hU₂_prop r₀ (hY₂sub r₀ h2)).2.2.2, show r₀.1 = 1 from rfl]
  refine ⟨hp0r0, hp0Y, hr0Y, ?_⟩
  intro z hz
  simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_union] at hz
  rcases hz with rfl | rfl | hz1 | hz2
  · -- Case 1: z = p₀
    refine not_mem_convexHull_of_linear_sep 0 (-1) fun w hw => ?_
    rcases hw with ⟨hwS, hwne⟩
    simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_union] at hwS
    rcases hwS with rfl | rfl | hw1 | hw2
    · exact absurd rfl hwne
    · simp [p₀, r₀]
    · have := (hU₁_prop w (hY₁sub w hw1)).1
      simp [p₀]; linarith
    · have := (hU₂_prop w (hY₂sub w hw2)).1
      simp [p₀]; linarith
  · -- Case 2: z = r₀
    refine not_mem_convexHull_of_linear_sep 1 0 fun w hw => ?_
    rcases hw with ⟨hwS, hwne⟩
    simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_union] at hwS
    rcases hwS with rfl | rfl | hw1 | hw2
    · simp [p₀, r₀]
    · exact absurd rfl hwne
    · have := (hU₁_prop w (hY₁sub w hw1)).2.2.2
      simp [r₀]; linarith
    · have := (hU₂_prop w (hY₂sub w hw2)).2.2.2
      simp [r₀]; linarith
  · -- Case 3: z ∈ Y₁
    classical
    let F₁ : Finset (ℝ × ℝ) := (insert p₀ (insert (Bpt α) Y₁)).erase z
    have hF₁eq : (F₁ : Set (ℝ × ℝ)) = insert p₀ (insert (Bpt α) (Y₁ : Set (ℝ × ℝ))) \ {z} := by
      ext w; simp [F₁]
    have hz1_not : z ∉ convexHull ℝ (F₁ : Set (ℝ × ℝ)) := by
      rw [hF₁eq]
      exact hch₁.2.2.2 z (Or.inr (Or.inr (Finset.mem_coe.mpr hz1)))
    obtain ⟨c₁, c₂, hsep⟩ := exists_linear_sep_finset hz1_not
    rcases hY₁sub z hz1 with ⟨⟨x, y⟩, ⟨hy0, hyx, hx1⟩, rfl⟩
    dsimp only at hy0 hyx hx1
    have hx0 : 0 < x := hy0.trans hyx
    have hz_eq := hΦ₁ (x, y)
    have hp0F : p₀ ∈ F₁ := Finset.mem_erase.mpr
      ⟨fun h => by linarith [(hU₁_prop p₀ (h ▸ hY₁sub _ hz1)).1, show p₀.2 = 0 from rfl],
        Finset.mem_insert_self _ _⟩
    have hBF : Bpt α ∈ F₁ := Finset.mem_erase.mpr
      ⟨fun h => by linarith [(hU₁_prop (Bpt α) (h ▸ hY₁sub _ hz1)).2.2.1],
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    have hlt_p0 : 0 < c₁ * (Φ₁ (x, y)).1 + c₂ * (Φ₁ (x, y)).2 := by
      simpa [p₀] using hsep p₀ hp0F
    have hlt_B : c₁ * (Bpt α).1 + c₂ * (Bpt α).2 < c₁ * (Φ₁ (x, y)).1 + c₂ * (Φ₁ (x, y)).2 :=
      hsep (Bpt α) hBF
    rw [hz_eq] at hlt_p0 hlt_B
    dsimp only [Bpt] at hlt_B
    have hA : 0 < α * x + α * (1 - α) * y := by positivity
    have hB : 0 < α * (1 - x) + α * (1 - α) * (1 - y) := by
      have h1 : 0 < α * (1 - x) := mul_pos hα0 (by linarith)
      have h2 : 0 < α * (1 - α) * (1 - y) := mul_pos (mul_pos hα0 h1α) (by linarith)
      linarith
    have hc₂_neg : c₂ < 0 := by
      have hstep1 : c₁ * (α * x + α * (1 - α) * y) + c₂ * (α ^ 2 * y) > 0 := hlt_p0
      have hstep2 : c₁ * (α * (1 - x) + α * (1 - α) * (1 - y)) + c₂ * (α ^ 2 * (1 - y)) < 0 := by
        linarith
      have h1 : (α * (1 - x) + α * (1 - α) * (1 - y)) *
          (c₁ * (α * x + α * (1 - α) * y) + c₂ * (α ^ 2 * y)) > 0 := mul_pos hB hstep1
      have h2 : (α * x + α * (1 - α) * y) *
          (c₁ * (α * (1 - x) + α * (1 - α) * (1 - y)) + c₂ * (α ^ 2 * (1 - y))) < 0 :=
        mul_neg_of_pos_of_neg hA hstep2
      have hpos : 0 < α ^ 3 * (x - y) := mul_pos (by positivity) (by linarith)
      nlinarith
    have hc₁_pos : 0 < c₁ := by
      have hneg : c₂ * (α ^ 2 * y) < 0 := mul_neg_of_neg_of_pos hc₂_neg (by positivity)
      have : 0 < c₁ * (α * x + α * (1 - α) * y) := by linarith
      nlinarith
    have hD_lt : c₁ * (1 - α) + c₂ * α < 0 := by
      have hterm : α * (1 - y) * (c₁ * (1 - α) + c₂ * α) < -(c₁ * α * (1 - x)) := by nlinarith
      have hpos1 : 0 < c₁ * α * (1 - x) := mul_pos (mul_pos hc₁_pos hα0) (by linarith)
      have hpos2 : 0 < α * (1 - y) := mul_pos hα0 (by linarith)
      nlinarith
    have hT₂_le : ∀ u v : ℝ, 0 ≤ v → v ≤ u → u ≤ 1 →
        c₁ * (Φ₂ (u, v)).1 + c₂ * (Φ₂ (u, v)).2 ≤ c₁ * (Bpt α).1 + c₂ * (Bpt α).2 := by
      intro u v hv0 hvu hu1
      rw [hΦ₂]
      dsimp only [Bpt]
      have hu0 : 0 ≤ u := hv0.trans hvu
      have h1 : (1 - α) * u * (c₁ * (1 - α) + c₂ * α) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1α.le hu0) hD_lt.le
      have h2 : c₂ * (1 - α) * v ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc₂_neg.le h1α.le) hv0
      linarith
    refine not_mem_convexHull_of_linear_sep c₁ c₂ fun w hw => ?_
    rcases hw with ⟨hwS, hwne⟩
    simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_union] at hwS
    rcases hwS with rfl | rfl | hw1 | hw2
    · exact hsep p₀ hp0F
    · have hr₂ : r₀ = Φ₂ (1, 1) := by ext <;> rw [hΦ₂] <;> simp [r₀] <;> ring
      rw [hr₂]
      exact lt_of_le_of_lt (hT₂_le 1 1 (by norm_num) (by norm_num) (by norm_num)) (hsep (Bpt α) hBF)
    · exact hsep w (Finset.mem_erase.mpr ⟨hwne, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw1)⟩)
    · rcases hY₂sub w hw2 with ⟨⟨u, v⟩, ⟨hv0, hvu, hu1⟩, rfl⟩
      exact lt_of_le_of_lt (hT₂_le u v hv0.le hvu.le hu1.le) (hsep (Bpt α) hBF)
  · -- Case 4: z ∈ Y₂
    classical
    let F₂ : Finset (ℝ × ℝ) := (insert (Bpt α) (insert r₀ Y₂)).erase z
    have hF₂eq : (F₂ : Set (ℝ × ℝ)) = insert (Bpt α) (insert r₀ (Y₂ : Set (ℝ × ℝ))) \ {z} := by
      ext w; simp [F₂]
    have hz2_not : z ∉ convexHull ℝ (F₂ : Set (ℝ × ℝ)) := by
      rw [hF₂eq]
      exact hch₂.2.2.2 z (Or.inr (Or.inr (Finset.mem_coe.mpr hz2)))
    obtain ⟨c₁, c₂, hsep⟩ := exists_linear_sep_finset hz2_not
    rcases hY₂sub z hz2 with ⟨⟨x, y⟩, ⟨hy0, hyx, hx1⟩, rfl⟩
    dsimp only at hy0 hyx hx1
    have hz_eq := hΦ₂ (x, y)
    have hBF : Bpt α ∈ F₂ := Finset.mem_erase.mpr
      ⟨fun h => by linarith [(hU₂_prop (Bpt α) (h ▸ hY₂sub _ hz2)).2.2.1],
        Finset.mem_insert_self _ _⟩
    have hr0F : r₀ ∈ F₂ := Finset.mem_erase.mpr
      ⟨fun h => by linarith [(hU₂_prop r₀ (h ▸ hY₂sub _ hz2)).2.2.2, show r₀.1 = 1 from rfl],
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    have hlt_B : c₁ * (Bpt α).1 + c₂ * (Bpt α).2 < c₁ * (Φ₂ (x, y)).1 + c₂ * (Φ₂ (x, y)).2 :=
      hsep (Bpt α) hBF
    have hlt_r0 : c₁ * r₀.1 + c₂ * r₀.2 < c₁ * (Φ₂ (x, y)).1 + c₂ * (Φ₂ (x, y)).2 :=
      hsep r₀ hr0F
    rw [hz_eq] at hlt_B hlt_r0
    dsimp only [Bpt, r₀] at hlt_B hlt_r0
    let D := c₁ * (1 - α) + c₂ * α
    have hstep1 : x * D + y * c₂ > 0 := by
      have hmul : (1 - α) * (x * D + y * c₂) > 0 := by dsimp [D]; linarith
      nlinarith
    have hstep2 : (1 - x) * D + (1 - y) * c₂ < 0 := by
      have hmul : (1 - α) * ((1 - x) * D + (1 - y) * c₂) < 0 := by dsimp [D]; linarith
      nlinarith
    have hD_pos : 0 < D := by
      have h1 : (1 - y) * (x * D + y * c₂) > 0 := mul_pos (by linarith) hstep1
      have h2 : y * ((1 - x) * D + (1 - y) * c₂) < 0 := mul_neg_of_pos_of_neg hy0 hstep2
      nlinarith
    have hc₂_neg : c₂ < 0 := by
      have : (1 - y) * c₂ < -((1 - x) * D) := by linarith
      have : 0 < (1 - x) * D := mul_pos (by linarith) hD_pos
      nlinarith
    have hc₁_pos : 0 < c₁ := by
      have : c₁ * (1 - α) = D - c₂ * α := by dsimp [D]; ring
      nlinarith
    have hT₁_le : ∀ u v : ℝ, 0 ≤ v → v ≤ u → u ≤ 1 →
        c₁ * (Φ₁ (u, v)).1 + c₂ * (Φ₁ (u, v)).2 ≤ c₁ * (Bpt α).1 + c₂ * (Bpt α).2 := by
      intro u v hv0 hvu hu1
      rw [hΦ₁]
      dsimp only [Bpt]
      have h1 : 0 ≤ c₁ * α * (1 - u) := mul_nonneg (mul_nonneg hc₁_pos.le hα0.le) (by linarith)
      have h2 : 0 ≤ α * (1 - v) * D := mul_nonneg (mul_nonneg hα0.le (by linarith)) hD_pos.le
      have hdiff : c₁ * (2 * α - α ^ 2) + c₂ * α ^ 2 -
          (c₁ * (α * u + α * (1 - α) * v) + c₂ * (α ^ 2 * v)) =
          c₁ * α * (1 - u) + α * (1 - v) * D := by dsimp [D]; ring
      linarith
    refine not_mem_convexHull_of_linear_sep c₁ c₂ fun w hw => ?_
    rcases hw with ⟨hwS, hwne⟩
    simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_union] at hwS
    rcases hwS with rfl | rfl | hw1 | hw2
    · have hp₁ : p₀ = Φ₁ (0, 0) := by ext <;> rw [hΦ₁] <;> simp [p₀]
      rw [hp₁]
      exact lt_of_le_of_lt (hT₁_le 0 0 le_rfl le_rfl (by norm_num)) (hsep (Bpt α) hBF)
    · exact hsep r₀ hr0F
    · rcases hY₁sub w hw1 with ⟨⟨u, v⟩, ⟨hv0, hvu, hu1⟩, rfl⟩
      exact lt_of_le_of_lt (hT₁_le u v hv0.le hvu.le hu1.le) (hsep (Bpt α) hBF)
    · exact hsep w (Finset.mem_erase.mpr ⟨hwne, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw2)⟩)

lemma a_bezier_binomial_lower_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (α ^ 3) ^ k * (1 - α ^ 3) ^ (n - k) * a k) +
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((1 - α) ^ 3) ^ k * (1 - (1 - α) ^ 3) ^ (n - k) * a k) ≤ a n := by
  classical
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  obtain ⟨Φ₁, hΦ₁, hΦ₁p, hΦ₁q, hΦ₁r, hΦ₁det⟩ := bezier_affineEquiv1 hα0
  obtain ⟨Φ₂, hΦ₂, hΦ₂p, hΦ₂q, hΦ₂r, hΦ₂det⟩ := bezier_affineEquiv2 hα1
  let T₁ := triangle p₀ (q₁ α) (Bpt α)
  let T₂ := triangle (Bpt α) (q₂ α) r₀
  let U₁ := Φ₁ '' U₀
  let U₂ := Φ₂ '' U₀
  let U₃ := T₀ \ (U₁ ∪ U₂)
  have hT₁eq : T₁ = Φ₁ '' T₀ := by
    dsimp only [T₁, T₀, triangle]
    change convexHull ℝ {p₀, q₁ α, Bpt α} = ⇑Φ₁.toAffineMap '' convexHull ℝ {p₀, q₀, r₀}
    rw [AffineMap.image_convexHull Φ₁.toAffineMap]
    simp [Set.image_insert_eq, hΦ₁p, hΦ₁q, hΦ₁r]
  have hT₂eq : T₂ = Φ₂ '' T₀ := by
    dsimp only [T₂, T₀, triangle]
    change convexHull ℝ {Bpt α, q₂ α, r₀} = ⇑Φ₂.toAffineMap '' convexHull ℝ {p₀, q₀, r₀}
    rw [AffineMap.image_convexHull Φ₂.toAffineMap]
    simp [Set.image_insert_eq, hΦ₂p, hΦ₂q, hΦ₂r]
  have hU₁subT₁ : U₁ ⊆ T₁ := by rw [hT₁eq]; exact Set.image_mono U₀_subset_T₀
  have hU₂subT₂ : U₂ ⊆ T₂ := by rw [hT₂eq]; exact Set.image_mono U₀_subset_T₀
  have hU₁subT₀ : U₁ ⊆ T₀ := by
    rintro z ⟨⟨x, y⟩, ⟨hy0, hyx, hx1⟩, rfl⟩
    dsimp only at hy0 hyx hx1
    rw [hΦ₁, mem_T₀_iff]
    dsimp only
    refine ⟨by positivity, ?_, ?_⟩
    · have : α * x + α * (1 - α) * y - α ^ 2 * y = α * (x - y) + 2 * α * (1 - α) * y := by ring
      have h1 : 0 < α * (x - y) := by nlinarith
      have h2 : 0 < 2 * α * (1 - α) * y := by positivity
      linarith
    · have : 1 - (α * x + α * (1 - α) * y) = (1 - α) ^ 2 + α * (1 - x) + α * (1 - α) * (1 - y) := by ring
      have h1 : 0 < α * (1 - x) := by nlinarith
      have h2 : 0 < α * (1 - α) * (1 - y) := mul_pos (mul_pos hα0 h1α) (by linarith)
      nlinarith [sq_nonneg (1 - α)]
  have hU₂subT₀ : U₂ ⊆ T₀ := by
    rintro w ⟨⟨x, y⟩, ⟨hy0, hyx, hx1⟩, rfl⟩
    dsimp only at hy0 hyx hx1
    have hx0 : 0 < x := hy0.trans hyx
    rw [hΦ₂, mem_T₀_iff]
    dsimp only
    refine ⟨by positivity, ?_, ?_⟩
    · have : (2 * α - α ^ 2 + (1 - α) ^ 2 * x) - (α ^ 2 + α * (1 - α) * x + (1 - α) * y) =
          (1 - α) * (2 * α * (1 - x) + (x - y)) := by ring
      have h1 : 0 < 2 * α * (1 - x) := by nlinarith
      have h2 : 0 < (1 - α) * (2 * α * (1 - x) + (x - y)) := mul_pos h1α (by linarith)
      linarith
    · have : 1 - (2 * α - α ^ 2 + (1 - α) ^ 2 * x) = (1 - α) ^ 2 * (1 - x) := by ring
      have : 0 < (1 - α) ^ 2 * (1 - x) := mul_pos (sq_pos_of_pos h1α) (by linarith)
      linarith
  have hdisj12 : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    rintro z ⟨⟨x₁, y₁⟩, ⟨hy1, hyx1, hx1⟩, rfl⟩ ⟨⟨x₂, y₂⟩, ⟨hy2, hyx2, hx2⟩, hEq⟩
    dsimp only at hy1 hyx1 hx1 hy2 hyx2 hx2
    have hfst := congrArg Prod.fst hEq
    rw [hΦ₁, hΦ₂] at hfst
    dsimp only at hfst
    have h1 : α * x₁ + α * (1 - α) * y₁ < 2 * α - α ^ 2 := by
      have : 2 * α - α ^ 2 - (α * x₁ + α * (1 - α) * y₁) = α * (1 - x₁) + α * (1 - α) * (1 - y₁) := by ring
      have ha : 0 < α * (1 - x₁) := mul_pos hα0 (by linarith)
      have hb : 0 < α * (1 - α) * (1 - y₁) := mul_pos (mul_pos hα0 h1α) (by linarith)
      linarith
    have h2 : 2 * α - α ^ 2 < 2 * α - α ^ 2 + (1 - α) ^ 2 * x₂ := by
      have : 0 < (1 - α) ^ 2 * x₂ := mul_pos (sq_pos_of_pos h1α) (hy2.trans hyx2)
      linarith
    linarith
  have hcont_symm : ∀ Φ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ), Continuous (Φ.symm : (ℝ × ℝ) → (ℝ × ℝ)) := fun Φ => by
    rw [affineEquiv_eq_add_linear Φ.symm]
    exact (continuous_id.add continuous_const).comp Φ.symm.linear.toLinearMap.continuous_of_finiteDimensional
  have hU₁meas : MeasurableSet U₁ := by
    have : U₁ = Φ₁.symm ⁻¹' U₀ := by
      ext z; simp only [U₁, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa using hw
      · intro h; exact ⟨Φ₁.symm z, h, by simp⟩
    rw [this]
    exact (isOpen_U₀.preimage (hcont_symm Φ₁)).measurableSet
  have hU₂meas : MeasurableSet U₂ := by
    have : U₂ = Φ₂.symm ⁻¹' U₀ := by
      ext z; simp only [U₂, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa using hw
      · intro h; exact ⟨Φ₂.symm z, h, by simp⟩
    rw [this]
    exact (isOpen_U₀.preimage (hcont_symm Φ₂)).measurableSet
  have hU₃meas : MeasurableSet U₃ := measurableSet_T₀.diff (hU₁meas.union hU₂meas)
  have hvolT₁ : volume T₁ = ENNReal.ofReal (α ^ 3) * volume T₀ := by
    rw [hT₁eq, volume_image_affineEquiv, hΦ₁det, abs_of_pos (by positivity)]
  have hvolT₂ : volume T₂ = ENNReal.ofReal ((1 - α) ^ 3) * volume T₀ := by
    rw [hT₂eq, volume_image_affineEquiv, hΦ₂det, abs_of_pos (by positivity)]
  have hvolU₁ : volume U₁ = ENNReal.ofReal (α ^ 3) * volume T₀ := by
    rw [volume_image_affineEquiv, hΦ₁det, abs_of_pos (by positivity), volume_U₀, volume_T₀]
  have hvolU₂ : volume U₂ = ENNReal.ofReal ((1 - α) ^ 3) * volume T₀ := by
    rw [volume_image_affineEquiv, hΦ₂det, abs_of_pos (by positivity), volume_U₀, volume_T₀]
  have hnull1 : volume (T₁ \ U₁) = 0 := by
    have hdiff : T₁ \ U₁ = Φ₁ '' (T₀ \ U₀) := by
      rw [hT₁eq, Set.image_sdiff Φ₁.injective]
    rw [hdiff, volume_image_affineEquiv, volume_T₀_diff_U₀, mul_zero]
  have hnull2 : volume (T₂ \ U₂) = 0 := by
    have hdiff : T₂ \ U₂ = Φ₂ '' (T₀ \ U₀) := by
      rw [hT₂eq, Set.image_sdiff Φ₂.injective]
    rw [hdiff, volume_image_affineEquiv, volume_T₀_diff_U₀, mul_zero]
  have hvolU₁_r : (volume U₁).toReal = α ^ 3 * (volume T₀).toReal := by
    rw [hvolU₁, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hvolU₂_r : (volume U₂).toReal = (1 - α) ^ 3 * (volume T₀).toReal := by
    rw [hvolU₂, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hvolU₃_r : (volume U₃).toReal = (1 - α ^ 3 - (1 - α) ^ 3) * (volume T₀).toReal := by
    have hsum : volume U₁ + volume U₂ + volume U₃ = volume T₀ := by
      rw [← measure_union hdisj12 hU₂meas]
      have hunion : (U₁ ∪ U₂) ∪ U₃ = T₀ :=
        Set.union_sdiff_cancel (Set.union_subset hU₁subT₀ hU₂subT₀)
      rw [← measure_union disjoint_sdiff_self_right hU₃meas, hunion]
    have hlt1 : volume U₁ ≠ ⊤ := by rw [hvolU₁]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_T₀_lt_top.ne
    have hlt2 : volume U₂ ≠ ⊤ := by rw [hvolU₂]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_T₀_lt_top.ne
    have hlt3 : volume U₃ ≠ ⊤ := (measure_mono Set.sdiff_subset).trans_lt volume_T₀_lt_top |>.ne
    have hadd : (volume U₁).toReal + (volume U₂).toReal + (volume U₃).toReal = (volume T₀).toReal := by
      rw [← ENNReal.toReal_add hlt1 hlt2, ← ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hlt1, hlt2⟩) hlt3, hsum]
    linarith [hvolU₁_r, hvolU₂_r]
  have hind₁ : AffineIndependent ℝ ![p₀, q₁ α, Bpt α] := by
    refine affineIndependent_of_det_ne_zero ?_
    dsimp [p₀, q₁, Bpt]
    have : (α - 0) * (α ^ 2 - 0) - (2 * α - α ^ 2 - α) * (0 - 0) = α ^ 3 := by ring
    rw [this]; positivity
  have hind₂ : AffineIndependent ℝ ![Bpt α, q₂ α, r₀] := by
    refine affineIndependent_of_det_ne_zero ?_
    dsimp [Bpt, q₂, r₀]
    have : (1 - (2 * α - α ^ 2)) * (1 - α) - (1 - 1) * (α - α ^ 2) = (1 - α) ^ 3 := by ring
    rw [this]; positivity
  have ha₁ : ∀ k : ℕ, ∫ y in Set.pi Set.univ (fun _ : Fin k => U₁), (longestChain p₀ (Bpt α) y : ℝ) =
      (α ^ 3 * (volume T₀).toReal) ^ k * a k := by
    intro k
    rw [setIntegral_congr_set (ae_eq_set_pi_of_subset_null hU₁subT₁ hnull1)]
    have hEq := expectedLongest_eq_canonical hind₁ k
    unfold expectedLongest at hEq
    change _ / ((volume T₁).toReal) ^ k = a k at hEq
    have hv1 : (volume T₁).toReal = α ^ 3 * (volume T₀).toReal := by
      rw [hvolT₁, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hv1pos : 0 < ((volume T₁).toReal) ^ k := by
      rw [hv1, volume_T₀_toReal]; positivity
    rw [div_eq_iff hv1pos.ne'] at hEq
    rw [hEq, hv1, mul_comm]
  have ha₂ : ∀ k : ℕ, ∫ y in Set.pi Set.univ (fun _ : Fin k => U₂), (longestChain (Bpt α) r₀ y : ℝ) =
      ((1 - α) ^ 3 * (volume T₀).toReal) ^ k * a k := by
    intro k
    rw [setIntegral_congr_set (ae_eq_set_pi_of_subset_null hU₂subT₂ hnull2)]
    have hEq := expectedLongest_eq_canonical hind₂ k
    unfold expectedLongest at hEq
    change _ / ((volume T₂).toReal) ^ k = a k at hEq
    have hv2 : (volume T₂).toReal = (1 - α) ^ 3 * (volume T₀).toReal := by
      rw [hvolT₂, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hv2pos : 0 < ((volume T₂).toReal) ^ k := by
      rw [hv2, volume_T₀_toReal]; positivity
    rw [div_eq_iff hv2pos.ne'] at hEq
    rw [hEq, hv2, mul_comm]
  let part : Fin 3 → Set (ℝ × ℝ) := fun j => match j with | 0 => U₁ | 1 => U₂ | 2 => U₃
  have hpart_meas : ∀ j, MeasurableSet (part j) := fun j => by
    fin_cases j
    · exact hU₁meas
    · exact hU₂meas
    · exact hU₃meas
  have hpart_lt : ∀ j, volume (part j) < ⊤ := fun j => by
    fin_cases j
    · exact (measure_mono hU₁subT₀).trans_lt volume_T₀_lt_top
    · exact (measure_mono hU₂subT₀).trans_lt volume_T₀_lt_top
    · exact (measure_mono Set.sdiff_subset).trans_lt volume_T₀_lt_top
  have hpart_disj : Pairwise (fun j₁ j₂ => Disjoint (part j₁) (part j₂)) := by
    intro j₁ j₂ hne
    fin_cases j₁ <;> fin_cases j₂ <;> try exact absurd rfl hne
    · exact hdisj12
    · exact disjoint_sdiff_self_right.mono_left Set.subset_union_left
    · exact hdisj12.symm
    · exact disjoint_sdiff_self_right.mono_left Set.subset_union_right
    · exact (disjoint_sdiff_self_right.mono_left Set.subset_union_left).symm
    · exact (disjoint_sdiff_self_right.mono_left Set.subset_union_right).symm
  let Sc : (Fin n → Fin 3) → Set (Fin n → ℝ × ℝ) := fun c => Set.pi Set.univ (fun i => part (c i))
  have hSc_union : (⋃ c : Fin n → Fin 3, Sc c) = Set.pi Set.univ (fun _ : Fin n => T₀) := by
    ext x
    simp only [Set.mem_iUnion, Sc, Set.mem_univ_pi]
    constructor
    · rintro ⟨c, hc⟩ i
      have hi := hc i
      generalize hci : c i = j at hi
      fin_cases j
      · exact hU₁subT₀ hi
      · exact hU₂subT₀ hi
      · exact hi.1
    · intro hx
      refine ⟨fun i => if x i ∈ U₁ then 0 else if x i ∈ U₂ then 1 else 2, fun i => ?_⟩
      by_cases h1 : x i ∈ U₁
      · simp [h1, part]
      · by_cases h2 : x i ∈ U₂
        · simp [h1, h2, part]
        · simp [h1, h2, part, U₃, hx i]
  have hSc_disj : Pairwise (fun c₁ c₂ : Fin n → Fin 3 => Disjoint (Sc c₁) (Sc c₂)) := by
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have ⟨i, hi⟩ : ∃ i, c₁ i ≠ c₂ i := by
      by_contra h
      push Not at h
      exact hne (funext h)
    exact Set.disjoint_left.mp (hpart_disj hi) (hx1 i trivial) (hx2 i trivial)
  have hSc_meas : ∀ c, MeasurableSet (Sc c) := fun c =>
    MeasurableSet.univ_pi fun i => hpart_meas (c i)
  have hdecomp : ∫ x in Set.pi Set.univ (fun _ : Fin n => T₀), (longestChain p₀ r₀ x : ℝ) =
      ∑ c : Fin n → Fin 3, ∫ x in Sc c, (longestChain p₀ r₀ x : ℝ) := by
    have hbi : (⋃ c ∈ (Finset.univ : Finset (Fin n → Fin 3)), Sc c) = ⋃ c, Sc c := by simp
    rw [← hSc_union, ← hbi]
    have hgen : ∀ S : Finset (Fin n → Fin 3),
        ∫ x in ⋃ c ∈ S, Sc c, (longestChain p₀ r₀ x : ℝ) =
          ∑ c ∈ S, ∫ x in Sc c, (longestChain p₀ r₀ x : ℝ) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert c S hcS ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hcS, ← ih]
        have hdisj_c : Disjoint (Sc c) (⋃ c' ∈ S, Sc c') := by
          rw [Set.disjoint_iUnion_right]
          intro c'
          rw [Set.disjoint_iUnion_right]
          intro hc'
          exact hSc_disj (fun h => hcS (h ▸ hc'))
        have hmeas_S : MeasurableSet (⋃ c' ∈ S, Sc c') :=
          Finset.measurableSet_biUnion S fun c' _ => hSc_meas c'
        have hint_S : IntegrableOn (fun x => (longestChain p₀ r₀ x : ℝ)) (⋃ c' ∈ S, Sc c') volume := by
          refine IntegrableOn.mono_set (integrableOn_longestChain p₀ r₀ fun _ => volume_T₀_lt_top) ?_
          rw [← hSc_union]
          exact Set.iUnion₂_subset fun c' _ => Set.subset_iUnion Sc c'
        exact setIntegral_union hdisj_c hmeas_S
          (integrableOn_longestChain p₀ r₀ fun i => hpart_lt (c i)) hint_S
    exact hgen Finset.univ
  have hterm : ∀ c : Fin n → Fin 3,
      ((volume T₀).toReal) ^ n *
        ((∏ i : Fin n, match c i with | 0 => α ^ 3 | 1 => (1 - α) ^ 3 | 2 => 1 - α ^ 3 - (1 - α) ^ 3) *
          (a (Finset.univ.filter fun i => c i = 0).card +
           a (Finset.univ.filter fun i => c i = 1).card)) ≤
        ∫ x in Sc c, (longestChain p₀ r₀ x : ℝ) := by
    intro c
    let I₁ := Finset.univ.filter fun i : Fin n => c i = 0
    let I₂ := Finset.univ.filter fun i : Fin n => c i = 1
    let e₁ : Fin I₁.card ↪ Fin n :=
      (I₁.orderEmbOfFin rfl).toEmbedding
    let e₂ : Fin I₂.card ↪ Fin n :=
      (I₂.orderEmbOfFin rfl).toEmbedding
    have hI₁img : Finset.univ.image e₁ = I₁ := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, e₁]
      constructor
      · rintro ⟨j, rfl⟩; exact Finset.orderEmbOfFin_mem I₁ rfl j
      · intro hi
        have hi' : i ∈ Set.range (I₁.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hi
        rcases hi' with ⟨j, hj⟩
        exact ⟨j, hj⟩
    have hI₂img : Finset.univ.image e₂ = I₂ := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, e₂]
      constructor
      · rintro ⟨j, rfl⟩; exact Finset.orderEmbOfFin_mem I₂ rfl j
      · intro hi
        have hi' : i ∈ Set.range (I₂.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hi
        rcases hi' with ⟨j, hj⟩
        exact ⟨j, hj⟩
    have hpt : ∀ x ∈ Sc c,
        (longestChain p₀ (Bpt α) (fun j => x (e₁ j)) : ℝ) +
          (longestChain (Bpt α) r₀ (fun j => x (e₂ j)) : ℝ) ≤
        (longestChain p₀ r₀ x : ℝ) := by
      intro x hx
      have hp0B : p₀ ≠ Bpt α := by
        intro h
        have := congrArg Prod.snd h
        dsimp [p₀, Bpt] at this
        nlinarith
      have hBr0 : Bpt α ≠ r₀ := by
        intro h
        have := congrArg Prod.fst h
        dsimp [r₀, Bpt] at this
        nlinarith
      obtain ⟨Y₁, hY₁sub, hY₁ch, hY₁card⟩ := exists_chain_card_eq_longestChain hp0B (fun j => x (e₁ j))
      obtain ⟨Y₂, hY₂sub, hY₂ch, hY₂card⟩ := exists_chain_card_eq_longestChain hBr0 (fun j => x (e₂ j))
      have hY₁U₁ : ∀ z ∈ Y₁, z ∈ U₁ := by
        intro z hz
        rcases Finset.mem_image.mp (hY₁sub hz) with ⟨j, _, rfl⟩
        have hmem : e₁ j ∈ I₁ := Finset.orderEmbOfFin_mem I₁ rfl j
        have hc0 : c (e₁ j) = 0 := (Finset.mem_filter.mp hmem).2
        have := hx (e₁ j) trivial
        simpa [part, hc0] using this
      have hY₂U₂ : ∀ w ∈ Y₂, w ∈ U₂ := by
        intro w hw
        rcases Finset.mem_image.mp (hY₂sub hw) with ⟨j, _, rfl⟩
        have hmem : e₂ j ∈ I₂ := Finset.orderEmbOfFin_mem I₂ rfl j
        have hc1 : c (e₂ j) = 1 := (Finset.mem_filter.mp hmem).2
        have := hx (e₂ j) trivial
        simpa [part, hc1] using this
      obtain ⟨hdisjY, hchU⟩ := isConvexChain_union_of_bezier hα0 hα1 hΦ₁ hΦ₂ hY₁U₁ hY₂U₂ hY₁ch hY₂ch
      have hUsub : Y₁ ∪ Y₂ ⊆ Finset.univ.image x := by
        intro z hz
        rcases Finset.mem_union.mp hz with h1 | h2
        · rcases Finset.mem_image.mp (hY₁sub h1) with ⟨j, _, rfl⟩
          exact Finset.mem_image_of_mem x (Finset.mem_univ _)
        · rcases Finset.mem_image.mp (hY₂sub h2) with ⟨j, _, rfl⟩
          exact Finset.mem_image_of_mem x (Finset.mem_univ _)
      have hnat : longestChain p₀ (Bpt α) (fun j => x (e₁ j)) +
            longestChain (Bpt α) r₀ (fun j => x (e₂ j)) ≤ longestChain p₀ r₀ x := by
        rw [← hY₁card, ← hY₂card, ← Finset.card_union_of_disjoint hdisjY]
        exact card_le_longestChain hUsub hchU
      exact_mod_cast hnat
    have hint1 := integrableOn_longestChain_comp_emb p₀ (Bpt α) e₁ (S := fun i => part (c i))
      fun i => hpart_lt (c i)
    have hint2 := integrableOn_longestChain_comp_emb (Bpt α) r₀ e₂ (S := fun i => part (c i))
      fun i => hpart_lt (c i)
    have hint_le : (∫ x in Sc c, (longestChain p₀ (Bpt α) (fun j => x (e₁ j)) : ℝ)) +
        (∫ x in Sc c, (longestChain (Bpt α) r₀ (fun j => x (e₂ j)) : ℝ)) ≤
        ∫ x in Sc c, (longestChain p₀ r₀ x : ℝ) := by
      rw [← integral_add hint1 hint2]
      exact setIntegral_mono_on (hint1.add hint2)
        (integrableOn_longestChain p₀ r₀ fun i => hpart_lt (c i)) (hSc_meas c) hpt
    have hvol_part : ∀ j : Fin 3, (volume (part j)).toReal =
        (match j with | 0 => α ^ 3 | 1 => (1 - α) ^ 3 | 2 => 1 - α ^ 3 - (1 - α) ^ 3) *
          (volume T₀).toReal := by
      intro j; fin_cases j
      · exact hvolU₁_r
      · exact hvolU₂_r
      · exact hvolU₃_r
    let wc : Fin n → ℝ := fun i =>
      match c i with | 0 => α ^ 3 | 1 => (1 - α) ^ 3 | 2 => 1 - α ^ 3 - (1 - α) ^ 3
    have hs1 : ∫ x in Sc c, (longestChain p₀ (Bpt α) (fun j => x (e₁ j)) : ℝ) =
        ((volume T₀).toReal) ^ n * (∏ i : Fin n, wc i) * a I₁.card := by
      have hsp := setIntegral_pi_comp_emb e₁ (fun i => part (c i))
        (fun y => (longestChain p₀ (Bpt α) y : ℝ))
      have hS1 : (fun j : Fin I₁.card => part (c (e₁ j))) = fun _ => U₁ := by
        funext j
        have hmem : e₁ j ∈ I₁ := Finset.orderEmbOfFin_mem I₁ rfl j
        have hc0 : c (e₁ j) = 0 := (Finset.mem_filter.mp hmem).2
        simp [part, hc0]
      rw [hsp, hI₁img, hS1, ha₁ I₁.card]
      have hprod_I₁ : (∏ i ∈ I₁, (volume (part (c i))).toReal) = (α ^ 3 * (volume T₀).toReal) ^ I₁.card := by
        calc ∏ i ∈ I₁, (volume (part (c i))).toReal
            = ∏ _i ∈ I₁, (α ^ 3 * (volume T₀).toReal) := by
                refine Finset.prod_congr rfl fun i hi => ?_
                have hc0 : c i = 0 := (Finset.mem_filter.mp hi).2
                rw [hvol_part, hc0]
          _ = (α ^ 3 * (volume T₀).toReal) ^ I₁.card := Finset.prod_const _
      have hprod_all : (∏ i ∈ I₁ᶜ, (volume (part (c i))).toReal) * (α ^ 3 * (volume T₀).toReal) ^ I₁.card =
          ((volume T₀).toReal) ^ n * (∏ i : Fin n, wc i) := by
        rw [← hprod_I₁, mul_comm, Finset.prod_mul_prod_compl]
        simp_rw [hvol_part]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
      rw [← mul_assoc, hprod_all]
    have hs2 : ∫ x in Sc c, (longestChain (Bpt α) r₀ (fun j => x (e₂ j)) : ℝ) =
        ((volume T₀).toReal) ^ n * (∏ i : Fin n, wc i) * a I₂.card := by
      have hsp := setIntegral_pi_comp_emb e₂ (fun i => part (c i))
        (fun y => (longestChain (Bpt α) r₀ y : ℝ))
      have hS2 : (fun j : Fin I₂.card => part (c (e₂ j))) = fun _ => U₂ := by
        funext j
        have hmem : e₂ j ∈ I₂ := Finset.orderEmbOfFin_mem I₂ rfl j
        have hc1 : c (e₂ j) = 1 := (Finset.mem_filter.mp hmem).2
        simp [part, hc1]
      rw [hsp, hI₂img, hS2, ha₂ I₂.card]
      have hprod_I₂ : (∏ i ∈ I₂, (volume (part (c i))).toReal) = ((1 - α) ^ 3 * (volume T₀).toReal) ^ I₂.card := by
        calc ∏ i ∈ I₂, (volume (part (c i))).toReal
            = ∏ _i ∈ I₂, ((1 - α) ^ 3 * (volume T₀).toReal) := by
                refine Finset.prod_congr rfl fun i hi => ?_
                have hc1 : c i = 1 := (Finset.mem_filter.mp hi).2
                rw [hvol_part, hc1]
          _ = ((1 - α) ^ 3 * (volume T₀).toReal) ^ I₂.card := Finset.prod_const _
      have hprod_all : (∏ i ∈ I₂ᶜ, (volume (part (c i))).toReal) * ((1 - α) ^ 3 * (volume T₀).toReal) ^ I₂.card =
          ((volume T₀).toReal) ^ n * (∏ i : Fin n, wc i) := by
        rw [← hprod_I₂, mul_comm, Finset.prod_mul_prod_compl]
        simp_rw [hvol_part]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
      rw [← mul_assoc, hprod_all]
    rw [hs1, hs2] at hint_le
    linarith
  have hsum_le : ((volume T₀).toReal) ^ n *
      ((∑ c : Fin n → Fin 3,
          (∏ i : Fin n, match c i with | 0 => α ^ 3 | 1 => (1 - α) ^ 3 | 2 => 1 - α ^ 3 - (1 - α) ^ 3) *
            a (Finset.univ.filter fun i => c i = 0).card) +
       (∑ c : Fin n → Fin 3,
          (∏ i : Fin n, match c i with | 0 => α ^ 3 | 1 => (1 - α) ^ 3 | 2 => 1 - α ^ 3 - (1 - α) ^ 3) *
            a (Finset.univ.filter fun i => c i = 1).card)) ≤
      ∫ x in Set.pi Set.univ (fun _ : Fin n => T₀), (longestChain p₀ r₀ x : ℝ) := by
    rw [hdecomp, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have := hterm c
    linarith
  rw [sum_color_eq_binomial, sum_color1_eq_binomial] at hsum_le
  have hw1 : (1 - α) ^ 3 + (1 - α ^ 3 - (1 - α) ^ 3) = 1 - α ^ 3 := by ring
  have hw2 : α ^ 3 + (1 - α ^ 3 - (1 - α) ^ 3) = 1 - (1 - α) ^ 3 := by ring
  rw [hw1, hw2] at hsum_le
  rw [a_eq]
  have hvpos : 0 < ((volume T₀).toReal) ^ n := by rw [volume_T₀_toReal]; positivity
  rw [le_div_iff₀ hvpos]
  linarith

end BezierSuperadd

lemma g_superadd (t u : ℕ) : g t + g u ≤ g (t + u) := by
  by_cases ht : t = 0
  · subst ht; simp [g_zero]
  by_cases hu : u = 0
  · subst hu; simp [g_zero]
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu)
  let α : ℝ := (t : ℝ) / ((t : ℝ) + (u : ℝ))
  have hα0 : 0 < α := div_pos ht_pos (add_pos ht_pos hu_pos)
  have hα1 : α < 1 := by
    dsimp [α]
    rw [div_lt_one (add_pos ht_pos hu_pos)]
    linarith
  have h1α : 1 - α = (u : ℝ) / ((t : ℝ) + (u : ℝ)) := by
    dsimp [α]
    field_simp [(add_pos ht_pos hu_pos).ne']
    ring
  let Λ : ℝ := ((t + u : ℕ) : ℝ) ^ 3
  have hΛ : 0 ≤ Λ := by positivity
  have hp1_le : α ^ 3 ≤ 1 := pow_le_one₀ hα0.le hα1.le
  have hp2_le : (1 - α) ^ 3 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hα1.le) (by linarith)
  have hmul1 : α ^ 3 * Λ = (t : ℝ) ^ 3 := by
    dsimp [α, Λ]
    push_cast
    field_simp [(add_pos ht_pos hu_pos).ne']
  have hmul2 : (1 - α) ^ 3 * Λ = (u : ℝ) ^ 3 := by
    rw [h1α]
    dsimp [Λ]
    push_cast
    field_simp [(add_pos ht_pos hu_pos).ne']
  have hthin1 := poisson_thinning_identity hΛ (by positivity : 0 ≤ α ^ 3) hp1_le
  have hthin2 := poisson_thinning_identity hΛ (by positivity : 0 ≤ (1 - α) ^ 3) hp2_le
  rw [hmul1] at hthin1
  rw [hmul2] at hthin2
  have hs1 := summable_poisson_thinning hΛ (by positivity : 0 ≤ α ^ 3) hp1_le
  have hs2 := summable_poisson_thinning hΛ (by positivity : 0 ≤ (1 - α) ^ 3) hp2_le
  have hs3 := summable_poiss_mul_a hΛ
  unfold g
  rw [← hthin1, ← hthin2, ← hs1.tsum_add hs2]
  refine (hs1.add hs2).tsum_le_tsum (fun n => ?_) hs3
  have hbn := a_bezier_binomial_lower_bound hα0 hα1 n
  have hpn := poiss_nonneg hΛ n
  nlinarith

/-! ### Section 7: Square-root upper bound and comparison at cubes -/

lemma not_anti_of_chain_in_U₀ {Y : Finset (ℝ × ℝ)}
    (hYU : ∀ z ∈ Y, z ∈ U₀) (hch : IsConvexChain p₀ r₀ Y) :
    ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ¬ (u.1 ≤ v.1 ∧ v.2 ≤ u.2) := by
  intro u hu v hv huv ⟨hxle, hyle⟩
  have huU := hYU u hu
  have hvU := hYU v hv
  dsimp only [U₀, Set.mem_ofPred_eq] at huU hvU
  have hd : 0 < v.1 - v.2 := sub_pos.mpr hvU.2.1
  let d := v.1 - v.2
  let c₃ := (u.1 - u.2) / d
  let c₂ := (v.1 * u.2 - v.2 * u.1) / d
  let c₁ := 1 - c₂ - c₃
  have hc₃ : 0 ≤ c₃ := div_nonneg (by linarith [huU.2.1]) hd.le
  have hc₂ : 0 ≤ c₂ := by
    refine div_nonneg ?_ hd.le
    have : v.1 * u.2 - v.2 * u.1 = (v.1 - u.1) * u.2 + u.1 * (u.2 - v.2) := by ring
    have h1 : 0 ≤ (v.1 - u.1) * u.2 := mul_nonneg (by linarith) huU.1.le
    have h2 : 0 ≤ u.1 * (u.2 - v.2) := mul_nonneg (huU.1.trans huU.2.1).le (by linarith)
    linarith
  have hc₁ : 0 ≤ c₁ := by
    have heq : c₁ = ((v.1 - u.1) * (1 - u.2) + (u.2 - v.2) * (1 - u.1)) / d := by
      dsimp only [c₁, c₂, c₃, d]
      field_simp [hd.ne']
      ring
    rw [heq]
    refine div_nonneg ?_ hd.le
    have h1 : 0 ≤ (v.1 - u.1) * (1 - u.2) := mul_nonneg (by linarith) (by linarith [huU.2.1, huU.2.2])
    have h2 : 0 ≤ (u.2 - v.2) * (1 - u.1) := mul_nonneg (by linarith) (by linarith [huU.2.2])
    linarith
  let f : Fin 3 → ℝ × ℝ := ![p₀, r₀, v]
  let w : Fin 3 → ℝ := ![c₁, c₂, c₃]
  have hw_nonneg : ∀ i : Fin 3, 0 ≤ w i := fun i => by fin_cases i <;> assumption
  have hw_sum : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_three]; dsimp [w, c₁]; ring
  have hw_eq : ∑ i : Fin 3, w i • f i = u := by
    rw [Fin.sum_univ_three]
    ext
    · simp only [w, f, p₀, r₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
        mul_zero, zero_add, mul_one]
      dsimp only [c₂, c₃, d]
      field_simp [hd.ne']
      ring
    · simp only [w, f, p₀, r₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
        mul_zero, zero_add, mul_one]
      dsimp only [c₂, c₃, d]
      field_simp [hd.ne']
      ring
  have hu_hull : u ∈ convexHull ℝ (Set.range f) :=
    (mem_convexHull_range_iff_stdSimplex f u).mpr ⟨⟨w, hw_nonneg, hw_sum⟩, hw_eq⟩
  have hsub : Set.range f ⊆ insert p₀ (insert r₀ (Y : Set (ℝ × ℝ))) \ {u} := by
    rintro z ⟨i, rfl⟩
    fin_cases i
    · refine ⟨Or.inl rfl, ?_⟩
      intro h; have := congrArg Prod.snd h; simp [f, p₀] at this; linarith [huU.1]
    · refine ⟨Or.inr (Or.inl rfl), ?_⟩
      intro h; have := congrArg Prod.fst h; simp [f, r₀] at this; linarith [huU.2.2]
    · exact ⟨Or.inr (Or.inr (Finset.mem_coe.mpr hv)), huv.symm⟩
  exact hch.2.2.2 u (Or.inr (Or.inr (Finset.mem_coe.mpr hu))) (convexHull_mono hsub hu_hull)

lemma exists_strictMono_emb_of_longestChain {k r : ℕ} {x : Fin k → ℝ × ℝ}
    (hxU : ∀ i : Fin k, x i ∈ U₀) (hr : r ≤ longestChain p₀ r₀ x) :
    ∃ ι : Fin r ↪ Fin k,
      StrictMono (fun j : Fin r => (x (ι j)).1) ∧ StrictMono (fun j : Fin r => (x (ι j)).2) := by
  classical
  have hp0r0 : p₀ ≠ r₀ := by intro h; exact zero_ne_one (congrArg Prod.fst h)
  obtain ⟨Y, hYsub, hYch, hYcard⟩ := exists_chain_card_eq_longestChain hp0r0 x
  have hYU : ∀ z ∈ Y, z ∈ U₀ := fun z hz => by
    rcases Finset.mem_image.mp (hYsub hz) with ⟨i, _, rfl⟩
    exact hxU i
  have hanti := not_anti_of_chain_in_U₀ hYU hYch
  have hfst_inj : Set.InjOn Prod.fst (Y : Set (ℝ × ℝ)) := by
    intro u hu v hv hEq
    by_contra huv
    rcases le_total v.2 u.2 with h | h
    · exact hanti u hu v hv huv ⟨hEq.le, h⟩
    · exact hanti v hv u hu (Ne.symm huv) ⟨hEq.symm.le, h⟩
  have hlt_snd : ∀ u ∈ Y, ∀ v ∈ Y, u.1 < v.1 → u.2 < v.2 := by
    intro u hu v hv hlt
    by_contra hle
    push Not at hle
    have huv : u ≠ v := fun h => by subst h; exact lt_irrefl _ hlt
    exact hanti u hu v hv huv ⟨hlt.le, hle⟩
  let S : Finset ℝ := Y.image Prod.fst
  have hScard : S.card = longestChain p₀ r₀ x := by
    rw [Finset.card_image_of_injOn hfst_inj, hYcard]
  have hrS : r ≤ S.card := hScard ▸ hr
  let emb : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  have hex : ∀ j : Fin r, ∃ i : Fin k, x i ∈ Y ∧ (x i).1 = emb (Fin.castLE hrS j) := by
    intro j
    have hmemS : emb (Fin.castLE hrS j) ∈ S := Finset.orderEmbOfFin_mem S rfl _
    rcases Finset.mem_image.mp hmemS with ⟨z, hzY, hz1⟩
    rcases Finset.mem_image.mp (hYsub hzY) with ⟨i, _, rfl⟩
    exact ⟨i, hzY, hz1⟩
  choose f hf using hex
  have hf_fst : StrictMono (fun j : Fin r => (x (f j)).1) := by
    intro j₁ j₂ hj
    dsimp only
    rw [(hf j₁).2, (hf j₂).2]
    exact emb.strictMono (show Fin.castLE hrS j₁ < Fin.castLE hrS j₂ from hj)
  have hf_snd : StrictMono (fun j : Fin r => (x (f j)).2) := by
    intro j₁ j₂ hj
    exact hlt_snd (x (f j₁)) (hf j₁).1 (x (f j₂)) (hf j₂).1 (hf_fst hj)
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hEq
    exact hf_fst.injective (congrArg (fun i => (x i).1) hEq)
  exact ⟨⟨f, hf_inj⟩, hf_fst, hf_snd⟩

lemma perm_eq_of_strictMono_comp {r : ℕ} {u : Fin r → ℝ} {σ τ : Equiv.Perm (Fin r)}
    (hσ : StrictMono (u ∘ σ)) (hτ : StrictMono (u ∘ τ)) : σ = τ := by
  have hmono : StrictMono (τ.symm ∘ σ) := by
    intro i j hij
    have h1 : u (τ (τ.symm (σ i))) < u (τ (τ.symm (σ j))) := by
      simpa using hσ hij
    exact hτ.lt_iff_lt.mp h1
  have hmono_inv : StrictMono (σ.symm ∘ τ) := by
    intro i j hij
    have h1 : u (σ (σ.symm (τ i))) < u (σ (σ.symm (τ j))) := by
      simpa using hτ hij
    exact hσ.lt_iff_lt.mp h1
  have hle : ∀ f : Fin r → Fin r, StrictMono f → ∀ i : Fin r, i ≤ f i := by
    intro f hf ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le (f ⟨0, hk⟩).val
    | succ m ih =>
      have hm : m < r := Nat.lt_of_succ_lt hk
      have h1 : ⟨m, hm⟩ ≤ f ⟨m, hm⟩ := ih hm
      have h2 : f ⟨m, hm⟩ < f ⟨m + 1, hk⟩ := hf (by simp [Fin.lt_def])
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
  refine Equiv.ext fun i => ?_
  have h1 : i ≤ τ.symm (σ i) := hle (τ.symm ∘ σ) hmono i
  have h2 : τ.symm (σ i) ≤ i := by
    have := hle (σ.symm ∘ τ) hmono_inv (τ.symm (σ i))
    simpa using this
  have hEq : τ.symm (σ i) = i := le_antisymm h2 h1
  simpa using congrArg τ hEq

lemma volume_strictMono_Icc (r : ℕ) :
    volume {u : Fin r → ℝ | (∀ i : Fin r, u i ∈ Set.Icc (0 : ℝ) 1) ∧ StrictMono u} ≤
      ((r.factorial : ℝ≥0∞))⁻¹ := by
  let A : Set (Fin r → ℝ) :=
    {u : Fin r → ℝ | (∀ i : Fin r, u i ∈ Set.Icc (0 : ℝ) 1) ∧ StrictMono u}
  have hAmeas : MeasurableSet A := by
    have heq : A = Set.pi Set.univ (fun _ : Fin r => Set.Icc (0 : ℝ) 1) ∩
        ⋂ i : Fin r, ⋂ j : {j : Fin r // i < j}, {u : Fin r → ℝ | u i < u j.1} := by
      ext u
      simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_iInter,
        Subtype.forall, StrictMono]
    rw [heq]
    refine (MeasurableSet.univ_pi fun _ => measurableSet_Icc).inter ?_
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      (isOpen_lt (continuous_apply i) (continuous_apply j.1)).measurableSet
  let e : Equiv.Perm (Fin r) → ((Fin r → ℝ) ≃ᵐ (Fin r → ℝ)) := fun σ =>
    (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) σ).symm
  have he_apply : ∀ (σ : Equiv.Perm (Fin r)) (u : Fin r → ℝ), e σ u = u ∘ σ := fun σ u => rfl
  have he_mp : ∀ σ : Equiv.Perm (Fin r), MeasurePreserving (e σ) volume volume := fun σ =>
    (measurePreserving_piCongrLeft (fun _ : Fin r => (volume : Measure ℝ)) σ).symm
      (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) σ)
  let Aσ : Equiv.Perm (Fin r) → Set (Fin r → ℝ) := fun σ => e σ ⁻¹' A
  have hAσ_meas : ∀ σ, MeasurableSet (Aσ σ) := fun σ => hAmeas.preimage (e σ).measurable
  have hAσ_vol : ∀ σ, volume (Aσ σ) = volume A := fun σ =>
    (he_mp σ).measure_preimage hAmeas.nullMeasurableSet
  have hAσ_disj : Pairwise (fun σ τ => Disjoint (Aσ σ) (Aσ τ)) := by
    intro σ τ hne
    rw [Set.disjoint_left]
    intro u h1 h2
    exact hne (perm_eq_of_strictMono_comp h1.2 h2.2)
  have hAσ_sub : (⋃ σ : Equiv.Perm (Fin r), Aσ σ) ⊆ Set.pi Set.univ (fun _ : Fin r => Set.Icc (0 : ℝ) 1) := by
    intro u hu
    rcases Set.mem_iUnion.mp hu with ⟨σ, hσ⟩
    intro i _
    have := hσ.1 (σ.symm i)
    simpa [he_apply] using this
  have hvol_cube : volume (Set.pi Set.univ (fun _ : Fin r => Set.Icc (0 : ℝ) 1)) = 1 := by
    rw [volume_pi, Measure.pi_pi]
    simp [Real.volume_Icc]
  have hsum : (r.factorial : ℝ≥0∞) * volume A ≤ 1 := by
    calc (r.factorial : ℝ≥0∞) * volume A
        = (Fintype.card (Equiv.Perm (Fin r)) : ℝ≥0∞) * volume A := by
            rw [Fintype.card_perm, Fintype.card_fin]
      _ = ∑ σ : Equiv.Perm (Fin r), volume (Aσ σ) := by
            simp_rw [hAσ_vol]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = volume (⋃ σ : Equiv.Perm (Fin r), Aσ σ) := by
            rw [measure_iUnion hAσ_disj hAσ_meas, tsum_fintype]
      _ ≤ volume (Set.pi Set.univ (fun _ : Fin r => Set.Icc (0 : ℝ) 1)) := measure_mono hAσ_sub
      _ = 1 := hvol_cube
  have hfac0 : (r.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hfactop : (r.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rwa [ENNReal.le_inv_iff_mul_le, mul_comm]

lemma volume_strictMono_prod_T₀ (r : ℕ) :
    volume {y : Fin r → ℝ × ℝ |
        (∀ i : Fin r, y i ∈ T₀) ∧
        StrictMono (fun i : Fin r => (y i).1) ∧
        StrictMono (fun i : Fin r => (y i).2)} ≤
      ((r.factorial : ℝ≥0∞) ^ 2)⁻¹ := by
  let A : Set (Fin r → ℝ) :=
    {u : Fin r → ℝ | (∀ i : Fin r, u i ∈ Set.Icc (0 : ℝ) 1) ∧ StrictMono u}
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin r)
  have hmp : MeasurePreserving e volume (volume.prod volume) := by
    have h1 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin r)
      (fun _ => (volume : Measure ℝ)) (fun _ => (volume : Measure ℝ))
    simpa [volume_pi, Measure.volume_eq_prod] using h1
  have hsub : {y : Fin r → ℝ × ℝ |
        (∀ i : Fin r, y i ∈ T₀) ∧
        StrictMono (fun i : Fin r => (y i).1) ∧
        StrictMono (fun i : Fin r => (y i).2)} ⊆ e ⁻¹' (A ×ˢ A) := by
    intro y ⟨hyT, h1, h2⟩
    refine ⟨⟨fun i => ?_, h1⟩, ⟨fun i => ?_, h2⟩⟩
    · have hT := (mem_T₀_iff (y i)).mp (hyT i)
      exact ⟨hT.1.trans hT.2.1, hT.2.2⟩
    · have hT := (mem_T₀_iff (y i)).mp (hyT i)
      exact ⟨hT.1, hT.2.1.trans hT.2.2⟩
  calc volume {y : Fin r → ℝ × ℝ |
          (∀ i : Fin r, y i ∈ T₀) ∧
          StrictMono (fun i : Fin r => (y i).1) ∧
          StrictMono (fun i : Fin r => (y i).2)}
      ≤ volume (e ⁻¹' (A ×ˢ A)) := measure_mono hsub
    _ = (volume.prod volume) (A ×ˢ A) := hmp.measure_preimage_emb e.measurableEmbedding _
    _ = volume A * volume A := Measure.prod_prod A A
    _ ≤ ((r.factorial : ℝ≥0∞))⁻¹ * ((r.factorial : ℝ≥0∞))⁻¹ :=
          mul_le_mul' (volume_strictMono_Icc r) (volume_strictMono_Icc r)
    _ = ((r.factorial : ℝ≥0∞) ^ 2)⁻¹ := by rw [sq, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))) (Or.inl (ENNReal.natCast_ne_top _))]

lemma volume_tail_longestChain_le (k r : ℕ) :
    volume {x : Fin k → ℝ × ℝ |
        x ∈ Set.pi Set.univ (fun _ : Fin k => T₀) ∧ r ≤ longestChain p₀ r₀ x} ≤
      ENNReal.ofReal ((2 * (k : ℝ)) ^ r / (r.factorial : ℝ) ^ 2) *
        volume (Set.pi Set.univ (fun _ : Fin k => T₀)) := by
  classical
  have hae : Set.pi Set.univ (fun _ : Fin k => U₀) =ᵐ[volume]
      Set.pi Set.univ (fun _ : Fin k => T₀) :=
    ae_eq_set_pi_of_subset_null U₀_subset_T₀ volume_T₀_diff_U₀
  have hvol_eq : volume {x : Fin k → ℝ × ℝ |
        x ∈ Set.pi Set.univ (fun _ : Fin k => T₀) ∧ r ≤ longestChain p₀ r₀ x} =
      volume {x : Fin k → ℝ × ℝ |
        x ∈ Set.pi Set.univ (fun _ : Fin k => U₀) ∧ r ≤ longestChain p₀ r₀ x} := by
    refine measure_congr ?_
    filter_upwards [hae] with x hx
    change (x ∈ Set.pi Set.univ (fun _ : Fin k => T₀) ∧ r ≤ longestChain p₀ r₀ x) =
      (x ∈ Set.pi Set.univ (fun _ : Fin k => U₀) ∧ r ≤ longestChain p₀ r₀ x)
    have hiff : x ∈ Set.pi Set.univ (fun _ : Fin k => U₀) ↔
        x ∈ Set.pi Set.univ (fun _ : Fin k => T₀) := eq_iff_iff.mp hx
    exact eq_iff_iff.mpr ⟨fun ⟨h1, h2⟩ => ⟨hiff.mpr h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hiff.mp h1, h2⟩⟩
  rw [hvol_eq]
  let B : Set (Fin r → ℝ × ℝ) :=
    {y : Fin r → ℝ × ℝ |
      (∀ i : Fin r, y i ∈ T₀) ∧
      StrictMono (fun i : Fin r => (y i).1) ∧
      StrictMono (fun i : Fin r => (y i).2)}
  let E : (Fin r ↪ Fin k) → Set (Fin k → ℝ × ℝ) := fun ι =>
    {x : Fin k → ℝ × ℝ |
      x ∈ Set.pi Set.univ (fun _ : Fin k => T₀) ∧
      StrictMono (fun j : Fin r => (x (ι j)).1) ∧
      StrictMono (fun j : Fin r => (x (ι j)).2)}
  have hsub : {x : Fin k → ℝ × ℝ |
        x ∈ Set.pi Set.univ (fun _ : Fin k => U₀) ∧ r ≤ longestChain p₀ r₀ x} ⊆
      ⋃ ι : Fin r ↪ Fin k, E ι := by
    intro x ⟨hxU, hr⟩
    obtain ⟨ι, h1, h2⟩ := exists_strictMono_emb_of_longestChain (fun i => hxU i trivial) hr
    exact Set.mem_iUnion.mpr ⟨ι, fun i _ => U₀_subset_T₀ (hxU i trivial), h1, h2⟩
  have hvolT₀k : volume (Set.pi Set.univ (fun _ : Fin k => T₀)) = (volume T₀) ^ k := by
    rw [volume_pi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases hrk : r ≤ k
  · have hE_le : ∀ ι : Fin r ↪ Fin k,
        volume (E ι) ≤ ((r.factorial : ℝ≥0∞) ^ 2)⁻¹ * (volume T₀) ^ (k - r) := by
      intro ι
      have hpre : E ι = (piSplitEmb ι) ⁻¹'
          (B ×ˢ Set.pi Set.univ (fun _ : {i : Fin k // i ∉ Finset.univ.image ι} => T₀)) := by
        ext x
        simp only [E, B, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ_pi,
          piSplitEmb_fst, piSplitEmb_snd]
        constructor
        · rintro ⟨hxT, h1, h2⟩
          exact ⟨⟨fun j => hxT (ι j), h1, h2⟩, fun i => hxT i.1⟩
        · rintro ⟨⟨h1T, h1, h2⟩, h2T⟩
          refine ⟨fun i => ?_, h1, h2⟩
          by_cases hi : i ∈ Finset.univ.image ι
          · rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩; exact h1T j
          · exact h2T ⟨i, hi⟩
      rw [hpre, (measurePreserving_piSplitEmb ι).measure_preimage_emb (piSplitEmb ι).measurableEmbedding,
        Measure.prod_prod]
      have hcard_c : Fintype.card {i : Fin k // i ∉ Finset.univ.image ι} = k - r := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
          Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]
      have hvol_c : volume (Set.pi Set.univ (fun _ : {i : Fin k // i ∉ Finset.univ.image ι} => T₀)) =
          (volume T₀) ^ (k - r) := by
        rw [volume_pi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, hcard_c]
      rw [hvol_c]
      exact mul_le_mul' (volume_strictMono_prod_T₀ r) le_rfl
    have hpow_rel : (volume T₀) ^ (k - r) = ENNReal.ofReal ((2 : ℝ) ^ r) * (volume T₀) ^ k := by
      have hkr : (volume T₀) ^ k = (volume T₀) ^ r * (volume T₀) ^ (k - r) := by
        rw [← pow_add, Nat.add_sub_of_le hrk]
      rw [hkr, ← mul_assoc]
      have h1 : ENNReal.ofReal ((2 : ℝ) ^ r) * (volume T₀) ^ r = 1 := by
        rw [volume_T₀, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        rw [← mul_pow]; norm_num
      rw [h1, one_mul]
    have hcard_emb : (Fintype.card (Fin r ↪ Fin k) : ℝ≥0∞) ≤ ENNReal.ofReal ((k : ℝ) ^ r) := by
      have hnat : Fintype.card (Fin r ↪ Fin k) ≤ k ^ r := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
        exact Nat.descFactorial_le_pow k r
      rw [← ENNReal.ofReal_natCast, ← Nat.cast_pow]
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hnat)
    calc volume {x : Fin k → ℝ × ℝ |
            x ∈ Set.pi Set.univ (fun _ : Fin k => U₀) ∧ r ≤ longestChain p₀ r₀ x}
        ≤ volume (⋃ ι : Fin r ↪ Fin k, E ι) := measure_mono hsub
      _ ≤ ∑ ι : Fin r ↪ Fin k, volume (E ι) := by
            have hbi : (⋃ ι ∈ (Finset.univ : Finset (Fin r ↪ Fin k)), E ι) = ⋃ ι, E ι := by simp
            rw [← hbi]
            exact measure_biUnion_finset_le _ _
      _ ≤ ∑ _ι : Fin r ↪ Fin k, (((r.factorial : ℝ≥0∞) ^ 2)⁻¹ * (volume T₀) ^ (k - r)) :=
            Finset.sum_le_sum fun ι _ => hE_le ι
      _ = (Fintype.card (Fin r ↪ Fin k) : ℝ≥0∞) * (((r.factorial : ℝ≥0∞) ^ 2)⁻¹ * (volume T₀) ^ (k - r)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((k : ℝ) ^ r) * (((r.factorial : ℝ≥0∞) ^ 2)⁻¹ * (ENNReal.ofReal ((2 : ℝ) ^ r) * (volume T₀) ^ k)) := by
            rw [hpow_rel]; exact mul_le_mul' hcard_emb le_rfl
      _ = ENNReal.ofReal ((2 * (k : ℝ)) ^ r / (r.factorial : ℝ) ^ 2) * volume (Set.pi Set.univ (fun _ : Fin k => T₀)) := by
            rw [hvolT₀k]
            have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) ^ 2 := by positivity
            have hinv : ((r.factorial : ℝ≥0∞) ^ 2)⁻¹ = ENNReal.ofReal (((r.factorial : ℝ) ^ 2)⁻¹) := by
              rw [ENNReal.ofReal_inv_of_pos hfac_pos, ENNReal.ofReal_pow (Nat.cast_nonneg _),
                ENNReal.ofReal_natCast]
            rw [hinv, div_eq_mul_inv, mul_pow,
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
            ring
  · have hempty : IsEmpty (Fin r ↪ Fin k) := ⟨fun ι => by
      have := Fintype.card_le_of_injective ι ι.injective
      simp only [Fintype.card_fin] at this
      omega⟩
    have hunion_empty : (⋃ ι : Fin r ↪ Fin k, E ι) = ∅ := Set.iUnion_of_empty _
    rw [hunion_empty] at hsub
    rw [Set.subset_empty_iff.mp hsub, measure_empty]
    exact bot_le

lemma pow_le_three_pow_mul_factorial (r : ℕ) :
    (r : ℝ) ^ r ≤ (3 : ℝ) ^ r * (r.factorial : ℝ) := by
  have hsum := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (r : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at hsum
  have hle : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp (r : ℝ) := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.le_tsum r fun j _ => by positivity
  have hexp : Real.exp (r : ℝ) ≤ (3 : ℝ) ^ r := by
    have h1 : Real.exp (r : ℝ) = (Real.exp 1) ^ r := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) r
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have h2 : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ (3 : ℝ) ^ r := hle.trans hexp
  rwa [div_le_iff₀ hfac_pos] at h2

lemma a_le_sqrt (k : ℕ) : a k ≤ 6 * Real.sqrt (k : ℝ) + 4 := by
  let m₀ : ℕ := Nat.ceil (6 * Real.sqrt (k : ℝ)) + 1
  have hm₀_ge : 6 * Real.sqrt (k : ℝ) ≤ (m₀ : ℝ) := by
    have := Nat.le_ceil (6 * Real.sqrt (k : ℝ))
    push_cast [m₀]
    linarith
  have hm₀_le : (m₀ : ℝ) ≤ 6 * Real.sqrt (k : ℝ) + 2 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 6 * Real.sqrt (k : ℝ))
    push_cast [m₀]
    linarith
  have hpt : ∀ x : Fin k → ℝ × ℝ,
      (longestChain p₀ r₀ x : ℝ) ≤ (m₀ : ℝ) +
        ∑ r ∈ Finset.Icc m₀ k,
          Set.indicator {y : Fin k → ℝ × ℝ | r ≤ longestChain p₀ r₀ y} (fun _ => (1 : ℝ)) x := by
    intro x
    let m := longestChain p₀ r₀ x
    have hmk : m ≤ k := longestChain_le_card p₀ r₀ x
    by_cases hmr : m < m₀
    · have hsum0 : 0 ≤ ∑ r ∈ Finset.Icc m₀ k,
          Set.indicator {y : Fin k → ℝ × ℝ | r ≤ longestChain p₀ r₀ y} (fun _ => (1 : ℝ)) x :=
        Finset.sum_nonneg fun r _ => Set.indicator_nonneg (fun _ _ => by norm_num) x
      have : (m : ℝ) ≤ (m₀ : ℝ) := Nat.cast_le.mpr hmr.le
      linarith
    · push Not at hmr
      have hsum_eq : (∑ r ∈ Finset.Icc m₀ k,
          Set.indicator {y : Fin k → ℝ × ℝ | r ≤ longestChain p₀ r₀ y} (fun _ => (1 : ℝ)) x) =
          ((Finset.Icc m₀ m).card : ℝ) := by
        have hsub : Finset.Icc m₀ m ⊆ Finset.Icc m₀ k := Finset.Icc_subset_Icc_right hmk
        rw [← Finset.sum_subset hsub]
        · calc ∑ r ∈ Finset.Icc m₀ m,
                Set.indicator {y : Fin k → ℝ × ℝ | r ≤ longestChain p₀ r₀ y} (fun _ => (1 : ℝ)) x
              = ∑ _r ∈ Finset.Icc m₀ m, (1 : ℝ) := by
                  refine Finset.sum_congr rfl fun r hr => ?_
                  have hmem : x ∈ {y : Fin k → ℝ × ℝ | r ≤ longestChain p₀ r₀ y} :=
                    (Finset.mem_Icc.mp hr).2
                  exact Set.indicator_of_mem hmem (fun _ => (1 : ℝ))
            _ = ((Finset.Icc m₀ m).card : ℝ) := by simp
        · intro r hr hrm
          have hgt : x ∉ {y : Fin k → ℝ × ℝ | r ≤ longestChain p₀ r₀ y} :=
            fun h => hrm (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, h⟩)
          exact Set.indicator_of_notMem hgt _
      rw [hsum_eq, Nat.card_Icc]
      have hnat : m ≤ m₀ + (m + 1 - m₀) := by omega
      exact_mod_cast hnat
  have hmeas_tail : ∀ r : ℕ, MeasurableSet {y : Fin k → ℝ × ℝ | r ≤ longestChain p₀ r₀ y} := fun r =>
    (measurableSet_Ici.preimage (measurable_longestChain p₀ r₀ k))
  have hint_ind : ∀ r : ℕ, IntegrableOn
      (Set.indicator {y : Fin k → ℝ × ℝ | r ≤ longestChain p₀ r₀ y} (fun _ => (1 : ℝ)))
      (Set.pi Set.univ (fun _ : Fin k => T₀)) volume := fun r => by
    refine integrableOn_pi_of_bound (fun _ => volume_T₀_lt_top)
      (measurable_const.indicator (hmeas_tail r)) 1 fun x => ?_
    by_cases hx : x ∈ {y : Fin k → ℝ × ℝ | r ≤ longestChain p₀ r₀ y}
    · rw [Set.indicator_of_mem hx]; norm_num
    · rw [Set.indicator_of_notMem hx]; norm_num
  have hint_const : IntegrableOn (fun _ : Fin k → ℝ × ℝ => (m₀ : ℝ))
      (Set.pi Set.univ (fun _ : Fin k => T₀)) volume :=
    integrableOn_pi_of_bound (fun _ => volume_T₀_lt_top) measurable_const (m₀ : ℝ) fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have hint_rhs : IntegrableOn (fun x : Fin k → ℝ × ℝ => (m₀ : ℝ) +
        ∑ r ∈ Finset.Icc m₀ k,
          Set.indicator {y : Fin k → ℝ × ℝ | r ≤ longestChain p₀ r₀ y} (fun _ => (1 : ℝ)) x)
      (Set.pi Set.univ (fun _ : Fin k => T₀)) volume :=
    hint_const.add (integrable_finsetSum _ fun r _ => hint_ind r)
  have hint_le : ∫ x in Set.pi Set.univ (fun _ : Fin k => T₀), (longestChain p₀ r₀ x : ℝ) ≤
      (∫ _ in Set.pi Set.univ (fun _ : Fin k => T₀), (m₀ : ℝ)) +
        ∑ r ∈ Finset.Icc m₀ k,
          ∫ x in Set.pi Set.univ (fun _ : Fin k => T₀),
            Set.indicator {y : Fin k → ℝ × ℝ | r ≤ longestChain p₀ r₀ y} (fun _ => (1 : ℝ)) x := by
    rw [← integral_finsetSum _ fun r _ => hint_ind r,
      ← integral_add hint_const (integrable_finsetSum _ fun r _ => hint_ind r)]
    exact setIntegral_mono_on (integrableOn_longestChain p₀ r₀ fun _ => volume_T₀_lt_top)
      hint_rhs (MeasurableSet.univ_pi fun _ => measurableSet_T₀) fun x _ => hpt x
  have hvolT₀k_eq : volume (Set.pi Set.univ (fun _ : Fin k => T₀)) = (volume T₀) ^ k := by
    rw [volume_pi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hvolT₀k_toReal : (volume (Set.pi Set.univ (fun _ : Fin k => T₀))).toReal = ((volume T₀).toReal) ^ k := by
    rw [hvolT₀k_eq, ENNReal.toReal_pow]
  have hvolT₀k_ne : volume (Set.pi Set.univ (fun _ : Fin k => T₀)) ≠ ⊤ := by
    rw [hvolT₀k_eq]; exact ENNReal.pow_ne_top volume_T₀_lt_top.ne
  have hterm_le : ∀ r ∈ Finset.Icc m₀ k,
      (∫ x in Set.pi Set.univ (fun _ : Fin k => T₀),
          Set.indicator {y : Fin k → ℝ × ℝ | r ≤ longestChain p₀ r₀ y} (fun _ => (1 : ℝ)) x) ≤
        ((1 / 2 : ℝ) ^ r) * ((volume T₀).toReal) ^ k := by
    intro r hr
    have hrm₀ : m₀ ≤ r := (Finset.mem_Icc.mp hr).1
    have hind_eq : ∫ x in Set.pi Set.univ (fun _ : Fin k => T₀),
          Set.indicator {y : Fin k → ℝ × ℝ | r ≤ longestChain p₀ r₀ y} (fun _ => (1 : ℝ)) x =
        (volume ({x : Fin k → ℝ × ℝ |
          x ∈ Set.pi Set.univ (fun _ : Fin k => T₀) ∧ r ≤ longestChain p₀ r₀ x})).toReal := by
      rw [setIntegral_indicator (hmeas_tail r), setIntegral_const, smul_eq_mul, mul_one]
      rfl
    rw [hind_eq]
    have htail := volume_tail_longestChain_le k r
    have htoReal : (volume {x : Fin k → ℝ × ℝ |
          x ∈ Set.pi Set.univ (fun _ : Fin k => T₀) ∧ r ≤ longestChain p₀ r₀ x}).toReal ≤
        ((2 * (k : ℝ)) ^ r / (r.factorial : ℝ) ^ 2) * ((volume T₀).toReal) ^ k := by
      have hne_rhs : ENNReal.ofReal ((2 * (k : ℝ)) ^ r / (r.factorial : ℝ) ^ 2) *
          volume (Set.pi Set.univ (fun _ : Fin k => T₀)) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvolT₀k_ne
      calc (volume {x : Fin k → ℝ × ℝ |
              x ∈ Set.pi Set.univ (fun _ : Fin k => T₀) ∧ r ≤ longestChain p₀ r₀ x}).toReal
          ≤ (ENNReal.ofReal ((2 * (k : ℝ)) ^ r / (r.factorial : ℝ) ^ 2) *
              volume (Set.pi Set.univ (fun _ : Fin k => T₀))).toReal :=
            ENNReal.toReal_mono hne_rhs htail
        _ = ((2 * (k : ℝ)) ^ r / (r.factorial : ℝ) ^ 2) * ((volume T₀).toReal) ^ k := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hvolT₀k_toReal]
    have hdecay : (2 * (k : ℝ)) ^ r / (r.factorial : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ r := by
      have hr_ge : 6 * Real.sqrt (k : ℝ) ≤ (r : ℝ) := hm₀_ge.trans (Nat.cast_le.mpr hrm₀)
      have hsq : 36 * (k : ℝ) ≤ (r : ℝ) ^ 2 := by
        have h1 : (6 * Real.sqrt (k : ℝ)) ^ 2 ≤ (r : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hr_ge 2
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)] at h1
        linarith
      have hfac := pow_le_three_pow_mul_factorial r
      have hfac2 : ((r : ℝ) ^ r) ^ 2 ≤ ((3 : ℝ) ^ r * (r.factorial : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hfac 2
      have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) ^ 2 := by positivity
      have h9 : ((r : ℝ) ^ 2 / 9) ^ r = ((r : ℝ) ^ r) ^ 2 / ((3 : ℝ) ^ r) ^ 2 := by
        rw [div_pow, ← pow_mul, mul_comm 2 r, pow_mul]
        have : (9 : ℝ) ^ r = ((3 : ℝ) ^ r) ^ 2 := by
          rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num
        rw [this]
      rw [div_le_iff₀ hfac_pos]
      calc (2 * (k : ℝ)) ^ r
          = (1 / 2 : ℝ) ^ r * (4 * (k : ℝ)) ^ r := by rw [← mul_pow]; ring
        _ ≤ (1 / 2 : ℝ) ^ r * ((r : ℝ) ^ 2 / 9) ^ r := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) r) (by positivity)
        _ = (1 / 2 : ℝ) ^ r * (((r : ℝ) ^ r) ^ 2 / ((3 : ℝ) ^ r) ^ 2) := by rw [h9]
        _ ≤ (1 / 2 : ℝ) ^ r * ((((3 : ℝ) ^ r * (r.factorial : ℝ)) ^ 2) / ((3 : ℝ) ^ r) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfac2 (by positivity)) (by positivity)
        _ = (1 / 2 : ℝ) ^ r * (r.factorial : ℝ) ^ 2 := by
            rw [mul_pow, mul_div_cancel_left₀ _ (by positivity)]
    exact htoReal.trans (mul_le_mul_of_nonneg_right hdecay (by positivity))
  have hgeom : ∑ r ∈ Finset.Icc m₀ k, (1 / 2 : ℝ) ^ r ≤ 2 := by
    have hsub : Finset.Icc m₀ k ⊆ Finset.range (k + 1) := by
      intro r hr
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hr).2)
    calc ∑ r ∈ Finset.Icc m₀ k, (1 / 2 : ℝ) ^ r
        ≤ ∑ r ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ((1 / 2 : ℝ) ^ (k + 1) - 1) / (1 / 2 - 1) := geom_sum_eq (by norm_num) (k + 1)
      _ = 2 - 2 * (1 / 2 : ℝ) ^ (k + 1) := by ring
      _ ≤ 2 := by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) by positivity]
  have hvpos : 0 < ((volume T₀).toReal) ^ k := by rw [volume_T₀_toReal]; positivity
  rw [a_eq, div_le_iff₀ hvpos]
  calc ∫ x in Set.pi Set.univ (fun _ : Fin k => T₀), (longestChain p₀ r₀ x : ℝ)
      ≤ (∫ _ in Set.pi Set.univ (fun _ : Fin k => T₀), (m₀ : ℝ)) +
          ∑ r ∈ Finset.Icc m₀ k, ((1 / 2 : ℝ) ^ r * ((volume T₀).toReal) ^ k) :=
        hint_le.trans (add_le_add le_rfl (Finset.sum_le_sum hterm_le))
    _ = ((m₀ : ℝ) + ∑ r ∈ Finset.Icc m₀ k, (1 / 2 : ℝ) ^ r) * ((volume T₀).toReal) ^ k := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvolT₀k_toReal, ← Finset.sum_mul]; ring
    _ ≤ (6 * Real.sqrt (k : ℝ) + 4) * ((volume T₀).toReal) ^ k := by
        exact mul_le_mul_of_nonneg_right (by linarith) hvpos.le

lemma sqrt_le_amgm {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) :
    Real.sqrt u ≤ u ^ 2 / (4 * c ^ 3) + (3 / 4) * c := by
  let s := Real.sqrt u
  have hs0 : 0 ≤ s := Real.sqrt_nonneg u
  have hs2 : s ^ 2 = u := Real.sq_sqrt hu
  have hpoly : 0 ≤ s ^ 4 + 3 * c ^ 4 - 4 * c ^ 3 * s := by
    have hid : s ^ 4 + 3 * c ^ 4 - 4 * c ^ 3 * s = (s - c) ^ 2 * (s ^ 2 + 2 * c * s + 3 * c ^ 2) := by
      ring
    rw [hid]
    refine mul_nonneg (sq_nonneg _) ?_
    have h1 : 0 ≤ s ^ 2 := sq_nonneg s
    have h2 : 0 ≤ 2 * c * s := by positivity
    have h3 : 0 ≤ 3 * c ^ 2 := by positivity
    linarith
  have hu2 : u ^ 2 = s ^ 4 := by rw [← hs2]; ring
  have h4c : 0 < 4 * c ^ 3 := by positivity
  rw [show u ^ 2 / (4 * c ^ 3) + (3 / 4) * c = (u ^ 2 + 3 * c ^ 4) / (4 * c ^ 3) by
    field_simp [hc.ne']]
  rw [le_div_iff₀ h4c, hu2]
  linarith

lemma tendsto_a_cube_sub_g_div :
    Tendsto (fun t : ℕ => (a (t ^ 3) - g t) / (t : ℝ)) atTop (𝓝 0) := by
  have hbound : ∀ t : ℕ, 1 ≤ t →
      ‖(a (t ^ 3) - g t) / (t : ℝ)‖ ≤
        6 * Real.sqrt (Real.sqrt (1 / (t : ℝ))) + 4 / (t : ℝ) := by
    intro t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    let lam : ℝ := (t : ℝ) ^ 3
    have hlam_pos : 0 < lam := by positivity
    let c : ℝ := Real.sqrt (Real.sqrt lam)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hlam_pos)
    have hc4 : c ^ 4 = lam := by
      have hc2 : c ^ 2 = Real.sqrt lam := Real.sq_sqrt (Real.sqrt_nonneg lam)
      calc c ^ 4 = (c ^ 2) ^ 2 := by ring
        _ = (Real.sqrt lam) ^ 2 := by rw [hc2]
        _ = lam := Real.sq_sqrt hlam_pos.le
    have h1 : a (t ^ 3) = ∑' j : ℕ, poiss lam j * a (t ^ 3) := by
      rw [tsum_mul_right, (hasSum_poiss lam).tsum_eq, one_mul]
    have hsub : a (t ^ 3) - g t = ∑' j : ℕ, poiss lam j * (a (t ^ 3) - a j) := by
      have hs1 : Summable (fun j : ℕ => poiss lam j * a (t ^ 3)) :=
        (hasSum_poiss lam).summable.mul_right (a (t ^ 3))
      have hs2 : Summable (fun j : ℕ => poiss lam j * a j) := summable_poiss_mul_a hlam_pos.le
      unfold g
      conv_lhs => rw [h1]
      rw [← hs1.tsum_sub hs2]
      refine tsum_congr fun j => by ring
    have hpt_term : ∀ j : ℕ,
        ‖poiss lam j * (a (t ^ 3) - a j)‖ ≤
          (3 / (2 * c ^ 3)) * (poiss lam j * ((j : ℝ) - lam) ^ 2) +
            ((9 / 2) * c + 4) * poiss lam j := by
      intro j
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poiss_nonneg hlam_pos.le j)]
      have hdist : ((Nat.dist (t ^ 3) j : ℕ) : ℝ) = |(j : ℝ) - lam| := by
        rcases le_total (t ^ 3) j with h | h
        · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]
          have hle : lam ≤ (j : ℝ) := by dsimp [lam]; exact_mod_cast h
          rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          simp [lam]
        · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
          have hle : (j : ℝ) ≤ lam := by dsimp [lam]; exact_mod_cast h
          rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          simp [lam]
      have habs : |a (t ^ 3) - a j| ≤ 6 * Real.sqrt |(j : ℝ) - lam| + 4 := by
        calc |a (t ^ 3) - a j| ≤ a (Nat.dist (t ^ 3) j) := abs_a_sub_le (t ^ 3) j
          _ ≤ 6 * Real.sqrt ((Nat.dist (t ^ 3) j : ℕ) : ℝ) + 4 := a_le_sqrt _
          _ = 6 * Real.sqrt |(j : ℝ) - lam| + 4 := by rw [hdist]
      have hamgm := sqrt_le_amgm (abs_nonneg ((j : ℝ) - lam)) hc_pos
      rw [sq_abs] at hamgm
      have hcomb : |a (t ^ 3) - a j| ≤
          (3 / (2 * c ^ 3)) * ((j : ℝ) - lam) ^ 2 + ((9 / 2) * c + 4) := by
        have h6 : 6 * (((j : ℝ) - lam) ^ 2 / (4 * c ^ 3) + (3 / 4) * c) + 4 =
            (3 / (2 * c ^ 3)) * ((j : ℝ) - lam) ^ 2 + ((9 / 2) * c + 4) := by
          field_simp [hc_pos.ne']; ring
        linarith
      calc poiss lam j * |a (t ^ 3) - a j|
          ≤ poiss lam j * ((3 / (2 * c ^ 3)) * ((j : ℝ) - lam) ^ 2 + ((9 / 2) * c + 4)) :=
            mul_le_mul_of_nonneg_left hcomb (poiss_nonneg hlam_pos.le j)
        _ = (3 / (2 * c ^ 3)) * (poiss lam j * ((j : ℝ) - lam) ^ 2) +
              ((9 / 2) * c + 4) * poiss lam j := by ring
    have hsum_rhs : Summable (fun j : ℕ =>
        (3 / (2 * c ^ 3)) * (poiss lam j * ((j : ℝ) - lam) ^ 2) +
          ((9 / 2) * c + 4) * poiss lam j) :=
      ((hasSum_poiss_mul_sq_sub lam).summable.mul_left _).add
        ((hasSum_poiss lam).summable.mul_left _)
    have hsum_norm : Summable (fun j : ℕ => ‖poiss lam j * (a (t ^ 3) - a j)‖) :=
      Summable.of_nonneg_of_le (fun j => norm_nonneg _) hpt_term hsum_rhs
    have hnum_le : |a (t ^ 3) - g t| ≤ 6 * c + 4 := by
      calc |a (t ^ 3) - g t|
          = ‖∑' j : ℕ, poiss lam j * (a (t ^ 3) - a j)‖ := by rw [← hsub, Real.norm_eq_abs]
        _ ≤ ∑' j : ℕ, ‖poiss lam j * (a (t ^ 3) - a j)‖ := norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' j : ℕ, ((3 / (2 * c ^ 3)) * (poiss lam j * ((j : ℝ) - lam) ^ 2) +
              ((9 / 2) * c + 4) * poiss lam j) :=
            hsum_norm.tsum_le_tsum hpt_term hsum_rhs
        _ = (3 / (2 * c ^ 3)) * (∑' j : ℕ, poiss lam j * ((j : ℝ) - lam) ^ 2) +
              ((9 / 2) * c + 4) * (∑' j : ℕ, poiss lam j) := by
            rw [((hasSum_poiss_mul_sq_sub lam).summable.mul_left _).tsum_add
              ((hasSum_poiss lam).summable.mul_left _), tsum_mul_left, tsum_mul_left]
        _ = (3 / (2 * c ^ 3)) * lam + ((9 / 2) * c + 4) * 1 := by
            rw [(hasSum_poiss_mul_sq_sub lam).tsum_eq, (hasSum_poiss lam).tsum_eq]
        _ = 6 * c + 4 := by
            rw [← hc4]; field_simp [hc_pos.ne']; ring
    have hc_div : c / (t : ℝ) = Real.sqrt (Real.sqrt (1 / (t : ℝ))) := by
      have h1 : (t : ℝ) = Real.sqrt (Real.sqrt ((t : ℝ) ^ 4)) := by
        have hsq1 : Real.sqrt ((t : ℝ) ^ 4) = (t : ℝ) ^ 2 := by
          rw [show (t : ℝ) ^ 4 = ((t : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        rw [hsq1, Real.sqrt_sq ht_pos.le]
      conv_lhs => rw [h1]
      dsimp only [c, lam]
      rw [← Real.sqrt_div (Real.sqrt_nonneg _), ← Real.sqrt_div (by positivity)]
      congr 2
      field_simp [ht_pos.ne']
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht_pos]
    calc |a (t ^ 3) - g t| / (t : ℝ)
        ≤ (6 * c + 4) / (t : ℝ) := div_le_div_of_nonneg_right hnum_le ht_pos.le
      _ = 6 * (c / (t : ℝ)) + 4 / (t : ℝ) := by ring
      _ = 6 * Real.sqrt (Real.sqrt (1 / (t : ℝ))) + 4 / (t : ℝ) := by rw [hc_div]
  have h1t : Tendsto (fun t : ℕ => (1 : ℝ) / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsqrt : Tendsto (fun t : ℕ => Real.sqrt (Real.sqrt (1 / (t : ℝ)))) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp h1t
    rw [Real.sqrt_zero] at h1
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rwa [Real.sqrt_zero] at h2
  have hupper : Tendsto (fun t : ℕ => 6 * Real.sqrt (Real.sqrt (1 / (t : ℝ))) + 4 / (t : ℝ))
      atTop (𝓝 0) := by
    have h4t : Tendsto (fun t : ℕ => (4 : ℝ) / (t : ℝ)) atTop (𝓝 0) := by
      have hmul := h1t.const_mul (4 : ℝ)
      rw [mul_zero] at hmul
      refine hmul.congr fun t => ?_
      ring
    simpa using (hsqrt.const_mul (6 : ℝ)).add h4t
  refine squeeze_zero_norm' ?_ hupper
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  exact hbound t ht

end Arxiv190705379H3

theorem OMA.solution : OMA.R_arxiv_1907_05379_R1.H3 := by
  intro p q r hind
  have ha : OMA.S_arxiv_1907_05379.expectedLongest p q r = Arxiv190705379H3.a :=
    funext (Arxiv190705379H3.expectedLongest_eq_canonical hind)
  dsimp only
  rw [ha]
  refine ⟨Arxiv190705379H3.monotone_a, fun t => Arxiv190705379H3.monotone_trunc_a t,
    Arxiv190705379H3.g, fun t => Arxiv190705379H3.tendsto_trunc_g t,
    Arxiv190705379H3.g_superadd, Arxiv190705379H3.tendsto_a_cube_sub_g_div⟩
