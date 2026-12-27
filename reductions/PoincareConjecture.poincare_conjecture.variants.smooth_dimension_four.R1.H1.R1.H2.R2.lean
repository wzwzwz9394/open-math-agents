import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1

-- Reduction PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four.R1.H1.R1.H2.R2 of step PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four.R1.H1.R1.H2
-- Credit: @para1lel

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R2

open Set Topology
open scoped Manifold ContinuousMap
open scoped unitInterval

/-- Local product charts on the unit interval give a product respecting both marked ends. -/
theorem marked_product.{uA, uB, uW, uF} {A : Type uA} {B : Type uB} {W : Type uW}
    [TopologicalSpace A] [TopologicalSpace W] [T2Space W] [CompactSpace W]
    (p : W → I) (i : A → W) (j : B → W) (hi : IsClosedEmbedding i)
    (h0 : range i = p ⁻¹' {0}) (h1 : range j = p ⁻¹' {1})
    (charts : ∀ t : I, ∃ (U : Set I), IsOpen U ∧ t ∈ U ∧ ∃ (F : Type uF) (_ : TopologicalSpace F)
      (e : (p ⁻¹' U) ≃ₜ F × U), ∀ x, (e x).2.val = p x.val) :
    ∃ Φ : W ≃ₜ A × I, (∀ a, Φ (i a) = (a, 0)) ∧ Φ '' range j = univ ×ˢ {1} := by
  classical
  let Fiber (t : I) := {x : W // p x = t}
  let clamp (a b t : I) : I := max a (min b t)
  let Slab (a b : I) : Prop :=
    ∃ f : (t : I) → Fiber a ≃ Fiber (clamp a b t),
      Continuous (fun z : Fiber a × I => (f z.2 z.1).val) ∧
      ∀ x, (f a x).val = x.val
  let fiberCongr {s t : I} (h : s = t) : Fiber s ≃ Fiber t :=
    Equiv.subtypeEquivRight fun x => by rw [h]
  have of_chart {F : Type uF} [TopologicalSpace F] {a b : I}
      (hab : a ≤ b) (U : Set I) (hU : Icc a b ⊆ U)
      (e : (p ⁻¹' U) ≃ₜ F × U) (he : ∀ x, ((e x).2 : I) = p x.val) : Slab a b := by
    have haU : a ∈ U := hU ⟨le_rfl, hab⟩
    have hclampU (t : I) : clamp a b t ∈ U :=
      hU ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    let inChart (t : I) (ht : t ∈ U) (x : Fiber t) : p ⁻¹' U :=
      ⟨x.val, by simpa only [mem_preimage, x.property] using ht⟩
    let coordinate (t : I) (ht : t ∈ U) : Fiber t ≃ F :=
      { toFun := fun x => (e (inChart t ht x)).1
        invFun := fun y => ⟨(e.symm (y, ⟨t, ht⟩)).val, by
          rw [← he (e.symm (y, ⟨t, ht⟩)), e.apply_symm_apply]⟩
        left_inv := fun x => by
          have ht' : (e (inChart t ht x)).2 = (⟨t, ht⟩ : U) :=
            Subtype.ext ((he _).trans x.property)
          apply Subtype.ext
          change (e.symm ((e (inChart t ht x)).1, (⟨t, ht⟩ : U))).val = x.val
          rw [← ht']
          exact congrArg Subtype.val (e.symm_apply_apply (inChart t ht x))
        right_inv := fun y => by
          change (e (e.symm (y, (⟨t, ht⟩ : U)))).1 = y
          rw [e.apply_symm_apply] }
    have hclamp : Continuous (clamp a b) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hin : Continuous (inChart a haU) := continuous_subtype_val.subtype_mk _
    have hfirst : Continuous (fun z : Fiber a × I => (e (inChart a haU z.1)).1) :=
      continuous_fst.comp (e.continuous.comp (hin.comp continuous_fst))
    have hsecond : Continuous (fun z : Fiber a × I => (⟨clamp a b z.2, hclampU z.2⟩ : U)) :=
      (hclamp.comp continuous_snd).subtype_mk _
    refine ⟨fun t => (coordinate a haU).trans (coordinate (clamp a b t) (hclampU t)).symm, ?_, ?_⟩
    · exact continuous_subtype_val.comp (e.symm.continuous.comp (hfirst.prodMk hsecond))
    · intro x
      have ha : (⟨clamp a b a, hclampU a⟩ : U) = ⟨a, haU⟩ :=
        Subtype.ext (by simp [clamp, min_eq_right hab])
      change (e.symm ((e (inChart a haU x)).1, (⟨clamp a b a, hclampU a⟩ : U))).val = x.val
      rw [ha]
      exact congrArg Subtype.val ((coordinate a haU).left_inv x)
  have glue {a b c : I} (hab : a ≤ b) (hbc : b ≤ c) : Slab a b → Slab b c → Slab a c := by
    rintro ⟨f, hf, hf_start⟩ ⟨g, hg, hg_start⟩
    have hleft (t : I) (ht : t ≤ b) : clamp a b t = clamp a c t := by
      simp [clamp, min_eq_right ht, min_eq_right (ht.trans hbc)]
    have hright (t : I) (ht : ¬ t ≤ b) : clamp b c t = clamp a c t := by
      have hbmin : b ≤ min c t := le_min hbc (lt_of_not_ge ht).le
      simp only [clamp, max_eq_right hbmin, max_eq_right (hab.trans hbmin)]
    have hb : clamp a b b = b := by
      simp [clamp, max_eq_right hab]
    let join : Fiber a ≃ Fiber b := (f b).trans (fiberCongr hb)
    have hj : Continuous join := by
      exact (hf.comp (continuous_id.prodMk continuous_const)).subtype_mk
        (fun x => (join x).property)
    have hg' : Continuous (fun z : Fiber a × I => (g z.2 (join z.1)).val) :=
      hg.comp ((hj.comp continuous_fst).prodMk continuous_snd)
    let chart (t : I) : Fiber a ≃ Fiber (clamp a c t) :=
      if ht : t ≤ b then
        (f t).trans (fiberCongr (hleft t ht))
      else
        (join.trans (g t)).trans (fiberCongr (hright t ht))
    have hchart (t : I) (x : Fiber a) :
        (chart t x).val = if t ≤ b then (f t x).val else (g t (join x)).val := by
      by_cases ht : t ≤ b
      · simp only [chart, dif_pos ht, if_pos ht]
        rfl
      · simp only [chart, dif_neg ht, if_neg ht]
        rfl
    refine ⟨chart, ?_, ?_⟩
    · simp only [hchart]
      exact hf.if_le hg' continuous_snd continuous_const fun z hz => by
        rw [hz]
        exact (hg_start (join z.1)).symm
    · intro x
      rw [hchart, if_pos hab]
      exact hf_start x
  have single (a : I) : Slab a a := by
    refine ⟨fun t => fiberCongr (max_eq_left (min_le_left a t)).symm, ?_, ?_⟩
    · exact continuous_subtype_val.comp continuous_fst
    · intro x
      rfl
  have hs : Slab 0 1 := by
    choose U hu ht F top e he using charts
    obtain ⟨t, t0, tm, ⟨N, hN⟩, cover⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hu
      (fun x _ => mem_iUnion.mpr ⟨x, ht x⟩)
    have slabs (n : ℕ) : Slab 0 (t n) := by
      induction n with
      | zero => rw [t0]; exact single 0
      | succ n ih =>
        obtain ⟨u, h⟩ := cover n
        have le := tm (Nat.le_succ n)
        exact glue bot_le le ih (of_chart le (U u) h (e u) (he u))
    simpa only [hN N le_rfl] using slabs N
  let _ : CompactSpace A := hi.compactSpace
  obtain ⟨f, hf, hleft⟩ := hs
  have hbase (x : A) : p (i x) = 0 := by
    have hx : i x ∈ range i := mem_range_self x
    rwa [h0] at hx
  let base (a : A) : Fiber 0 := ⟨i a, hbase a⟩
  have hbase_cont : Continuous base := hi.continuous.subtype_mk _
  have hbase_surj : Function.Surjective base := by
    intro x
    obtain ⟨a, ha⟩ : x.val ∈ range i := by rw [h0]; exact x.property
    exact ⟨a, Subtype.ext ha⟩
  let g (z : A × I) : W := (f z.2 (base z.1)).val
  have hgcont : Continuous g := hf.comp ((hbase_cont.comp continuous_fst).prodMk continuous_snd)
  have height (z : A × I) : p (g z) = z.2 := by
    simpa [g, clamp, min_eq_right (show z.2 ≤ 1 from z.2.property.2)] using (f z.2 (base z.1)).property
  have ginj : Function.Injective g := by
    rintro ⟨a, t⟩ ⟨b, s⟩ h
    have hts : t = s := (height (a, t)).symm.trans ((congrArg p h).trans (height (b, s)))
    subst s
    have hab : base a = base b := (f t).injective (Subtype.ext h)
    exact Prod.ext (hi.injective (congrArg Subtype.val hab)) rfl
  have gsurj : Function.Surjective g := by
    intro x
    let y : Fiber (clamp 0 1 (p x)) := ⟨x, by simp [clamp, min_eq_right (show p x ≤ 1 from (p x).property.2)]⟩
    obtain ⟨z, hz⟩ := (f (p x)).surjective y
    obtain ⟨a, rfl⟩ := hbase_surj z
    exact ⟨(a, p x), congrArg Subtype.val hz⟩
  let E : A × I ≃ₜ W := @Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ _
    (Equiv.ofBijective g ⟨ginj, gsurj⟩) hgcont
  refine ⟨E.symm, fun a => E.symm_apply_eq.mpr (hleft (base a)).symm, ?_⟩
  ext z
  rw [E.symm.image_eq_preimage_symm, h1]
  change p (g z) = 1 ↔ z.1 ∈ univ ∧ z.2 = 1
  rw [height]
  simp

/-- Handle cancellation in a simply connected topological five-dimensional h-cobordism
produces a height with no singular points and with the given incoming and outgoing levels. -/
def H1 : Prop :=
  ∀ (A B W : Type) [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W] [T2Space W]
    [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 5) W] [SimplyConnectedSpace W]
    (i : A → W) (j : B → W),
    IsClosedEmbedding i → IsClosedEmbedding j → Disjoint (range i) (range j) →
    range i ∪ range j = (𝓡∂ 5).boundary W →
    (∃ e : A ≃ₕ W, ⇑e.toFun = i) → (∃ e : B ≃ₕ W, ⇑e.toFun = j) →
    ∃ p : C(W, I), range i = p ⁻¹' {0} ∧ range j = p ⁻¹' {1} ∧
      ∀ w : W, ∃ (O : Set W) (V : Set I), IsOpen O ∧ w ∈ O ∧ IsOpen V ∧
        ∃ e : O ≃ₜ EuclideanSpace ℝ (Fin 4) × V, ∀ x, (e x).2.val = p x.val

/-- The proper topological submersion theorem over the interval with four-dimensional fibers.
A projection chart about each point of the total space yields one over a whole base neighborhood. -/
def H2 : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [T2Space W] [CompactSpace W] (p : C(W, I)),
    (∀ w : W, ∃ (O : Set W) (V : Set I), IsOpen O ∧ w ∈ O ∧ IsOpen V ∧
        ∃ e : O ≃ₜ EuclideanSpace ℝ (Fin 4) × V, ∀ x, (e x).2.val = p x.val) →
    ∀ t : I, ∃ (U : Set I), IsOpen U ∧ t ∈ U ∧ ∃ (F : Type) (_ : TopologicalSpace F)
      (e : (p ⁻¹' U) ≃ₜ F × U), ∀ x, (e x).2.val = p x.val

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1.H2 := by
  intro cancel bundle A B W _ _ _ _ _ _ _ i j hi hj hd hb hei hej
  obtain ⟨p, h0, h1, hlocal⟩ := cancel A B W i j hi hj hd hb hei hej
  exact marked_product p i j hi h0 h1 (bundle W p hlocal)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R2
