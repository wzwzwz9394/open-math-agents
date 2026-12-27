import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory Set Topology Filter
open scoped Pointwise

theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro A gA tA tgA lc sc t2 mA bA Γ hdisc hcomp mQ bQ
  let q : A → A ⧸ Γ := QuotientGroup.mk
  have hopen : IsOpenMap q := QuotientGroup.isOpenMap_coe
  have hcon : Continuous q := QuotientGroup.continuous_mk
  have hopen1 : IsOpen ({1} : Set Γ) := isOpen_discrete _
  obtain ⟨W, hW, hWpre⟩ := isOpen_induced_iff.mp hopen1
  have h1W : (1 : A) ∈ W := by
    change (1 : Γ) ∈ Subtype.val ⁻¹' W
    rw [hWpre]
    simp
  have hcont : Continuous (fun z : A × A => z.1⁻¹ * z.2) :=
    continuous_fst.inv.mul continuous_snd
  have hmem : (fun z : A × A => z.1⁻¹ * z.2) ⁻¹' W ∈ 𝓝 ((1 : A), (1 : A)) :=
    (hcont.isOpen_preimage W hW).mem_nhds (by simpa using h1W)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
  obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := hmem
  obtain ⟨V, hVsub, hV, h1V⟩ := mem_nhds_iff.mp (inter_mem hU₁ hU₂)
  obtain ⟨K, hKc, h1K, hKV⟩ := exists_compact_subset hV h1V
  let U := interior K
  have hU : IsOpen U := isOpen_interior
  have h1U : (1 : A) ∈ U := h1K
  have hUsub : U ⊆ U₁ ∩ U₂ := interior_subset.trans (hKV.trans hVsub)
  let T (a : A) : Set A := (a * ·) '' U
  have hTopen (a : A) : IsOpen (T a) :=
    (Homeomorph.mulLeft a).isOpenMap _ hU
  have haT (a : A) : a ∈ T a := ⟨1, h1U, mul_one a⟩
  have hinj (a : A) : Set.InjOn q (T a) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    have hm : (a * x)⁻¹ * (a * y) ∈ Γ := QuotientGroup.eq.mp h
    have hm' : x⁻¹ * y ∈ Γ := by simpa [mul_assoc] using hm
    have hxy : (x, y) ∈ U₁ ×ˢ U₂ := ⟨(hUsub hx).1, (hUsub hy).2⟩
    have hWxy : x⁻¹ * y ∈ W := hsub hxy
    have hh : (⟨x⁻¹ * y, hm'⟩ : Γ) ∈ (Subtype.val : Γ → A) ⁻¹' W := hWxy
    rw [hWpre, Set.mem_singleton_iff] at hh
    have heq : x⁻¹ * y = 1 := congrArg Subtype.val hh
    exact congrArg (a * ·) (inv_mul_eq_one.mp heq)
  have hcover : (Set.univ : Set (A ⧸ Γ)) ⊆ ⋃ a, q '' T a := by
    intro z _
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
    exact mem_iUnion.mpr ⟨a, a, haT a, rfl⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun a => q '' T a)
    (fun a => hopen _ (hTopen a)) hcover
  -- The quotient map is an open embedding on each translate of the small neighborhood.
  have localSection (a : A) : ∃ f : (A ⧸ Γ) → A, Measurable f ∧
      ∀ z ∈ q '' T a, q (f z) = z ∧ f z ∈ (a * ·) '' K := by
    let j : T a → A ⧸ Γ := q ∘ Subtype.val
    have hj : IsOpenEmbedding j := .of_continuous_injective_isOpenMap
      (hcon.comp continuous_subtype_val)
      (fun x y hxy => Subtype.ext (hinj a x.property y.property hxy))
      (hopen.comp (hTopen a).isOpenEmbedding_subtypeVal.isOpenMap)
    have hjm : MeasurableEmbedding j := hj.measurableEmbedding
    obtain ⟨f, hf, hfj⟩ := hjm.exists_measurable_extend
      (measurable_subtype_coe : Measurable (Subtype.val : T a → A)) (fun _ => ⟨(1 : A)⟩)
    refine ⟨f, hf, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    have hfx : f (q x) = x := congrFun hfj ⟨x, hx⟩
    rw [hfx]
    exact ⟨rfl, image_mono interior_subset hx⟩
  have glue (F : Finset A) : ∃ f : (A ⧸ Γ) → A, Measurable f ∧
      ∀ z ∈ ⋃ a ∈ F, q '' T a, q (f z) = z ∧ f z ∈ ⋃ a ∈ F, (a * ·) '' K := by
    induction F using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, measurable_const, by simp⟩
    | insert a F ha ih =>
      obtain ⟨f, hf, hfx⟩ := localSection a
      obtain ⟨f', hf', hfx'⟩ := ih
      have hm := (hopen _ (hTopen a)).measurableSet
      refine ⟨(q '' T a).piecewise f f', hf.piecewise hm hf', ?_⟩
      intro z hz
      by_cases hz' : z ∈ q '' T a
      · rw [Set.piecewise_eq_of_mem _ _ _ hz']
        refine ⟨(hfx z hz').1, mem_iUnion₂.mpr ?_⟩
        exact ⟨a, Finset.mem_insert_self a F, (hfx z hz').2⟩
      · rw [Set.piecewise_eq_of_notMem _ _ _ hz']
        obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp hz
        have hbne : b ≠ a := fun he => hz' (he ▸ hzb)
        have hbF := (Finset.mem_insert.mp hb).resolve_left hbne
        obtain ⟨h, hmem⟩ := hfx' z (mem_iUnion₂.mpr ⟨b, hbF, hzb⟩)
        obtain ⟨d, hd, hzd⟩ := mem_iUnion₂.mp hmem
        exact ⟨h, mem_iUnion₂.mpr ⟨d, Finset.mem_insert_of_mem hd, hzd⟩⟩
  obtain ⟨s, hs, hs'⟩ := glue S
  refine ⟨s, hs, fun z => (hs' z (hS (mem_univ z))).1,
    ⋃ a ∈ S, (a * ·) '' K, ?_, ?_⟩
  · exact S.finite_toSet.isCompact_biUnion (fun a _ =>
      hKc.image (continuous_const.mul continuous_id))
  · rintro _ ⟨z, rfl⟩
    exact (hs' z (hS (mem_univ z))).2
