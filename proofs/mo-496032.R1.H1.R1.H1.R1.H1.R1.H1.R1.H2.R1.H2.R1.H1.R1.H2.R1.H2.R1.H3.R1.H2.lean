import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Manifold ContDiff Topology
open OMA.S_mo_496032 Set Filter Metric
open OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

namespace OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2

private def boundedSide (A : Set E3) : Set E3 :=
  {p | p ∉ A ∧ Bornology.IsBounded (connectedComponentIn Aᶜ p)}

private def exterior (A : Set E3) : Set (OnePoint E3) :=
  (((↑) : E3 → OnePoint E3) '' boundedSide A)ᶜ

private def HasNeighborhoodRetract {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧
    ∃ R : C(unitInterval × V, V),
      (∀ x : V, R (0, x) = x) ∧
      (∀ x : V, ↑(R (1, x)) ∈ A) ∧
      ∀ (t : unitInterval) (x : V), ↑x ∈ A → R (t, x) = x

private theorem inverseAt {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓘(ℝ, E2)) ∞ S]
    {f ν : S → E3} (hf : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ f)
    (hν : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ ν) (x : S)
    (hinj : Function.Injective (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x))
    (hu : ‖ν x‖ = 1) (horth : ∀ v : E2,
      inner ℝ (ν x) (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v) = 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × S) E3, (0, x) ∈ e.source ∧
      EqOn (fun p : ℝ × S => f p.2 + p.1 • ν p.2) e e.source := by
  let c := chartAt E2 x
  have hx : x ∈ c.source := mem_chart_source E2 x
  let z := c x
  have hz : z ∈ c.target := c.map_source hx
  have hc : ContMDiffAt (𝓘(ℝ, E2)) (𝓘(ℝ, E2)) ∞ (fun y : E2 => c.symm y) z :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz)
  have hfc : ContDiffAt ℝ ∞ (fun y : E2 => f (c.symm y)) z :=
    (hf.contMDiffAt.comp z hc).contDiffAt
  have hnc : ContDiffAt ℝ ∞ (fun y : E2 => ν (c.symm y)) z :=
    (hν.contMDiffAt.comp z hc).contDiffAt
  let D : E2 →L[ℝ] E3 := mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x
  have hdf : HasFDerivAt (fun y => f (c.symm y)) D z := by
    have h := (hf.mdifferentiable (by simp) x).hasMFDerivAt.2
    change HasFDerivWithinAt
      (writtenInExtChartAt (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) x f) D (range (𝓘(ℝ, E2)))
      (extChartAt (𝓘(ℝ, E2)) x x) at h
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ,
      writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, Function.id_comp] at h
    exact h
  let F : ℝ × E2 → E3 := fun p => f (c.symm p.2) + p.1 • ν (c.symm p.2)
  have hF : ContDiffAt ℝ ∞ F (0, z) :=
    (hfc.comp (0, z) contDiffAt_snd).add (contDiffAt_fst.smul (hnc.comp (0, z) contDiffAt_snd))
  let A : (ℝ × E2) →L[ℝ] E3 :=
    (D.comp (ContinuousLinearMap.snd ℝ ℝ E2)) +
    (ContinuousLinearMap.fst ℝ ℝ E2).smulRight (ν x)
  have hA (p : ℝ × E2) : A p = D p.2 + p.1 • ν x := rfl
  have hD : HasFDerivAt F A (0, z) := by
    have hds : HasFDerivAt (Prod.snd : ℝ × E2 → E2)
        (ContinuousLinearMap.snd ℝ ℝ E2) (0, z) := hasFDerivAt_snd
    have hfs : HasFDerivAt (Prod.fst : ℝ × E2 → ℝ)
        (ContinuousLinearMap.fst ℝ ℝ E2) (0, z) := hasFDerivAt_fst
    have fder := hdf.comp ((0 : ℝ), z) hds
    have nder := (hnc.differentiableAt (by simp)).hasFDerivAt.comp
      ((0 : ℝ), z) hds
    have qs := hfs.smul nder
    have hsum := fder.add qs
    change HasFDerivAt F _ _ at hsum
    simpa [A, z, c.left_inv hx] using hsum
  have hi : Function.Injective A := by
    intro p q hpq
    change A p = A q at hpq
    rw [hA, hA] at hpq
    change ∀ v, inner ℝ (ν x) (D v) = 0 at horth
    have hin (v : E2) (s : ℝ) : inner ℝ (ν x) (D v + s • ν x) = s := by
      rw [inner_add_right, horth, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
      simp
    have hi₁ : p.1 = q.1 := by
      simpa only [hin] using congrArg (inner ℝ (ν x)) hpq
    have heq : D p.2 = D q.2 := add_right_cancel (by simpa only [hi₁] using hpq)
    have hi₂ : p.2 = q.2 := hinj heq
    exact Prod.ext hi₁ hi₂
  have hdim : Module.finrank ℝ (ℝ × E2) = Module.finrank ℝ E3 := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hs : Function.Surjective A :=
    (A.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  let L := (LinearEquiv.ofBijective A.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  have hdL : HasFDerivAt F (L : (ℝ × E2) →L[ℝ] E3) (0, z) := hD
  let j := hF.toOpenPartialHomeomorph F hdL (by simp : (∞ : ℕ∞ω) ≠ 0)
  let i := (OpenPartialHomeomorph.refl ℝ).prod c
  have hs₁ : (0, x) ∈ i.source := ⟨mem_univ _, hx⟩
  have hs₂ : i (0, x) ∈ j.source := hF.mem_toOpenPartialHomeomorph_source hdL _
  refine ⟨i.trans j, ⟨hs₁, hs₂⟩, ?_⟩
  intro p hp
  have hp₁ : p.2 ∈ c.source := hp.1.2
  change _ = j (i p)
  rw [hF.toOpenPartialHomeomorph_coe]
  change _ = f (c.symm (c p.2)) + p.1 • ν (c.symm (c p.2))
  rw [c.left_inv hp₁]

private theorem retractExterior {X : Type} [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A) (hAB : frontier A ⊆ B) (hBA : B ⊆ A)
    (h : HasNeighborhoodRetract B) : HasNeighborhoodRetract A := by
  classical
  obtain ⟨W, hW, hBW, H, Hzero, Hone, Hfix⟩ := h
  let V := A ∪ W
  have hV : IsOpen V := by
    have eq : V = interior A ∪ W := by
      refine Subset.antisymm ?_ (union_subset_union interior_subset Subset.rfl)
      rintro x (hx | hx)
      · by_cases hi : x ∈ interior A
        · exact Or.inl hi
        · exact Or.inr (hBW (hAB ⟨subset_closure hx, hi⟩))
      · exact Or.inr hx
    rw [eq]
    exact isOpen_interior.union hW
  let g : unitInterval × V → X := fun p => p.2
  have hg : Continuous g := continuous_subtype_val.comp continuous_snd
  let P := g ⁻¹' A
  have hP : IsClosed P := hA.preimage hg
  have hmap (p : unitInterval × V) (hp : p ∈ closure Pᶜ) : g p ∈ closure Aᶜ := by
    exact map_mem_closure hg hp (fun _ hx => hx)
  have hn : closure Pᶜ ⊆ g ⁻¹' W := by
    intro p hp
    rcases p.2.property with hx | hx
    · exact hBW (hAB (by
        rw [frontier_eq_closure_inter_closure]
        exact ⟨subset_closure hx, hmap p hp⟩))
    · exact hx
  let b : unitInterval × V → X := fun p =>
    if hw : g p ∈ W then ↑(H (p.1, ⟨g p, hw⟩)) else g p
  have hb : ContinuousOn b (g ⁻¹' W) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let q : (g ⁻¹' W) → unitInterval × W := fun p =>
      (p.1.1, ⟨g p.1, p.2⟩)
    have hq : Continuous q := (continuous_fst.comp continuous_subtype_val).prodMk
      ((hg.comp continuous_subtype_val).subtype_mk _)
    refine (continuous_subtype_val.comp (H.continuous.comp hq)).congr ?_
    intro p
    simp [b, q, show g p.1 ∈ W from p.property]
  have hagree : ∀ p ∈ frontier P, g p = b p := by
    intro p hp
    rw [frontier_eq_closure_inter_closure, hP.closure_eq] at hp
    have hw := hn hp.2
    have hbp : g p ∈ B := by
      apply hAB
      rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure hp.1, hmap p hp.2⟩
    simpa [b, show g p ∈ W from hw] using
      (congrArg Subtype.val (Hfix p.1 ⟨g p, hw⟩ hbp)).symm
  let r : unitInterval × V → X := P.piecewise g b
  have hr : Continuous r := continuous_piecewise hagree hg.continuousOn (hb.mono hn)
  have hrv (p : unitInterval × V) : r p ∈ V := by
    by_cases hp : g p ∈ A
    · simpa [r, P, hp] using (show g p ∈ V from p.2.property)
    · have hw : g p ∈ W := p.2.property.resolve_left hp
      simpa [r, P, hp, b, hw] using
        (show (H (p.1, ⟨g p, hw⟩) : X) ∈ V from Or.inr (H (p.1, ⟨g p, hw⟩)).property)
  refine ⟨V, hV, subset_union_left, ⟨fun p => ⟨r p, hrv p⟩, hr.subtype_mk _⟩, ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    change r (0, x) = x
    by_cases hx : (x : X) ∈ A
    · simp [r, P, g, hx]
    · have hw : (x : X) ∈ W := x.property.resolve_left hx
      simp [r, P, g, b, hx, hw, Hzero]
  · intro x
    change r (1, x) ∈ A
    by_cases hx : (x : X) ∈ A
    · simp [r, P, g, hx]
    · have hw : (x : X) ∈ W := x.property.resolve_left hx
      simpa [r, P, g, b, hx, hw] using hBA (Hone ⟨x, hw⟩)
  · intro t x hx
    apply Subtype.ext
    change r (t, x) = x
    simp [r, P, g, hx]

private theorem uniformStrip {S E : Type} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace E] [T2Space E] (F : ℝ × S → E) (hF : Continuous F)
    (h₀ : Function.Injective (fun x : S => F (0, x)))
    (hloc : ∀ x : S, ∃ W ∈ 𝓝 ((0 : ℝ), x), InjOn F W) :
    ∃ r > 0, InjOn F (ball (0 : ℝ) r ×ˢ (univ : Set S)) := by
  let P (t : ℝ × ℝ) (x : S × S) :=
    F (t.1, x.1) = F (t.2, x.2) → (t.1, x.1) = (t.2, x.2)
  let f₁ : (ℝ × ℝ) × (S × S) → ℝ × S := fun p => (p.1.1, p.2.1)
  let f₂ : (ℝ × ℝ) × (S × S) → ℝ × S := fun p => (p.1.2, p.2.2)
  have hc₁ : Continuous f₁ := (continuous_fst.comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd)
  have hc₂ : Continuous f₂ := (continuous_snd.comp continuous_fst).prodMk
    (continuous_snd.comp continuous_snd)
  have hnear : ∀ᶠ t in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ x ∈ (univ : Set (S × S)), P t x := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    rintro ⟨x, y⟩ _
    by_cases hxy : x = y
    · subst y
      obtain ⟨W, hW, hinj⟩ := hloc x
      filter_upwards [hc₁.continuousAt.preimage_mem_nhds hW,
        hc₂.continuousAt.preimage_mem_nhds hW] with p h₁ h₂
      exact fun h => hinj h₁ h₂ h
    · have hne := (isOpen_ne_fun (hF.comp hc₁) (hF.comp hc₂)).mem_nhds
        (show ((0, 0), (x, y)) ∈ {p | (F ∘ f₁) p ≠ (F ∘ f₂) p} from h₀.ne hxy)
      filter_upwards [hne] with p hp
      exact fun h => (hp h).elim
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨r, hr, ?_⟩
  rintro ⟨t, x⟩ ht ⟨u, y⟩ hu h
  have hdist : (t, u) ∈ ball ((0 : ℝ), (0 : ℝ)) r := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨ht.1, hu.1⟩
  exact hb hdist (x, y) (mem_univ _) h


private theorem retractImage {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Topology.IsOpenEmbedding f) {A : Set X} (hA : HasNeighborhoodRetract A) :
    HasNeighborhoodRetract (f '' A) := by
  obtain ⟨V, hV, hAV, H, Hzero, Hone, Hfix⟩ := hA
  let e := hf.isEmbedding.homeomorphImage V
  let q : unitInterval × (f '' V) → unitInterval × V := fun p => (p.1, e.symm p.2)
  have hq : Continuous q := continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)
  let R : C(unitInterval × (f '' V), f '' V) :=
    ⟨fun p => e (H (q p)), e.continuous.comp (H.continuous.comp hq)⟩
  have he (x : V) : (e x : Y) = f x := rfl
  have hef (x : f '' V) : f (e.symm x) = x := by rw [← he, e.apply_symm_apply]
  refine ⟨f '' V, hf.isOpenMap V hV, image_mono hAV, R, ?_, ?_, ?_⟩
  · intro x
    change e (H (0, e.symm x)) = x
    rw [Hzero, e.apply_symm_apply]
  · intro x
    exact ⟨H (1, e.symm x), Hone _, (he _).symm⟩
  · intro t x hx
    obtain ⟨y, hy, hxy⟩ := hx
    have eq : y = (e.symm x : X) := hf.injective (hxy.trans (hef x).symm)
    have hm : (e.symm x : X) ∈ A := eq ▸ hy
    change e (H (t, e.symm x)) = x
    rw [Hfix _ _ hm, e.apply_symm_apply]

private theorem retractOfCharts {S E : Type} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace E] [T2Space E] (F : ℝ × S → E) (hF : Continuous F)
    (h₀ : Function.Injective (fun x : S => F (0, x)))
    (hcharts : ∀ x : S, ∃ e : OpenPartialHomeomorph (ℝ × S) E, (0, x) ∈ e.source ∧
      EqOn F e e.source) : HasNeighborhoodRetract (range (fun x : S => F (0, x))) := by
  choose charts hsource heq using hcharts
  have hLoc (x : S) : ∃ W ∈ 𝓝 ((0 : ℝ), x), InjOn F W :=
    ⟨_, (charts x).open_source.mem_nhds (hsource x), (charts x).injOn.congr (heq x).symm⟩
  obtain ⟨r₁, hr₁, hinj⟩ := uniformStrip F hF h₀ hLoc
  let G : Set (ℝ × S) := ⋃ x, (charts x).source
  have hG : IsOpen G := isOpen_iUnion fun x => (charts x).open_source
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set S), (t, x) ∈ G := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    exact hG.mem_nhds (mem_iUnion.mpr ⟨x, hsource x⟩)
  obtain ⟨r₂, hr₂, hsmall⟩ := Metric.mem_nhds_iff.mp hnear
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let V := ball (0 : ℝ) r ×ˢ (univ : Set S)
  have hV : IsOpen V := isOpen_ball.prod isOpen_univ
  have hVinj : InjOn F V :=
    hinj.mono (prod_mono (ball_subset_ball (min_le_left _ _)) Subset.rfl)
  have hVG : V ⊆ G := fun p hp => hsmall (ball_subset_ball (min_le_right _ _) hp.1) _ (mem_univ _)
  let k : V → E := fun p => F p
  have hk : Continuous k := hF.comp continuous_subtype_val
  have hki : Function.Injective k := fun p q eq => Subtype.ext (hVinj p.2 q.2 eq)
  have hko : IsOpenMap k := by
    intro A hA
    let B := (Subtype.val : V → ℝ × S) '' A
    have hB : IsOpen B := hV.isOpenEmbedding_subtypeVal.isOpenMap _ hA
    have hBG : B ⊆ G := (image_subset_iff.mpr fun p _ => p.property).trans hVG
    have eq : k '' A = ⋃ x, charts x '' (B ∩ (charts x).source) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hpB : (p : ℝ × S) ∈ B := ⟨p, hp, rfl⟩
        obtain ⟨x, hx⟩ := mem_iUnion.mp (hBG hpB)
        exact mem_iUnion.mpr ⟨x, p, ⟨hpB, hx⟩, (heq x hx).symm⟩
      · intro hy
        obtain ⟨x, p, ⟨⟨q, hq, rfl⟩, hp⟩, rfl⟩ := mem_iUnion.mp hy
        exact ⟨q, hq, heq x hp⟩
    rw [eq]
    exact isOpen_iUnion fun x =>
      (charts x).isOpen_image_of_subset_source (hB.inter (charts x).open_source) inter_subset_right
  let W := range k
  let e : V ≃ₜ W := (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hk hki hko).isEmbedding.toHomeomorph
  have he (x : V) : (e x : E) = F x := rfl
  have hW : IsOpen W := by simpa only [image_univ] using hko univ isOpen_univ
  let zeroAt (x : S) : V := ⟨(0, x), mem_ball_self hr, mem_univ _⟩
  let squeeze : unitInterval × V → ℝ × S := fun p => ((1 - (p.1 : ℝ)) * p.2.val.1, p.2.val.2)
  have hs : Continuous squeeze := (((continuous_const.sub
    (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have hsV (p : unitInterval × V) : squeeze p ∈ V := by
    refine ⟨?_, mem_univ _⟩
    have hp := p.2.property.1
    rw [mem_ball, Real.dist_eq, sub_zero] at hp ⊢
    change |(1 - (p.1 : ℝ)) * p.2.val.1| < r
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr p.1.property.2)]
    refine lt_of_le_of_lt ?_ hp
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show 1 - (p.1 : ℝ) ≤ 1 by linarith [p.1.property.1]) (abs_nonneg p.2.val.1)
  let s : C(unitInterval × V, V) := ⟨fun p => ⟨squeeze p, hsV p⟩, hs.subtype_mk _⟩
  have s₀ (p : V) : s (0, p) = p := by
    apply Subtype.ext
    simp [s, squeeze]
  have s₁ (p : V) : s (1, p) = zeroAt p.val.2 := by
    apply Subtype.ext
    simp [s, squeeze, zeroAt]
  have sz (t : unitInterval) (x : S) : s (t, zeroAt x) = zeroAt x := by
    apply Subtype.ext
    simp [s, squeeze, zeroAt]
  let q : unitInterval × W → unitInterval × V := fun p => (p.1, e.symm p.2)
  have hq : Continuous q := continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)
  let R : C(unitInterval × W, W) := ⟨fun p => e (s (q p)), e.continuous.comp (s.continuous.comp hq)⟩
  refine ⟨W, hW, ?_, R, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨zeroAt x, rfl⟩
  · intro p
    change e (s (0, e.symm p)) = p
    rw [s₀, e.apply_symm_apply]
  · intro p
    change (e (s (1, e.symm p)) : E) ∈ range _
    rw [s₁, he]
    exact mem_range_self _
  · intro t p hp
    obtain ⟨x, hxp⟩ := hp
    have eq : e.symm p = zeroAt x := by
      apply e.injective
      apply Subtype.ext
      rw [e.apply_symm_apply, he]
      exact hxp.symm
    change e (s (t, e.symm p)) = p
    rw [eq, sz, ← eq, e.apply_symm_apply]

private def unboundedSide (A : Set E3) : Set E3 :=
  {p | p ∉ A ∧ ¬ Bornology.IsBounded (connectedComponentIn Aᶜ p)}

private theorem unboundedOpen {A : Set E3} (hA : IsClosed A) : IsOpen (unboundedSide A) := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  refine mem_of_superset (hA.isOpen_compl.connectedComponentIn.mem_nhds
    (mem_connectedComponentIn hp.1)) ?_
  intro q hq
  exact ⟨connectedComponentIn_subset Aᶜ p hq, by
    rw [← connectedComponentIn_eq hq]
    exact hp.2⟩

private theorem boundaryExterior {A : Set E3} (hA : IsClosed A)
    (hU : IsCompact (closure (boundedSide A))) :
    frontier (exterior A) ⊆ ((↑) : E3 → OnePoint E3) '' A := by
  have hClosed : IsClosed (exterior A) :=
    (OnePoint.isOpenMap_coe _ (openSide hA)).isClosed_compl
  intro p hp
  rw [frontier, hClosed.closure_eq] at hp
  induction p using OnePoint.rec with
  | infty =>
    have hN : IsOpen (((↑) : E3 → OnePoint E3) '' closure (boundedSide A))ᶜ :=
      (OnePoint.isClosed_image_coe.mpr ⟨isClosed_closure, hU⟩).isOpen_compl
    have hsub : (((↑) : E3 → OnePoint E3) '' closure (boundedSide A))ᶜ ⊆ exterior A :=
      compl_subset_compl.mpr (image_mono subset_closure)
    have hi : OnePoint.infty ∈ interior (exterior A) :=
      interior_maximal hsub hN OnePoint.infty_notMem_image_coe
    exact (hp.2 hi).elim
  | coe p =>
    by_contra hn
    have hpA : p ∉ A := fun h => hn ⟨p, h, rfl⟩
    have hb : p ∈ unboundedSide A := ⟨hpA, fun h => hp.1 ⟨p, ⟨hpA, h⟩, rfl⟩⟩
    have hsub : ((↑) : E3 → OnePoint E3) '' unboundedSide A ⊆ exterior A := by
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      have eq : y = x := OnePoint.coe_injective heq
      exact hx.2 ((eq ▸ hy : x ∈ boundedSide A).2)
    exact hp.2 (interior_maximal hsub (OnePoint.isOpenMap_coe _ (unboundedOpen hA)) ⟨p, hb, rfl⟩)

private theorem endpointRetract {S : Type} [TopologicalSpace S] [CompactSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓘(ℝ, E2)) ∞ S]
    {f ν : S → E3} (hf : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ f)
    (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x))
    (hν : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ ν)
    (hn : ∀ x, ‖ν x‖ = 1 ∧ ∀ v : E2,
      inner ℝ (ν x) (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v) = 0)
    (hU : IsCompact (closure (boundedSide (range f)))) :
    HasNeighborhoodRetract (exterior (range f)) := by
  let F : ℝ × S → E3 := fun p => f p.2 + p.1 • ν p.2
  have hF : Continuous F := (hf.continuous.comp continuous_snd).add
    (continuous_fst.smul (hν.continuous.comp continuous_snd))
  have h₀ : (fun x : S => F (0, x)) = f := by ext x; simp [F]
  have hcharts (x : S) := inverseAt hf hν x (hd x) (hn x).1 (hn x).2
  have h := retractOfCharts F hF (by simpa only [h₀] using hinj) hcharts
  rw [h₀] at h
  have hA := (isCompact_range hf.continuous).isClosed
  have hClosed : IsClosed (exterior (range f)) :=
    (OnePoint.isOpenMap_coe _ (openSide hA)).isClosed_compl
  refine retractExterior hClosed (boundaryExterior hA hU) ?_
    (retractImage OnePoint.isOpenEmbedding_coe h)
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  have eq : y = x := OnePoint.coe_injective heq
  exact (eq ▸ hy : x ∈ boundedSide (range f)).1 hx

end OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro S _ _ _ _ _ _ _ f ν hf hinj hν hn hU
  exact OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.endpointRetract hf.1 hinj hf.2 hν hn hU
