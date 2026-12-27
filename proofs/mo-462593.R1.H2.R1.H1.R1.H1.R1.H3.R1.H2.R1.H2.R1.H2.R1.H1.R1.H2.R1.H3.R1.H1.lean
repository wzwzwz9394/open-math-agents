import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory Set Filter
open scoped Pointwise Topology

private theorem denseRightNull {R : Type} [Group R] [TopologicalSpace R]
    [IsTopologicalGroup R] [LocallyCompactSpace R] [SecondCountableTopology R] [T2Space R]
    [MeasurableSpace R] [BorelSpace R]
    (D : Set R) (hD : Dense D) (s : Set R) (hs : MeasurableSet s)
    (hinv : ∀ d ∈ D, ∀ v, v * d ∈ s ↔ v ∈ s) :
    Measure.haar s = 0 ∨ Measure.haar sᶜ = 0 := by
  classical
  let ξ : Measure R := Measure.haar
  change ξ s = 0 ∨ ξ sᶜ = 0
  by_contra h
  push Not at h
  obtain ⟨hpos, hneg⟩ := h
  -- If both sides have positive measure, a right translate overlaps the opposite side.
  have hE : ∃ a : R, ξ (s ∩ (fun v => v * a) ⁻¹' sᶜ) ≠ 0 := by
    by_contra hn
    push Not at hn
    have haux : ∀ᵐ a ∂ξ, ∀ᵐ v ∂ξ, ¬ (v ∈ s ∧ v * a ∈ sᶜ) :=
      Eventually.of_forall fun a => ae_iff.mpr (by
        have he : {v : R | ¬ ¬ (v ∈ s ∧ v * a ∈ sᶜ)} =
            s ∩ (fun v => v * a) ⁻¹' sᶜ := by ext x; simp
        rw [he]
        exact hn a)
    have hm : MeasurableSet {p : R × R | ¬ (p.2 ∈ s ∧ p.2 * p.1 ∈ sᶜ)} :=
      (hs.preimage measurable_snd |>.inter (hs.compl.preimage
        (measurable_snd.mul measurable_fst))).compl
    have hswap := (Measure.ae_ae_comm hm).mp haux
    have hv : ∀ᵐ v ∂ξ, v ∉ s := hswap.mono fun v hv hvs => by
      have hnsa : ∀ᵐ a ∂ξ, v * a ∉ sᶜ := hv.mono fun a ha hnot => ha ⟨hvs, hnot⟩
      exact hneg (by
        have hmap := ae_iff.mp hnsa
        rw [← (measurePreserving_mul_left ξ v).measure_preimage hs.compl.nullMeasurableSet]
        have he : {a : R | ¬ v * a ∉ sᶜ} = (fun a => v * a) ⁻¹' sᶜ := by
          ext x
          simp
        rwa [he] at hmap)
    exact hpos (by simpa using ae_iff.mp hv)
  obtain ⟨a, ha⟩ := hE
  let E := s ∩ (fun v => v * a) ⁻¹' sᶜ
  have hmE : MeasurableSet E := hs.inter (hs.compl.preimage (measurable_mul_const a))
  let V := Inv.inv ⁻¹' E
  have hmV : MeasurableSet V := hmE.preimage measurable_inv
  have hV : ξ V ≠ 0 := fun hzero => ha (by
    have h := (quasiMeasurePreserving_inv ξ).absolutelyContinuous hzero
    rw [Measure.map_apply measurable_inv hmV] at h
    change ξ E = 0
    simpa [V, preimage_preimage, Function.comp_def] using h)
  have hN : V / V ∈ 𝓝 (1 : R) := Measure.div_mem_nhds_one_of_haar_pos ξ V hmV (pos_iff_ne_zero.mpr hV)
  have hNa : (fun b : R => b * a⁻¹) ⁻¹' (V / V) ∈ 𝓝 a :=
    ((continuous_id.mul continuous_const).continuousAt (x := a)).preimage_mem_nhds
      (by simpa using hN)
  obtain ⟨d, hda, hd⟩ := (mem_closure_iff_nhds.mp (hD a)) _ hNa
  have hdV : d * a⁻¹ ∈ V / V := hda
  rcases hdV with ⟨v, hv, w, hw, heq⟩
  change v / w = d * a⁻¹ at heq
  have hvE : v⁻¹ ∈ E := hv
  have hwE : w⁻¹ ∈ E := hw
  have he : v⁻¹ * d = w⁻¹ * a := by
    calc
      v⁻¹ * d = v⁻¹ * ((d * a⁻¹) * a) := by simp
      _ = w⁻¹ * a := by rw [← heq, div_eq_mul_inv]; simp [mul_assoc]
  have hvd := (hinv d hd v⁻¹).mpr hvE.1
  have hwna : w⁻¹ * a ∉ s := hwE.2
  exact hwna (he ▸ hvd)

private theorem aeMemIff {S X : Type} [MeasurableSpace S] [MeasurableSpace X]
    {s : Set X} (hs : MeasurableSet s) {f g : S → X} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | (f x ∈ s) = (g x ∈ s)} := by
  have h : {x | (f x ∈ s) = (g x ∈ s)} =
      (f ⁻¹' s ∩ g ⁻¹' s) ∪ ((f ⁻¹' s)ᶜ ∩ (g ⁻¹' s)ᶜ) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff, eq_iff_iff]
    tauto
  rw [h]
  exact ((hs.preimage hf).inter (hs.preimage hg)).union
    ((hs.preimage hf).compl.inter (hs.preimage hg).compl)

private theorem aeRightTranslate {L : Type} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L] [T2Space L]
    [MeasurableSpace L] [BorelSpace L] (h : L) (u : Set L) (hu : MeasurableSet u) :
    Measure.haar ((fun a => a * h) ⁻¹' u) = 0 ↔ Measure.haar u = 0 := by
  let ξ : Measure L := Measure.haar
  constructor
  · intro h0
    have h' := (quasiMeasurePreserving_mul_right ξ h⁻¹).absolutelyContinuous h0
    rw [Measure.map_apply (measurable_mul_const _) (hu.preimage (measurable_mul_const _))] at h'
    simpa [preimage_preimage, Function.comp_def] using h'
  · intro h0
    have h' := (quasiMeasurePreserving_mul_right ξ h).absolutelyContinuous h0
    rwa [Measure.map_apply (measurable_mul_const _) hu] at h'

private theorem ergodicFirst {L R X G : Type} [Group L] [Group R] [Group G]
    [TopologicalSpace L] [TopologicalSpace R] [IsTopologicalGroup L] [IsTopologicalGroup R]
    [LocallyCompactSpace L] [LocallyCompactSpace R] [SecondCountableTopology L]
    [SecondCountableTopology R] [T2Space L] [T2Space R]
    [MeasurableSpace L] [MeasurableSpace R] [BorelSpace L] [BorelSpace R]
    [MeasurableSpace X] [MulAction (L × R) X] [MeasurableSMul₂ (L × R) X]
    (ρ : Measure X) [SFinite ρ] [SMulInvariantMeasure (L × R) X ρ] (x₀ : X)
    (horbit : ∀ x : X, ∃ a : L × R, a • x₀ = x)
    (l : G →* L) (r : G →* R) (hr : DenseRange r)
    (hfix : ∀ g : G, (l g, r g) • x₀ = x₀) :
    letI : MulAction L X := MulAction.compHom X (MonoidHom.inl L R)
    ErgodicSMul L X ρ := by
  classical
  letI : MulAction L X := MulAction.compHom X (MonoidHom.inl L R)
  letI : SMulInvariantMeasure L X ρ :=
    ⟨fun a s hs => SMulInvariantMeasure.measure_preimage_smul (a, (1 : R)) hs⟩
  refine ⟨fun {s} hs hInv => ?_⟩
  have hInv' (a : L) : ∀ᵐ x ∂ρ, ((a, (1 : R)) • x ∈ s) = (x ∈ s) := hInv a
  let ξ : Measure L := Measure.haar
  let ζ : Measure R := Measure.haar
  -- Replace the almost invariant set by a pointwise invariant representative.
  let C (x : X) : Set L := (fun a : L => (a, (1 : R)) • x) ⁻¹' s
  let t : Set X := {x | ξ (C x) ≠ 0}
  have hC : ∀ x, MeasurableSet (C x) := fun x =>
    hs.preimage ((measurable_id.prodMk measurable_const).smul measurable_const)
  have hm : Measurable (fun x => ξ (C x)) :=
    measurable_measure_prodMk_left
      (s := (fun p : X × L => (p.2, (1 : R)) • p.1) ⁻¹' s)
      (hs.preimage ((measurable_snd.prodMk measurable_const).smul measurable_fst))
  have ht : MeasurableSet t := (hm (measurableSet_singleton 0)).compl
  have hts : t =ᵐ[ρ] s := by
    have hmEq : MeasurableSet {p : L × X | (((p.1, (1 : R)) • p.2) ∈ s) = (p.2 ∈ s)} :=
      aeMemIff hs ((measurable_fst.prodMk measurable_const).smul measurable_snd) measurable_snd
    have h := (Measure.ae_ae_comm hmEq).mp (Eventually.of_forall hInv' :
      ∀ᵐ a ∂ξ, ∀ᵐ x ∂ρ, (((a, (1 : R)) • x) ∈ s) = (x ∈ s))
    filter_upwards [h] with x hx
    change (ξ (C x) ≠ 0) = (x ∈ s)
    by_cases hxS : x ∈ s
    · have hfull : C x =ᵐ[ξ] (univ : Set L) := hx.mono fun a ha => by
        change ((a, (1 : R)) • x ∈ s) = True
        simpa [hxS] using ha
      rw [measure_congr hfull]
      simp only [hxS, eq_true, ne_eq, Measure.measure_univ_eq_zero]
      exact eq_true (NeZero.ne ξ)
    · have hzero : C x =ᵐ[ξ] (∅ : Set L) := hx.mono fun a ha => by
        change ((a, (1 : R)) • x ∈ s) = False
        simpa [hxS] using ha
      simp [measure_congr hzero, hxS]
  have htInv (u : L) (x : X) : (u, (1 : R)) • x ∈ t ↔ x ∈ t := by
    have hpre : C ((u, (1 : R)) • x) = (fun a => a * u) ⁻¹' C x := by
      ext a
      simp [C, ← mul_smul]
    simpa only [t, Set.mem_ofPred_eq, hpre] using (aeRightTranslate u (C x) (hC x)).not
  -- Restrict the representative to the orbit of the second factor.
  let v : Set R := (fun b : R => ((1 : L), b) • x₀) ⁻¹' t
  have hv : MeasurableSet v :=
    ht.preimage ((measurable_const.prodMk measurable_id).smul measurable_const)
  have hsplit (a : L) (b : R) : (a, b) • x₀ ∈ t ↔ b ∈ v := by
    simpa [v, ← mul_smul] using htInv a (((1 : L), b) • x₀)
  have hvInv (d : R) (hd : d ∈ range r) (b : R) : b * d ∈ v ↔ b ∈ v := by
    rcases hd with ⟨g, rfl⟩
    rw [← hsplit (l g) (b * r g)]
    change (l g, b * r g) • x₀ ∈ t ↔ ((1 : L), b) • x₀ ∈ t
    have he : (l g, b * r g) • x₀ = ((1 : L), b) • x₀ := by
      simpa [← mul_smul] using congrArg (fun x => ((1 : L), b) • x) (hfix g)
    rw [he]
  have hvConst : EventuallyConst v (ae ζ) := by
    apply (eventuallyConst_pred (p := fun a : R => a ∈ v)).mpr
    rcases denseRightNull (range r) hr v hv hvInv with hnull | hconull
    · right
      rw [ae_iff]
      have he : {a : R | ¬ ¬ a ∈ v} = v := by ext a; simp
      rw [he]
      exact hnull
    · left
      rw [ae_iff]
      exact hconull
  obtain ⟨c, hc⟩ := hvConst.eventuallyEq_const
  have hAt (x : X) : ∀ᵐ a ∂ξ.prod ζ, (a • x ∈ t) = c := by
    obtain ⟨⟨u, b⟩, rfl⟩ := horbit x
    have hb := (quasiMeasurePreserving_mul_right ζ b).ae hc
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hb] with a ha
    rcases a with ⟨a₁, a₂⟩
    rw [← mul_smul, Prod.mk_mul_mk, propext (hsplit _ _)]
    exact ha
  have hmBase : MeasurableSet ((fun p : X × (L × R) => p.2 • p.1) ⁻¹' t) :=
    ht.preimage (measurable_snd.smul measurable_fst)
  have hmAll : MeasurableSet {p : X × (L × R) | (p.2 • p.1 ∈ t) = c} := by
    by_cases h : c
    · convert hmBase using 1
      ext x
      simp [h]
    · convert hmBase.compl using 1
      ext x
      simp [h]
  haveI : NeZero (ξ.prod ζ) := ⟨fun h => by
    have h0 := congrArg (fun m : Measure (L × R) => m univ) h
    rw [← univ_prod_univ, Measure.prod_prod] at h0
    have hzero : ξ univ * ζ univ = 0 := h0
    rw [mul_eq_zero, Measure.measure_univ_eq_zero, Measure.measure_univ_eq_zero] at hzero
    exact hzero.elim (NeZero.ne ξ) (NeZero.ne ζ)⟩
  obtain ⟨a, ha⟩ := ((Measure.ae_ae_comm hmAll).mp (Eventually.of_forall hAt :
    ∀ᵐ x ∂ρ, ∀ᵐ a ∂ξ.prod ζ, (a • x ∈ t) = c)).exists
  apply eventuallyConst_iff_exists_eventuallyEq.mpr
  refine ⟨c, hts.symm.trans ?_⟩
  have hh := (measurePreserving_smul a⁻¹ ρ).quasiMeasurePreserving.ae ha
  filter_upwards [hh] with x hx
  change (x ∈ t) = c
  change (a • (a⁻¹ • x) ∈ t) = c at hx
  simpa only [smul_inv_smul] using hx

open OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro G L R gG gL gR tL tR tgL tgR lcL lcR scL scR t2L t2R mL mR bL bR l r hl hr
  let Γ := (l.prod r).range
  let X := (L × R) ⧸ Γ
  change ∀ [MeasurableSpace X] [BorelSpace X], _
  intro mX bX ρ hρ
  letI : SMulInvariantMeasure (L × R) X (ρ : Measure X) := hρ
  letI : MeasurableSMul₂ (L × R) X := ⟨continuous_smul.measurable⟩
  let x₀ : X := QuotientGroup.mk (1 : L × R)
  have horbit (x : X) : ∃ a : L × R, a • x₀ = x := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨a, by change QuotientGroup.mk (a * 1) = QuotientGroup.mk a; rw [mul_one]⟩
  have hfix (g : G) : (l g, r g) • x₀ = x₀ := by
    change (QuotientGroup.mk : L × R → X) ((l g, r g) * 1) = QuotientGroup.mk 1
    rw [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]
    exact ⟨g, rfl⟩
  have hL := ergodicFirst (ρ : Measure X) x₀ horbit l r hr hfix
  refine ⟨hL, ?_⟩
  let swap := (MulEquiv.prodComm : R × L ≃* L × R).toMonoidHom
  letI : MulAction (R × L) X := MulAction.compHom X swap
  have hswap : Measurable (swap : R × L → L × R) := measurable_swap
  letI : MeasurableSMul₂ (R × L) X :=
    ⟨(hswap.comp measurable_fst).smul measurable_snd⟩
  letI : SMulInvariantMeasure (R × L) X (ρ : Measure X) :=
    ⟨fun a s hs => SMulInvariantMeasure.measure_preimage_smul (swap a) hs⟩
  have hOrbitSwap (x : X) : ∃ a : R × L, a • x₀ = x := by
    obtain ⟨⟨a, b⟩, hab⟩ := horbit x
    exact ⟨(b, a), hab⟩
  have hFixSwap (g : G) : (r g, l g) • x₀ = x₀ := hfix g
  exact ergodicFirst (ρ : Measure X) x₀ hOrbitSwap r l hl hFixSwap
