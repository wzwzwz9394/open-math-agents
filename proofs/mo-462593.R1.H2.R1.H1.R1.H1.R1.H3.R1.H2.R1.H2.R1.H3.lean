import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-- Right Haar averaging identifies the measure class of a left quasi-invariant law. -/
private lemma measureClass_of_quasiInvariant {Q : Type} [Group Q] [MeasurableSpace Q]
    [MeasurableMul₂ Q] (κ ν : Measure Q) [IsFiniteMeasure ν] [IsFiniteMeasure κ] [κ.IsMulRightInvariant]
    (hκ : κ ≠ 0) (hν : ν ≠ 0)
    (hQuasi : ∀ g : Q, ∀ A : Set Q, MeasurableSet A →
      (ν ((g * ·) ⁻¹' A) = 0 ↔ ν A = 0)) :
    ν ≪ κ ∧ κ ≪ ν := by
  have hnull (A : Set Q) (hA : MeasurableSet A) : κ A = 0 ↔ ν A = 0 := by
    let p : Q × Q → Q := fun z => z.1 * z.2
    have hp : Measurable p := measurable_mul
    have havg : (κ.prod ν).map p = (ν univ) • κ := by
      let hmp := measurePreserving_mul_prod κ ν
      calc
        (κ.prod ν).map p = ((κ.prod ν).map (fun z => (p z, z.2))).map Prod.fst :=
          (Measure.map_map measurable_fst hmp.measurable).symm
        _ = _ := by rw [hmp.map_eq, Measure.map_fst_prod]
    have hAm : MeasurableSet (p ⁻¹' A) := hp hA
    have hInt :
        (∫⁻ g, ν ((g * ·) ⁻¹' A) ∂κ) = (ν univ) * κ A := by
      calc
        (∫⁻ g, ν ((g * ·) ⁻¹' A) ∂κ) = (κ.prod ν) (p ⁻¹' A) := (Measure.prod_apply hAm).symm
        _ = ((κ.prod ν).map p) A := (Measure.map_apply hp hA).symm
        _ = (ν univ) * κ A := by rw [havg, Measure.smul_apply, smul_eq_mul]
    have hνU : ν univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hν
    have hMeas : Measurable (fun g : Q => ν ((g * ·) ⁻¹' A)) :=
      measurable_measure_prodMk_left hAm
    haveI : NeBot (ae κ) := ae_neBot.mpr hκ
    constructor
    · intro hzero
      have hz : (∫⁻ g, ν ((g * ·) ⁻¹' A) ∂κ) = 0 := by simp [hInt, hzero]
      obtain ⟨g, hg⟩ := ((lintegral_eq_zero_iff hMeas).mp hz).exists
      exact (hQuasi g A hA).mp hg
    · intro hzero
      have he : (∫⁻ g, ν ((g * ·) ⁻¹' A) ∂κ) = 0 :=
        (lintegral_eq_zero_iff hMeas).mpr (Eventually.of_forall fun g => (hQuasi g A hA).mpr hzero)
      exact (mul_eq_zero.mp (hInt.symm.trans he)).resolve_left hνU
  exact ⟨Measure.AbsolutelyContinuous.mk fun A hA => (hnull A hA).mp,
    Measure.AbsolutelyContinuous.mk fun A hA => (hnull A hA).mpr⟩

/-- Reweighting by a density pulled back from the quotient commutes with pushforward. -/
private lemma pushforward_reweight {L Q : Type} [MeasurableSpace L] [MeasurableSpace Q]
    (p : L → Q) (hp : Measurable p) (m : Measure L) (f : Q → ℝ≥0∞)
    (hf : Measurable f) :
    (m.withDensity (f ∘ p)).map p = (m.map p).withDensity f := by
  ext A hA
  rw [Measure.map_apply hp hA, withDensity_apply _ (hp hA), withDensity_apply _ hA,
    ← lintegral_indicator (hp hA), ← lintegral_indicator hA,
    lintegral_map (hf.indicator hA) hp]
  congr 1


theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro L hLG hLT hTG hLC hSC hT2 hLMS hLB M hNormal hQMS hQB hClosed hCompact
  let Q := L ⧸ M
  letI : IsClosed (M : Set L) := hClosed
  letI : CompactSpace Q := hCompact
  let p : L →* Q := QuotientGroup.mk' M
  have hp : Measurable p := QuotientGroup.continuous_mk.measurable
  let m : Measure L := Measure.haar
  haveI : m.IsHaarMeasure := inferInstance
  obtain ⟨m₀, hm₀, hmm₀, hm₀m⟩ := exists_isFiniteMeasure_absolutelyContinuous m
  letI : IsFiniteMeasure m₀ := hm₀
  let ν : Measure Q := m₀.map p
  haveI : IsFiniteMeasure ν := inferInstance
  have hν : ν ≠ 0 := by
    intro h
    have hm₀U : m₀ univ = 0 := by
      simpa [ν, Measure.map_apply hp MeasurableSet.univ] using congrArg (fun v : Measure Q => v univ) h
    exact (isOpen_univ.measure_pos (μ := m) Set.univ_nonempty).ne' (hmm₀ hm₀U)
  have hmQuasi (g : Q) (A : Set Q) (hA : MeasurableSet A) :
      ν ((g * ·) ⁻¹' A) = 0 ↔ ν A = 0 := by
    obtain ⟨a, rfl⟩ := (QuotientGroup.mk'_surjective M) g
    have hpre : p ⁻¹' ((p a * ·) ⁻¹' A) = (a * ·) ⁻¹' (p ⁻¹' A) := by
      ext x
      simp
    have hmA (B : Set L) : m₀ B = 0 ↔ m B = 0 := ⟨fun h => hmm₀ h, fun h => hm₀m h⟩
    change (m₀.map p) ((p a * ·) ⁻¹' A) = 0 ↔ (m₀.map p) A = 0
    rw [Measure.map_apply hp ((measurable_const_mul (p a)) hA), Measure.map_apply hp hA,
      hpre, hmA, hmA, measure_preimage_mul]
  let k : Measure Q := Measure.haar
  haveI : k.IsHaarMeasure := inferInstance
  have hk0 : k univ ≠ 0 := (isOpen_univ.measure_pos (μ := k) Set.univ_nonempty).ne'
  let η : Measure Q := (k univ)⁻¹ • k
  haveI : η.IsMulLeftInvariant := inferInstance
  haveI : IsProbabilityMeasure η := ⟨by
    change ((k univ)⁻¹ • k) univ = 1
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hk0 (measure_ne_top k _)]⟩
  let κ := η.inv
  haveI : κ.IsMulRightInvariant := inferInstance
  haveI : IsProbabilityMeasure κ := ⟨by
    change η.inv univ = 1
    rw [Measure.inv_apply, Set.inv_univ, measure_univ]⟩
  have hκ0 : κ ≠ 0 := NeZero.ne _
  have hη0 : η ≠ 0 := NeZero.ne _
  have hνη' := measureClass_of_quasiInvariant κ ν hκ0 hν hmQuasi
  have hηη' := measureClass_of_quasiInvariant κ η hκ0 hη0 (by
    intro g A hA
    rw [measure_preimage_mul])
  have hην : η ≪ ν := hηη'.1.trans hνη'.2
  have hνη : ν ≪ η := hνη'.1.trans hηη'.2
  let f := η.rnDeriv ν
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  let m₁ := m₀.withDensity (f ∘ p)
  have hm₁ : m₁.map p = η :=
    (pushforward_reweight p hp m₀ f hf).trans (Measure.withDensity_rnDeriv_eq _ _ hην)
  haveI : IsProbabilityMeasure m₁ := by
    haveI : IsProbabilityMeasure (m₁.map p) := hm₁ ▸ inferInstanceAs (IsProbabilityMeasure η)
    exact Measure.isProbabilityMeasure_of_map p
  refine ⟨⟨m₁, inferInstance⟩, ?_, ?_, ?_⟩
  · exact (withDensity_absolutelyContinuous m₀ _).trans hm₀m
  · have hpos' : ∀ᵐ y ∂ν, 0 < f y := hνη.ae_le (Measure.rnDeriv_pos hην)
    have hpos : ∀ᵐ y ∂ν, f y ≠ 0 := hpos'.mono fun _ hy => hy.ne'
    have hpPos : ∀ᵐ x ∂m₀, (f ∘ p) x ≠ 0 := ae_of_ae_map hp.aemeasurable hpos
    exact hmm₀.trans (withDensity_absolutelyContinuous' (hf.comp hp).aemeasurable hpPos)
  · change (m₁.map p).IsMulLeftInvariant
    rw [hm₁]
    infer_instance
