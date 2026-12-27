import OMAReductions.R_mo_379489_R1
import Mathlib

-- Credit: @chrisneeley
-- Credit: @xterLeVrai (shortening)

open MeasureTheory Filter Topology OMA.S_mo_379489
open scoped ENNReal

theorem OMA.solution : OMA.R_mo_379489_R1.H1 := by
  intro n hn c hc
  let μ := (volume : Measure (Space n)).toSphere
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hp : 0 < (μ Set.univ).toReal :=
    ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp
      (Measure.toSphere_ne_zero (volume : Measure (Space n)))) (measure_ne_top μ _)
  let g := hc.aestronglyMeasurable.mk c
  have hg : StronglyMeasurable g := hc.aestronglyMeasurable.stronglyMeasurable_mk
  have he : c =ᵐ[μ] g := hc.aestronglyMeasurable.ae_eq_mk
  have hl : MemLp g 1 μ := (memLp_one_iff_integrable.mpr hc).ae_eq he
  have hε (k : ℕ) : ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≠ 0 := by positivity
  choose f hf _ using fun k ↦
    hl.exists_boundedContinuous_eLpNorm_sub_le (by norm_num) (hε k)
  have hlim : Tendsto (fun k ↦ eLpNorm ((f k : Direction n → Space n) - g) 1 μ)
      atTop (𝓝 0) := by
    have hz := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rw [ENNReal.ofReal_zero] at hz
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ ↦ zero_le) (fun k ↦ by rw [eLpNorm_sub_comm]; exact hf k)
  obtain ⟨φ, -, ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (1 : ℝ≥0∞) ≠ 0) (fun k ↦ (f k).continuous.aestronglyMeasurable)
      hg.aestronglyMeasurable hlim).exists_seq_tendsto_ae
  obtain ⟨t, ht, hb, hu⟩ := tendstoUniformlyOn_of_ae_tendsto'
    (fun k ↦ (f (φ k)).continuous.stronglyMeasurable) hg ha (half_pos hp)
  obtain ⟨N, hs, hN, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  -- Apply inner regularity directly at threshold zero, outside both bad sets.
  have hpos : 0 < μ (t ∪ N)ᶜ := by
    rw [measure_compl (ht.union hN) (measure_ne_top μ _), tsub_pos_iff_lt]
    refine (measure_union_le t N).trans_lt ?_
    rw [hz, add_zero]
    refine hb.trans_lt ?_
    exact ((ENNReal.ofReal_lt_ofReal_iff hp).mpr (half_lt_self hp)).trans_le
      ENNReal.ofReal_toReal_le
  obtain ⟨E, hE, hk, hm⟩ := (ht.union hN).compl.exists_lt_isCompact_of_ne_top
    (measure_ne_top μ _) hpos
  refine ⟨E, hk, hm, ?_⟩
  have hsub : E ⊆ tᶜ := fun x hx hxt ↦ hE hx (Or.inl hxt)
  exact ((hu.mono hsub).continuousOn
    (Eventually.of_forall (fun k ↦ (f (φ k)).continuous.continuousOn)).frequently).congr
      fun x hx ↦ Classical.byContradiction fun h ↦ hE hx (Or.inr (hs h))
