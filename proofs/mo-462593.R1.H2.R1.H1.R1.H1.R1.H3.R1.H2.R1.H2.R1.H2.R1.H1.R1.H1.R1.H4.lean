import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem smoothing (C : Type) [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [LocallyCompactSpace C] [SecondCountableTopology C] [T2Space C]
    [MeasurableSpace C] [BorelSpace C] (μ : ProbabilityMeasure C)
    (m : Measure C) [m.IsHaarMeasure] (hμ : (μ : Measure C) ≪ m)
    (v : C → ℝ) (hv : Measurable v) (K : ℝ) (hK : ∀ x, |v x| ≤ K) :
    Continuous (fun p => ∫ z, v (p * z) ∂(μ : Measure C)) := by
  let density : C → ℝ := fun z => ((μ : Measure C).rnDeriv m z).toReal
  have hDensity : MemLp density 1 m :=
    memLp_one_iff_integrable.mpr Measure.integrable_toReal_rnDeriv
  have hvLp : MemLp v ∞ m := memLp_top_of_bound hv.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hK x)
  let leftInv (p : C) : C(C, C) := ⟨fun z => p⁻¹ * z, by fun_prop⟩
  have hInv : Continuous leftInv :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous (fun z : C × C => z.1⁻¹ * z.2)
      fun_prop)
  have hMP (p : C) : MeasurePreserving (leftInv p) m m :=
    measurePreserving_mul_left m p⁻¹
  let moved (p : C) : Lp ℝ 1 m := Lp.compMeasurePreserving (leftInv p) (hMP p) (hDensity.toLp density)
  have hMoved : Continuous moved :=
    continuous_const.compMeasurePreservingLp hInv hMP ENNReal.one_ne_top
  let pairing := (ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] ℝ →L[ℝ] ℝ).lpPairing m 1 ∞
  have hCont : Continuous (fun p => pairing (moved p) (hvLp.toLp v)) :=
    (pairing.continuous.comp hMoved).clm_apply continuous_const
  convert hCont using 1
  ext p
  rw [show pairing (moved p) (hvLp.toLp v) =
    ∫ z, moved p z * hvLp.toLp v z ∂m from
    ContinuousLinearMap.lpPairing_eq_integral _ _ _]
  have hDp : (fun z => moved p z) =ᵐ[m] fun z => density (p⁻¹ * z) := by
    exact (Lp.coeFn_compMeasurePreserving _ (hMP p)).trans
      ((hMP p).quasiMeasurePreserving.ae_eq_comp (hDensity.coeFn_toLp))
  calc
    (∫ z, v (p * z) ∂(μ : Measure C)) =
        ∫ z, density z * v (p * z) ∂m := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hμ]
      simpa [density, smul_eq_mul] using
        (integral_withDensity_eq_integral_toReal_smul
          (μ := m) (Measure.measurable_rnDeriv (μ : Measure C) m)
          (Measure.rnDeriv_lt_top (μ : Measure C) m) (fun z => v (p * z)))
    _ = ∫ z, density (p⁻¹ * z) * v z ∂m := by
      simpa [Function.comp_def] using ((measurePreserving_mul_left m p).integral_comp
        ((MeasurableEquiv.mulLeft p).measurableEmbedding)
        (fun z => density (p⁻¹ * z) * v z))
    _ = ∫ z, moved p z * hvLp.toLp v z ∂m := by
      apply integral_congr_ae
      filter_upwards [hDp, hvLp.coeFn_toLp] with z hz hvz
      rw [hz, hvz]

end OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4

open OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4

theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro C gC tC tgC lcC scC t2C msC bC μ m hm hμ v hv hB
  obtain ⟨K, hK⟩ := hB
  exact smoothing C μ m hμ v hv K hK
