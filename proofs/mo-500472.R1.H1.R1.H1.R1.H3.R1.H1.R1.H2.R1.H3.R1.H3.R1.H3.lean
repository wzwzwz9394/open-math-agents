import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Use a primitive element to encode both coordinates simultaneously.
Restriction to the splitting field preserves the derived-length bound. -/

open Polynomial IntermediateField

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  rintro F _ f d n ⟨E, _, _, hfin, hgal, hder, a, z, ha, hz⟩
  obtain ⟨x, hx⟩ := Field.exists_primitive_element F E
  have rep (y : E) : ∃ g : F[X], aeval x g = y := by
    change y ∈ (aeval (R := F) x).range
    rw [← Algebra.adjoin_singleton_eq_range_aeval,
      ← adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic (R := F) x), hx]
    exact IntermediateField.mem_top
  obtain ⟨g, rfl⟩ := rep a
  obtain ⟨h, rfl⟩ := rep z
  let q := minpoly F x
  have : Fact (q.map (algebraMap F E)).Splits := ⟨Normal.splits inferInstance x⟩
  refine ⟨q, ?_, Algebra.IsSeparable.isSeparable F x, g, h, ?_, ?_⟩
  · rw [← map_derivedSeries_eq (Polynomial.Gal.restrict_surjective q E) n, hder,
      Subgroup.map_bot]
  · apply minpoly.dvd F x
    have hc : (aeval (R := F) x).toRingHom.comp (aeval (R := F) g).toRingHom =
        (aeval (R := F) (aeval x g)).toRingHom := by
      apply RingHom.ext
      intro p
      exact (aeval_algHom_apply (aeval x) g p).symm
    change (aeval (R := F) x).toRingHom _ = 0
    rw [hom_eval₂, hc]
    exact hz
  · intro hd
    exact ha ((aeval_algHom_apply (aeval x) g d).trans
      (aeval_eq_zero_of_dvd_aeval_eq_zero hd (minpoly.aeval F x)))
