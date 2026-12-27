import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Pass to the fixed field of the prescribed derived subgroup.
Restriction kills that subgroup and is surjective. Both coordinates
already belong to the fixed field, so the point descends unchanged. -/

open Polynomial IntermediateField

private lemma restrict_series {F L : Type} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (n : ℕ) :
    let E := fixedField (derivedSeries (L ≃ₐ[F] L) n)
    derivedSeries (E ≃ₐ[F] E) n = ⊥ := by
  intro E
  have hs : Function.Surjective (AlgEquiv.restrictNormalHom (F := F) (K₁ := L) E) :=
    AlgEquiv.restrictNormalHom_surjective L
  rw [← map_derivedSeries_eq hs n, Subgroup.map_eq_bot_iff, E.restrictNormalHom_ker]
  exact (fixingSubgroup_fixedField _).ge

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  rintro F _ f d n ⟨r, hr, a, z, ha, hz, hfix⟩
  have : IsGalois F r.SplittingField := IsGalois.of_separable_splitting_field hr
  let H := derivedSeries (r.SplittingField ≃ₐ[F] r.SplittingField) n
  let E := fixedField H
  let x : E := ⟨a, (mem_fixedField_iff H a).mpr fun σ h => (hfix σ h).1⟩
  let y : E := ⟨z, (mem_fixedField_iff H z).mpr fun σ h => (hfix σ h).2⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance,
    restrict_series (F := F) (L := r.SplittingField) n, x, y, ?_, ?_⟩
  · intro he
    apply ha
    change aeval (E.val x) d = 0
    rw [aeval_algHom_apply, he, map_zero]
  · have hcomp : E.val.toRingHom.comp (aeval (R := F) x).toRingHom = (aeval (R := F) a).toRingHom := by
      apply RingHom.ext
      intro P
      exact (aeval_algHom_apply E.val x P).symm
    apply E.val.injective
    change E.val.toRingHom _ = E.val.toRingHom 0
    rw [hom_eval₂, hcomp, map_zero]
    exact hz
