import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
open Polynomial IntermediateField
open private SolvableHull SolvableStage from OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro F _ r hr hg
  let E := IntermediateField.adjoin F (r.rootSet (AlgebraicClosure F))
  have hsp : IsSplittingField F E r :=
    adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hgal : IsGalois F E := IsGalois.of_separable_splitting_field hr
  have : Group.IsSolvable (r.SplittingField ≃ₐ[F] r.SplittingField) := hg
  let e := (IsSplittingField.algEquiv E r).autCongr
  have sol : Group.IsSolvable (E ≃ₐ[F] E) :=
    Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have sub : E ≤ SolvableHull F :=
    le_iSup (fun K : SolvableStage F => K.val)
      ⟨E, IsSplittingField.finiteDimensional E r, hgal, sol⟩
  let i := inclusion sub
  have h := (IsSplittingField.splits E r).map i.toRingHom
  have he : i.toRingHom.comp (algebraMap F E) = algebraMap F (SolvableHull F) :=
    i.comp_algebraMap
  rw [Polynomial.map_map, he] at h
  exact h
