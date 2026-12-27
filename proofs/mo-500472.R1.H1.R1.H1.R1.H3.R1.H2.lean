import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @benfavre

-- Credit: @bigdegenenergy

open Polynomial

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro F _ a z q r hq hqGal hqa hr hrGal hrz
  let E := IntermediateField.adjoin F ((q * r).rootSet (AlgebraicClosure F))
  have hSplit : (q * r).IsSplittingField F E :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let e := IsSplittingField.algEquiv E (q * r)
  have hFin : FiniteDimensional F E := FiniteDimensional.of_injective e.toLinearMap e.injective
  have hSep : Algebra.IsSeparable F E := by
    apply (IntermediateField.isSeparable_adjoin_iff_isSeparable F (AlgebraicClosure F)).mpr
    intro x hx
    have hx' := aeval_eq_zero_of_mem_rootSet hx
    rw [map_mul, mul_eq_zero] at hx'
    exact hx'.elim (fun h ↦ hq.of_dvd (minpoly.dvd F x h))
      (fun h ↦ hr.of_dvd (minpoly.dvd F x h))
  have hNormal : Normal F E := Normal.of_isSplittingField (q * r)
  have hSol : Group.IsSolvable ((q * r).SplittingField ≃ₐ[F] (q * r).SplittingField) :=
    show Group.IsSolvable (q * r).Gal from
      Group.isSolvable_of_isSolvable_injective (Gal.restrictProd_injective q r)
  refine ⟨E, hFin, isGalois_iff.mpr ⟨hSep, hNormal⟩,
    Group.isSolvable_of_isSolvable_injective (f := e.autCongr.toMonoidHom) e.autCongr.injective,
    ?_, ?_⟩
  · exact IntermediateField.subset_adjoin F _
      ((mem_rootSet_of_ne (mul_ne_zero hq.ne_zero hr.ne_zero)).mpr (by simp [hqa]))
  · exact IntermediateField.subset_adjoin F _
      ((mem_rootSet_of_ne (mul_ne_zero hq.ne_zero hr.ne_zero)).mpr (by simp [hrz]))

