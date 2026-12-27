-- Credit: @chrisneeley
-- Credit: @bigdegenenergy
-- Source: https://mathoverflow.net/questions/500472
import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Polynomial

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro F E _ _ _ hg hs a v d hv hd
  classical
  letI := hg
  letI := hs
  have ha : IsIntegral F a := IsGalois.integral F a
  have hr := minpoly.irreducible ha
  refine ⟨minpoly F a, minpoly.natDegree_pos ha, IsGalois.separable F a, ?_,
    minpoly.dvd F a hv, ?_⟩
  · have : Fact (((minpoly F a).map (algebraMap F E)).Splits) :=
      ⟨IsGalois.splits F a⟩
    exact Group.isSolvable_of_surjective (Polynomial.Gal.restrict_surjective (minpoly F a) E)
  · apply hr.coprime_iff_not_dvd.mpr
    intro h
    exact hd (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero h (minpoly.aeval F a))
