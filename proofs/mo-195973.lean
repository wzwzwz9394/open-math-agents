import OMAStatements.S_mo_195973

-- Source: https://mathoverflow.net/questions/195973, answer by user44143.
-- Credit: @Genbox for the original Lean disproof.
-- Center the fair coin at zero so both median bounds are equalities.

open MeasureTheory Measure

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195973.main) := by
  intro h
  let m : Measure Real := HSMul.hSMul (Inv.inv (2 : ENNReal)) (dirac (-1 : Real) + dirac 1)
  have atom (f : Real -> Real) (x : Real) : Integrable f (dirac x) :=
    integrable_dirac (by simp)
  have prob : IsProbabilityMeasure m := by
    simp [isProbabilityMeasure_iff, m, Measure.smul_apply, Measure.add_apply, ENNReal.inv_two_add_inv_two]
  have bound := h.choose_spec.2 m prob
    ((integrable_add_measure.mpr (And.intro (atom id _) (atom id _))).smul_measure (by simp))
    0 (by norm_num [m, Measure.smul_apply, Measure.add_apply, dirac_apply])
      (by norm_num [m, Measure.smul_apply, Measure.add_apply, dirac_apply])
  simp only [m, integral_smul_measure, integral_add_measure, atom, integral_dirac] at bound
  norm_num [smul_eq_mul, ENNReal.toReal_inv] at bound
  exact h.choose_spec.1.not_ge bound
