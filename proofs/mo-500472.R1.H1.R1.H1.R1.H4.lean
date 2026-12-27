import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial OMA.R_mo_500472_R1_H1_R1_H1_R1

namespace OMA.P_mo_500472_R1_H1_R1_H1_R1_H4

noncomputable abbrev generic {F : Type} [Field F] (f : F[X][X]) :=
  f.map (algebraMap F[X] (RatFunc F))

theorem separableSpecialization : H4 := by
  intro F _ _ f d hsep hd
  let K := RatFunc F
  let M := nonZeroDivisors F[X]
  let j := algebraMap F[X] K
  obtain ⟨u, v, huv⟩ := hsep
  let u' := IsLocalization.integerNormalization M u
  let v' := IsLocalization.integerNormalization M v
  obtain ⟨s, hs, hsu⟩ := IsLocalization.integerNormalization_spec M u
  obtain ⟨t, ht, htv⟩ := IsLocalization.integerNormalization_spec M v
  have hBezout : C t * u' * f + C s * v' * derivative f = C (s * t) := by
    apply Polynomial.map_injective j (RatFunc.algebraMap_injective F)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map,
      show u'.map j = s • u from hsu, show v'.map j = t • v from htv]
    change C (j t) * (s • u) * generic f + C (j s) * (t • v) * (generic f).derivative =
      C (j (s * t))
    simp only [Algebra.smul_def, map_mul]
    linear_combination (C (j s) * C (j t)) * huv
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_natDegree_lt_card (d * (s * t))
    (mul_ne_zero hd (mul_ne_zero (nonZeroDivisors.ne_zero hs) (nonZeroDivisors.ne_zero ht)))
    (Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk F))
  let φ := Polynomial.evalRingHom a
  have ha' : φ d * φ (s*t) ≠ 0 := by simpa [φ, eval_mul] using ha
  refine ⟨a, left_ne_zero_of_mul ha', ?_⟩
  rw [separable_def]
  have hUnit : IsUnit (C (φ (s*t))) := (right_ne_zero_of_mul ha').isUnit.map C
  have hEval := congrArg (Polynomial.mapRingHom φ) hBezout
  simp only [Polynomial.coe_mapRingHom, map_add, map_mul, Polynomial.map_C,
    ← derivative_map] at hEval
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hUnit
  refine ⟨w * C (φ t) * u'.map φ, w * C (φ s) * v'.map φ, ?_⟩
  simp only [map_mul] at hw
  linear_combination w * hEval + hw

end OMA.P_mo_500472_R1_H1_R1_H1_R1_H4

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1.H4 :=
  OMA.P_mo_500472_R1_H1_R1_H1_R1_H4.separableSpecialization
