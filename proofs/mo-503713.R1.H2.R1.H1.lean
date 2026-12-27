-- Credit: @bigdegenenergy
import OMAReductions.R_mo_503713_R1_H2_R1
import Mathlib

-- Credit: @longvvy
-- Credit: @xterLeVrai (shortening)

open Polynomial Finset

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1.H1 := by
  intro n t z ht hsum
  let R := Lagrange.interpolate univ t z
  have heval (i) : R.eval (t i) = z i :=
    Lagrange.eval_interpolate_at_node z ht.injOn (mem_univ i)
  refine ⟨R, ?_, heval⟩
  by_contra! h
  have hr : R ≠ 0 := by rintro e; simp [e] at h
  have hb : R.natDegree < 2*n+1 := by
    apply (natDegree_lt_iff_degree_lt hr).mpr
    simpa only [card_univ, Fintype.card_fin] using
      (Lagrange.degree_interpolate_lt (s := univ) z ht.injOn)
  -- Shift just the leading coefficient to degree 2n. Only this one moment is needed.
  let d := 2*n - R.natDegree
  let P := R * X ^ d
  have hp : P ≠ 0 := mul_ne_zero hr (pow_ne_zero _ X_ne_zero)
  have hd : P.natDegree = 2*n := by
    rw [show P = R * X ^ d from rfl, natDegree_mul hr (pow_ne_zero _ X_ne_zero),
      natDegree_X_pow]
    unfold d
    omega
  have hdeg : P.degree < (univ : Finset (Fin (2*n+1))).card := by
    apply (natDegree_lt_iff_degree_lt hp).mp
    simp [hd]
  apply (leadingCoeff_ne_zero.mpr hp)
  change P.coeff P.natDegree = 0
  rw [hd, Lagrange.eq_interpolate (v := t) ht.injOn hdeg,
    PretzelTriangular.coeff_interpolate_top n t _ ht]
  simpa only [P, eval_mul, eval_pow, eval_X, heval] using hsum d (by unfold d; omega)
