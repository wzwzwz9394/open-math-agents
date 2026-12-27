import OMAReductions.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Proof of `DeGiorgi.DeGiorgi_ge_nine.R1.H1.R1.H1.R1.H1`:
for `W(w) = u(w)^2 - v(w)^2` on `ℝ^8` with `u(w) = ∑_{i < 4} w_i^2` and
`v(w) = ∑_{i < 4} w_{i+4}^2`, direct computation of coordinate directional
derivatives and the Laplacian gives the exact identity
`(1 + |∇W|^2) ΔW - ∇W^T (D^2 W) ∇W = 24 (u - v) + 192 (u + v) (u - v)^3`,
which is strictly positive whenever `v < u`.
-/

namespace DeGiorgiH1Proof

open scoped Laplacian

variable (z w : EuclideanSpace ℝ (Fin 8)) (i j : Fin 8)

private abbrev uBlock : ℝ := ∑ k : Fin 4, z ⟨k, by omega⟩ ^ 2

private abbrev vBlock : ℝ := ∑ k : Fin 4, z ⟨k.1 + 4, by omega⟩ ^ 2

private abbrev Wfn : ℝ := uBlock z ^ 2 - vBlock z ^ 2

private lemma dc : HasDerivAt (fun t : ℝ => (z + t • w) i) (w i) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (z i)

private lemma dS (f : Fin 4 → Fin 8) :
    HasDerivAt (fun t : ℝ => ∑ k, (z + t • w) (f k) ^ 2) (∑ k, 2 * z (f k) * w (f k)) 0 :=
  (HasDerivAt.fun_sum fun k _ => (dc z w (f k)).fun_pow 2).congr_deriv (by simp)

-- line derivatives of the two block sums along a coordinate direction
private lemma dUV :
    HasDerivAt (fun t : ℝ => uBlock (z + t • EuclideanSpace.single i 1))
      (if i.1 < 4 then 2 * z i else 0) 0 ∧
    HasDerivAt (fun t : ℝ => vBlock (z + t • EuclideanSpace.single i 1))
      (if i.1 < 4 then 0 else 2 * z i) 0 := by
  constructor <;> refine (dS z _ _).congr_deriv ?_ <;> fin_cases i <;> simp [Fin.sum_univ_four]

private lemma ld : lineDeriv ℝ Wfn z (EuclideanSpace.single i 1) =
    if i.1 < 4 then 4 * uBlock z * z i else -(4 * vBlock z * z i) :=
  (((dUV z i).1.pow 2).sub ((dUV z i).2.pow 2)).deriv.trans (by split_ifs <;> simp <;> ring)

-- second line derivatives, one lemma for each branch of `ld`
private lemma ldu : lineDeriv ℝ (fun z => 4 * uBlock z * z i) w (EuclideanSpace.single j 1) =
    4 * (if j.1 < 4 then 2 * w j else 0) * w i + 4 * uBlock w * EuclideanSpace.single j 1 i :=
  (((dUV w j).1.const_mul 4).fun_mul (dc w _ i)).deriv.trans (by simp)

private lemma ldv : lineDeriv ℝ (fun z => -(4 * vBlock z * z i)) w (EuclideanSpace.single j 1) =
    -(4 * (if j.1 < 4 then 0 else 2 * w j) * w i + 4 * vBlock w * EuclideanSpace.single j 1 i) :=
  (((dUV w j).2.const_mul 4).fun_mul (dc w _ i)).fun_neg.deriv.trans (by simp)

-- the Laplacian as the sum of the iterated coordinate line derivatives
private lemma lap : Δ Wfn w = ∑ i : Fin 8,
    lineDeriv ℝ (fun z => lineDeriv ℝ Wfn z (EuclideanSpace.single i 1)) w
      (EuclideanSpace.single i 1) := by
  have h : ContDiff ℝ 2 Wfn := by fun_prop
  simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 8) ℝ), iteratedFDeriv_two_apply,
    (h.differentiable (by norm_num) _).lineDeriv_eq_fderiv,
    (((h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero w).hasFDerivAt.clm_apply
      (hasFDerivAt_const _ w)).hasLineDerivAt _ |>.lineDeriv]

end DeGiorgiH1Proof

theorem OMA.solution :
    OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R1_H1_R1.H1 := by
  intro w h
  have := sub_pos.2 h
  -- the operator equals `24 (u - v) + 192 (u - v)^3 (u + v)`
  convert (by positivity : 0 < 24 * (DeGiorgiH1Proof.uBlock w - DeGiorgiH1Proof.vBlock w) +
    192 * (DeGiorgiH1Proof.uBlock w - DeGiorgiH1Proof.vBlock w) ^ 3 *
      (DeGiorgiH1Proof.uBlock w + DeGiorgiH1Proof.vBlock w)) using 1
  simp [Fin.sum_univ_eight, DeGiorgiH1Proof.lap, DeGiorgiH1Proof.ld, DeGiorgiH1Proof.ldu,
    DeGiorgiH1Proof.ldv]
  simp [Fin.sum_univ_four]
  ring
