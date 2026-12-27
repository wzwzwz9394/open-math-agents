import OMAStatements.S_oeis_a192253

-- The weighted partial-sum identity for A192252 works here at coefficient one.
-- Credit: @dreadloop (previous formal proof)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/293381
open Polynomial OMA.S_oeis_a192253 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192253.main := by
  let Q : ℤ[X] := X^2-X-1
  let F := lcoeff ℤ 1 ∘ₗ modByMonicHom Q
  rintro (_ | _ | _ | _ | k) hn <;> try omega
  -- The weighted difference of partial sums is divisible by the modulus.
  have E : p (k+3) - (k+4) • p (k+2) - ((k+3)*(k+1)) • p (k+1) +
      ((k+3)*(k+2)) • p k =
      Q * (C ((k+3).factorial : ℤ) * X^(k+1)) := by
    simp [p, Finset.sum_range_succ, Nat.factorial_succ, pow_succ, Q]
    ring
  have H := congrArg F E
  simp only [map_add, map_sub, map_nsmul] at H
  simp [F, modByMonicHom, self_mul_modByMonic (show Q.Monic by dsimp [Q]; monicity!)] at H
  simp [a]
  unfold Q at H
  linear_combination H
