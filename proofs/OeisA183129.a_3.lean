import FormalConjectures.OEIS.«183129»

/-! Cubic coefficient of Hanna's exponential series for A183129.

Original solve: @harshshah1618, PR #154. Retains the kernel computation
from the accepted proof. The finite-support calculation is adapted from
the retained degree-four proof for A183129 and degree-three proof for A181084.
Only the first three positive powers can contribute to degree three: the
zeroth power has no cubic term and all higher powers start beyond degree three. -/
open PowerSeries OeisA183129 Finset.Nat

theorem OMA.solution : type_of% @OeisA183129.a_3 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset (s := {1,2,3})] <;>
    (try rintro (_|_|_|_|d)) <;>
    simp [pow_succ, coeff_mul, antidiagonal_succ] <;>
    simp [hannaLog]
  decide +kernel
