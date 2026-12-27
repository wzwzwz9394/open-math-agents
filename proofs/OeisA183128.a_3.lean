import FormalConjectures.OEIS.«183128»

-- Credit: Original solve by @philipsaint (PR #231).

/- Shortening of the retained cubic-coefficient proof. The degree truncation
   is adapted from the existing Hanna coefficient proofs, including the
   degree-two computation by @carl2sheriff and @science-prince. -/
open PowerSeries OeisA183128 Finset

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OeisA183128.a_3 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset _ (s := {0,1,2,3})] <;>
    (try rintro (_|_|_|_|d)) <;>
    simp [pow_succ, coeff_mul, Nat.antidiagonal_succ, hannaLog]
  decide +kernel
