import OMAStatements.S_oeis_a358082

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a358082.R1: the sigma-sum permutation split into codomain, distinctness and range

A358082: `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest unused positive number that
shares a factor with the sum of `sigma` over all earlier terms. The data are
`1, 2, 4, 11, 23, 47, 5, 101, 7, 211, 3, ...`; Scott R. Shannon conjectures a permutation of the
positive integers.

* `H1` (codomain): every term is positive, i.e. the `sInf` is attained: the running sum is at least
  4 and has unused multiples.
* `H2` (distinctness): each term is chosen outside the earlier list.
* `H3` (range): every positive integer occurs. This is the open core: the running sum grows fast,
  but sharing a factor with one fixed number excludes all primes not dividing it, and nothing
  known shows a prescribed integer is eventually admissible.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a358082_R1

open OMA.S_oeis_a358082

/-- Every term is positive: the running sigma sum has unused multiples. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value repeats: each term is new. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. This is the open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a358082.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a358082_R1
