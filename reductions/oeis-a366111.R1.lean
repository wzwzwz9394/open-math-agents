import OMAStatements.S_oeis_a366111

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a366111.R1: the difference-divides-product permutation split into codomain, distinctness and range

A366111: `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number not used
earlier such that `|a(n) - a(n-1)| > 1` divides `a(n) * a(n-1)`. The entry conjectures a
permutation of the positive integers.

* `H1` (codomain): every term is positive and `next` is always defined — the admissible set is
  nonempty, so `sInf` never returns 0. (Were it ever empty the conjecture would be false.)
* `H2` (distinctness): each term is chosen outside the earlier list.
* `H3` (range): every positive integer occurs. This is the open core: the constraint involves the
  previous term only, through its divisors, and gives no growth control.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a366111_R1

open OMA.S_oeis_a366111

/-- Every term is positive: `next` is always defined, so `sInf` is attained. -/
def H1 : Prop :=
  Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- No value repeats: each term is new. -/
def H2 : Prop :=
  Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Every positive integer occurs. This is the open core. -/
def H3 : Prop :=
  Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a366111.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a366111_R1
