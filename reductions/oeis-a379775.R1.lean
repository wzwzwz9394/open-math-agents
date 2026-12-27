import OMAStatements.S_oeis_a379775

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a379775.R1: the prime-factor chain permutation split into codomain, distinctness and range

A379775: `a(1) = 2`. Given the used primes `S` and the previous term `x`, put `c0 = 2x - 1` and
`c_k = 2^k (c0 - 1) + 1`; the next term is the least prime factor outside `S` of the first `c_k`
that has one. The entry conjectures that the sequence is a permutation of the primes, stated as
`Set.BijOn a (Set.Ici 1) {p | p.Prime}`.

* `H1` (codomain): every term is a prime, and a term always exists: the `sInf` is taken over
  prime factors only, so the content is that some `c_k` has a prime factor outside `S`.
* `H2` (distinctness): each term is a prime outside the used set `S`.
* `H3` (range): every prime occurs. This is the open core: the chain `c_k` grows geometrically and
  nothing known shows that a prescribed prime divides one of its terms.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a379775_R1

open OMA.S_oeis_a379775

/-- Every term is a prime: the `sInf` is over primes and is attained. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) {p | p.Prime}

/-- No prime repeats: each term is outside the used set. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every prime occurs. This is the open core. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) {p | p.Prime}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a379775.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a379775_R1
