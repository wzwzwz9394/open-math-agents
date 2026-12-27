import OMAStatements.S_oeis_a239428

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a239428.R1: Sun's counting function split into positivity and the exact uniqueness list

A239428 (Zhi-Wei Sun): `a(n)` counts the `k` with `1 ≤ k ≤ n/2` for which both `pi(2k) - pi(k)`
and `pi(2(n - k)) - pi(n - k)` are prime. The statement carries two conjectures:

* `H1` (positivity): `a(n) > 0` for every `n > 9`.
* `H2` (uniqueness): for `n ≥ 1`, `a(n) = 1` exactly for `n = 8, 10, 11, 26, 33, 50, 52`.

`H1` says a representation always exists past 9 and `H2` pins down the exact values with a single
representation; neither follows from the other, since `H2` fixes the count 1 only on a finite list.

`main` repacks the conjunction.
-/

namespace OMA.R_oeis_a239428_R1

open OMA.S_oeis_a239428

/-- Positivity for n > 9. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 < n → 0 < a n

/-- The exact list of n with a single representation. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a239428.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a239428_R1
