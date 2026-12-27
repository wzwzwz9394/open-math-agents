import FormalConjectures.ErdosProblems.«644»
import Mathlib

-- Reduction Erdos644.erdos_644.parts.i.R3: is f(k,7) = (1+o(1))(3/4)k?
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- AN ASYMPTOTIC EQUIVALENCE IS TWO INEQUALITIES, AND HERE THEY ARE DIFFERENT MATHEMATICS. The claim
-- `f(k,7) ~ (3/4)k` packages an UPPER bound - every family of `k`-sets whose seven-element
-- subfamilies all have a transversal of size two admits a transversal of size about `3k/4` - and a
-- LOWER bound, which needs an explicit family of `k`-sets with that local property and no small
-- transversal. The first is an argument about all families; the second is a construction. No proof
-- of one tells you anything about the other, and a prover handed the packaged statement has to
-- invent both at once. Splitting them is the whole point of this reduction.
--
-- WHAT THE GLUE DOES, SO THE STEPS NEED NO ASYMPTOTIC VOCABULARY. `IsEquivalent` unfolds to a
-- little-o statement, which after `isLittleO_iff` asks: for every `c > 0`, eventually
-- `|f(k,7) - (3/4)k| ≤ c * (3/4)k`. My glue takes `ε = 3c/4` in both steps, so the two-sided bound
-- `(3/4 - ε)k ≤ f(k,7) ≤ (3/4 + ε)k` gives `|f(k,7) - (3/4)k| ≤ (3c/4)k = c * (3/4)k` exactly, and
-- it handles the norms: both sides are nonnegative for `k ≥ 0`, so the absolute values come off
-- cleanly. The steps are therefore stated in plain `ε`-form - no filters beyond "eventually", no
-- `IsEquivalent`, no `toNat` arithmetic - which is what makes them tractable to attack separately.
--
-- WHY `ε`-FORM AND NOT A SHARP CONSTANT. The conjecture is an equality only up to `o(1)`, so
-- neither half can be stated as a clean inequality `f(k,7) ≤ (3/4)k`: that may well be false for
-- small `k`, and nothing in the problem claims it. The honest form of each half is "for every
-- `ε > 0`, eventually", which is also the form in which the known partial results are stated.
--
-- CALIBRATION, so nobody mistakes the difficulty. The same statement file proves the elementary
-- bound `f(k,r) ≤ 2k` for all `r ≥ 3` - by taking one edge, or the union of two disjoint edges,
-- as a transversal - and that is the bound to beat: the upper half below asks to push `2k` down to
-- `(3/4 + o(1))k`, a factor of more than two and a half, for the specific value `r = 7`. The
-- constant `3/4` is not arbitrary; it comes from Erdős, Fon-Der-Flaass, Kostochka and Tuza, whose
-- work on small transversals in uniform hypergraphs is the source of the question. The lower half is
-- where the extremal configuration lives, and the fact that Erdős asked this as a QUESTION rather
-- than a conjecture - "is it true that" - means the answer could be that `3/4` is simply the wrong
-- constant, in which case the lower half is the half that fails.

namespace OMA.R_Erdos644_erdos_644_parts_i_R3

open Filter Asymptotics Erdos644

/-- **The upper half.** For every `ε > 0`, eventually `f(k,7) ≤ (3/4 + ε)k`.

The argument about all families: if every seven-element subfamily of a family of `k`-sets has a
transversal of size two, the whole family has a transversal of size at most `(3/4 + ε)k` for large
`k`. The bound to beat is the elementary `f(k,r) ≤ 2k` proved in the statement file for every
`r ≥ 3`, so this step asks for a factor of more than two and a half at `r = 7`. Stated with `ε`
because the conjecture is an equality only up to `o(1)`; no clean inequality `f(k,7) ≤ (3/4)k` is
claimed by the problem, and it may fail for small `k`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k : ℕ in atTop,
      ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ) ≤ (3 / 4 + ε) * k

/-- **The lower half.** For every `ε > 0`, eventually `(3/4 - ε)k ≤ f(k,7)`.

The construction: a family of `k`-sets in which every seven of them are pierced by some pair, yet no
set of size below `(3/4 - ε)k` meets them all. This is where the extremal configuration behind the
constant `3/4` has to be produced, and it is the half that would fail if `3/4` turns out to be the
wrong constant - Erdős posed this as a question, not a conjecture. Note that the quantity is a
`toNat` of an infimum over witnesses, so a prover must also know the bound is finite; the statement
file supplies that as `transversalBound_lt_top`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k : ℕ in atTop,
      (3 / 4 - ε) * k ≤ ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ)

theorem main : H1 → H2 → type_of% @Erdos644.erdos_644.parts.i := by
  intro h1 h2
  rw [IsEquivalent, isLittleO_iff]
  intro c hc
  filter_upwards [h1 (3 * c / 4) (by positivity), h2 (3 * c / 4) (by positivity)] with k hup hlow
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hnorm : ‖(3 / 4 : ℝ) * k‖ = (3 / 4 : ℝ) * k := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [Pi.sub_apply]
  rw [Real.norm_eq_abs, hnorm, abs_le]
  constructor <;> nlinarith [hup, hlow]

end OMA.R_Erdos644_erdos_644_parts_i_R3
