import Mathlib

/-!
# Minimum length of a thirteen-symbol superpermutation

Source: https://superpermutations.com/n/13
Credit: @fak3plastic

The problem (from the source, Jay Pantone's Superpermutation Almanac): let
`A = {0, 1, ..., 12}`. Determine the shortest length of a word over `A` in which
each ordering of all thirteen symbols occurs as a contiguous block. Repeated
occurrences are allowed.

Conventions.
- The alphabet `A` is `Fin 13` (symbol `k` is `k : Fin 13`); words are
  `List (Fin 13)`.
- An ordering of all thirteen symbols is a permutation `σ` of `Fin 13`, written
  as the word `σ 0, σ 1, ..., σ 12` (`List.ofFn σ`). Every word listing each
  symbol exactly once is of this form, and distinct permutations give distinct
  words.
- Occurring as a contiguous block is `List.IsInfix` (`<:+:`). Blocks may
  overlap and an ordering may occur more than once; nothing else is required of
  the word.
- `minSuperpermLength` is the infimum in `ℕ` of the lengths of such words. The
  set of lengths is nonempty (the concatenation of all `13!` orderings is such a
  word), so the infimum is its least element. Were it empty, `sInf` would be `0`,
  which contradicts the lower bound below, so `main` also asserts that a
  superpermutation exists.

Which part is stated. The problem asks to determine the exact minimum, and the
source gives no conjectured value. Statement files here cannot carry an answer
placeholder, so, as in the merged statements for seven and eleven symbols,
`main` records the bounds listed by the Almanac when this statement was written:
- lower bound `6746627286` (Bruno Bucciotti, 2026; Almanac bound `/b/62`);
- upper bound `6747664682` (Bruno Bucciotti's verified word `W-0442`,
  26 December 2026).
Determining the minimum itself is not expressible without a conjectured value.
-/

namespace OMA.S_superpermutation_thirteen_symbol_minimum

/-- `w` is a superpermutation on the thirteen symbols `0, ..., 12`: every
ordering of all thirteen symbols, read as the word `σ 0, ..., σ 12`, occurs in
`w` as a block of consecutive letters. Blocks may overlap and an ordering may
occur more than once. -/
def IsSuperpermutation (w : List (Fin 13)) : Prop :=
  ∀ σ : Equiv.Perm (Fin 13), List.ofFn σ <:+: w

/-- The shortest length of a thirteen-symbol superpermutation. -/
noncomputable def minSuperpermLength : ℕ :=
  sInf {n : ℕ | ∃ w : List (Fin 13), IsSuperpermutation w ∧ w.length = n}

/-- The bounds recorded in the Superpermutation Almanac for `n = 13` on
26 December 2026: `6746627286 ≤ S(13) ≤ 6747664682`. -/
theorem main : 6746627286 ≤ minSuperpermLength ∧ minSuperpermLength ≤ 6747664682 := by
  sorry

end OMA.S_superpermutation_thirteen_symbol_minimum
