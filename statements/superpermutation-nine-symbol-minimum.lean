import Mathlib

/-!
# Minimum length of a nine-symbol superpermutation

Source: https://superpermutations.com/n/9
Credit: @Dmxynts

The problem (from Jay Pantone's Superpermutation Almanac): let
`A = {0, 1, 2, 3, 4, 5, 6, 7, 8}`. Determine the shortest length of a finite
word over `A` in which every ordering of all nine symbols occurs as a
contiguous block. An ordering may occur more than once.

Conventions.
- The alphabet `A` is `Fin 9`, and finite words over `A` are `List (Fin 9)`.
- An ordering of all nine symbols is a permutation `σ : Equiv.Perm (Fin 9)`,
  written as the length-9 word `List.ofFn σ`. Every word listing each symbol
  of `Fin 9` exactly once is of this form, and distinct permutations give
  distinct words.
- Occurring as a contiguous block is `List.IsInfix` (`<:+:`). Blocks may
  overlap and an ordering may occur more than once.
- `minSuperpermLength` is the infimum in `ℕ` of the lengths of such words.
  Because `sInf ∅ = 0` in `ℕ`, the lower bound `408470 ≤ minSuperpermLength`
  also asserts that the set of lengths is nonempty and therefore attains its
  minimum at `minSuperpermLength`.

Which part is stated. The source asks for the exact minimum and gives no
conjectured value. Statement files here cannot carry an answer placeholder, so,
following the merged sibling statement for thirteen symbols, `main` states the
interval recorded in the Superpermutation Almanac for `n = 9`:
- lower bound `408470` (William Echols, 2026; Almanac bound `/b/45`);
- upper bound `408689` (William Echols's verified word `W-0270`, 2 Dec 2026).
-/

namespace OMA.S_superpermutation_nine_symbol_minimum

/-- `w` is a superpermutation on the nine symbols `0, ..., 8`: every ordering
of all nine symbols, read as the word `List.ofFn σ`, occurs in `w` as a
contiguous block (`List.IsInfix`). Blocks may overlap and an ordering may
occur more than once. -/
def IsSuperpermutation (w : List (Fin 9)) : Prop :=
  ∀ σ : Equiv.Perm (Fin 9), List.ofFn σ <:+: w

/-- The shortest length of a nine-symbol superpermutation. -/
noncomputable def minSuperpermLength : ℕ :=
  sInf {n : ℕ | ∃ w : List (Fin 9), IsSuperpermutation w ∧ w.length = n}

/-- The bounds recorded in the Superpermutation Almanac for `n = 9`:
`408470 ≤ S(9) ≤ 408689`. -/
theorem main : 408470 ≤ minSuperpermLength ∧ minSuperpermLength ≤ 408689 := by
  sorry

end OMA.S_superpermutation_nine_symbol_minimum
